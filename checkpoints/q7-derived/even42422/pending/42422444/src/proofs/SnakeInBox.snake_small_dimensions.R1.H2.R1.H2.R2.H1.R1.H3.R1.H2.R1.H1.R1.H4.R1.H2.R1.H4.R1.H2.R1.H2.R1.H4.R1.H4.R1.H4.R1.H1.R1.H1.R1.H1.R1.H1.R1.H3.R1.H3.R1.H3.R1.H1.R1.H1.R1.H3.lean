import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (node (lf 105015777091763) (lf 981884782781349942) (lf 105015777091763) (lf 105015777091763)) (node (lf 12986944728738600517664) (lf 1130514567479771162) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359031) (lf 972878685991010346) (lf 3359031) (lf 3359031))) (node (node (lf 2214731789) (lf 14227783764) (lf 2214731789) (lf 2214731789)) (node (lf 55531042021381) (lf 981890277923536960) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712016101) (lf 16845832272) (lf 16712016101) (lf 16712016101)) (lf 3424613)) (node (node (lf 12684845205) (lf 8265006130714777223212) (lf 12684845205) (lf 12684845205)) (node (lf 1605772) (lf 1026940568519524438) (lf 1605772) (lf 1605772)) (node (lf 1728691) (lf 828753600028393480) (lf 1728691) (lf 1728691)) (lf 16643981323)) (node (node (lf 58827831861283) (lf 109956934729780) (lf 58827831861283) (lf 58827831861283)) (node (lf 53332287332425) (lf 1103503963624030216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 7969732112650693017622) (lf 3293443) (lf 3293443)) (lf 954857684640038936))) (node (node (node (lf 872488965) (lf 704564) (lf 872488965) (lf 872488965)) (node (lf 16644571321) (lf 1026930672914726970) (lf 16644571321) (lf 16644571321)) (node (lf 15772475619) (lf 1103475378200330276) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 104465953325118) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 125358956118106) (lf 10134659219) (lf 10134659219)) (node (lf 8412670170696942895236) (lf 9150620994035402981440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126030764498763978) (lf 138001863196740) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3359091)) (node (node (lf 4228112411) (lf 954857687458938924) (lf 4228112411) (lf 4228112411)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8560172030501967134728) (lf 8523800663) (lf 8523800663)) (lf 116553870114827)) (node (node (lf 11068532857727317475340) (lf 1008926169741606964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159866671304) (lf 137998105182220) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326221) (lf 972862187813519386) (lf 3326221) (lf 3326221)) (lf 100061329932312))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (node (lf 11732417495893935570974) (lf 1026940568519524410) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 107598678076771388835266596) (lf 137999849930790) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 122058139484240) (lf 3293515) (lf 3293515))) (node (node (lf 47830836387863) (lf 136355146301546) (lf 47830836387863) (lf 47830836387863)) (node (lf 57730333745223) (lf 9150566955237920948296) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958119) (lf 134704670638160) (lf 1958119) (lf 1958119)) (lf 3391869)) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 51132995510293) (lf 138001863581764) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933528) (lf 7969759128750899150860) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1117002666804314119)) (node (node (lf 1564839) (lf 900819985864540214) (lf 1564839) (lf 1564839)) (node (lf 122610245066955) (lf 1103509461987557396) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 8191327234213792120864) (lf 3244315) (lf 3244315)) (lf 954873077803057176))) (node (node (node (lf 13422895236) (lf 119859653066816) (lf 13422895236) (lf 13422895236)) (node (lf 869299194305118368) (lf 128651317035066) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365787996386) (lf 1103486374122078256) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3359067) (lf 972885277557784644) (lf 3359067) (lf 3359067))) (node (node (lf 48930482233365) (lf 9150404810258172526636) (lf 48930482233365) (lf 48930482233365)) (node (lf 118760746287240) (lf 1117009263874195540) (lf 118760746287240) (lf 118760746287240)) (node (lf 679987) (lf 675614716265152520) (lf 679987) (lf 679987)) (lf 3892510731)) (node (node (lf 125905692565667) (lf 119852807700532) (lf 125905692565667) (lf 125905692565667)) (node (lf 48934106488855) (lf 1130496974085505032) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056381) (lf 738671707447132180) (lf 2056381) (lf 2056381)) (lf 426008)) (node (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451415) (lf 134700241387542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 8781623046772594769956) (lf 3326251) (lf 3326251)) (lf 123151745466392)))) (node (node (node (node (lf 286731) (lf 119858310889516) (lf 286731) (lf 286731)) (node (lf 7010591510958326464662) (lf 1026920779055136822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101313240) (lf 1103472079396962336) (lf 15101313240) (lf 15101313240)) (node (lf 3359035) (lf 972870983906623530) (lf 3359035) (lf 3359035))) (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (node (lf 125907571876035) (lf 8265123235300205346880) (lf 125907571876035) (lf 125907571876035)) (node (lf 1117020816129425608) (lf 138003608961118) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359079)) (node (node (lf 12684894349) (lf 9150449846254446313516) (lf 12684894349) (lf 12684894349)) (node (lf 7449747535) (lf 1053965465221333078) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 101164197134344) (lf 958565) (lf 958565)) (lf 94561892663307)) (node (node (lf 15772000427) (lf 109959619084340) (lf 15772000427) (lf 15772000427)) (node (lf 48933972287513) (lf 1130534357481406472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 972878684648833046) (lf 3514795) (lf 3514795)) (lf 1116987273641295896))) (node (node (node (lf 1409392645) (lf 15435874356) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957843482) (lf 116554004594746) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772442787) (lf 134701180829732) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 107764488126532) (lf 3178821) (lf 3178821))) (node (node (lf 10403111059) (lf 14630764634) (lf 10403111059) (lf 10403111059)) (node (lf 56630687899719) (lf 954873077937373256) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742821) (lf 138002265882694) (lf 7315742821) (lf 7315742821)) (lf 3506547)) (node (node (lf 6375858207) (lf 94566456410156) (lf 6375858207) (lf 6375858207)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 999873890375745544) (lf 7986667575) (lf 7986667575)) (lf 136347495333899)) (node (node (lf 103915460010125) (lf 119855223881780) (lf 103915460010125) (lf 103915460010125)) (node (lf 1117015867454554312) (lf 1130485979774369812) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 738678304516898848) (lf 3260687) (lf 3260687)) (lf 1116992771199516696))) (node (node (node (lf 73735) (lf 14227767354) (lf 73735) (lf 73735)) (node (lf 1581121) (lf 119855223881786) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 1103509463195516966) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342673) (lf 1071975470918910040) (lf 3342673) (lf 3342673))) (node (node (lf 84023517546408279781031942) (lf 864785690750517292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729796874309) (lf 1008916276150272072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1949872) (lf 138004682096720) (lf 1949872) (lf 1949872)) (lf 3506557)) (node (node (lf 11476967587) (lf 1116987274044571692) (lf 11476967587) (lf 11476967587)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 972854491232124940) (lf 2056315) (lf 2056315)) (lf 119852807929867)) (node (node (lf 35737416605713) (lf 1035927976698921014) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331868826) (lf 1130491477466808342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 855785095276511268) (lf 3211553) (lf 3211553)) (lf 1026930672914726936))) (node (node (node (lf 221195) (lf 128655746220096) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 1130514568956166192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 1044946171204288582) (lf 3490139) (lf 3490139))) (node (node (lf 10330573015638421454856) (lf 954857684640153644) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 58829979639883) (lf 9150566961834990714964) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 693629114774667272) (lf 2007267) (lf 2007267)) (lf 11543085063)) (node (node (lf 1026915284114751620) (lf 136347495383092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511432038939215151126) (lf 138001058430984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 7969759133148945661972) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 13422362648)) (node (node (lf 12282388627) (lf 954863182332723254) (lf 12282388627) (lf 12282388627)) (node (lf 15034212570) (lf 1130525562327777302) (lf 15034212570) (lf 15034212570)) (node (lf 3178801) (lf 882806693175001126) (lf 3178801) (lf 3178801)) (lf 8456421400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128654404042796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651826838) (lf 981890277923356730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 1130507970812559392) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 855785096081817648) (lf 3506491) (lf 3506491))) (node (node (lf 5436219409) (lf 14630469718) (lf 5436219409) (lf 5436219409)) (node (lf 14295834821) (lf 8412724209487914467392) (lf 14295834821) (lf 14295834821)) (node (lf 61030076801067) (lf 138004682702958) (lf 61030076801067) (lf 61030076801067)) (lf 3359083)) (node (node (lf 103364831690892) (lf 8043681230626878980140) (lf 103364831690892) (lf 103364831690892)) (node (lf 6375989319) (lf 125352782102614) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 999900281473581064) (lf 2007269) (lf 2007269)) (lf 981879282806915083)) (node (node (lf 26941055131685) (lf 1026937269984591924) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769369) (lf 1103475376589717516) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 7969714100451206758426) (lf 3211529) (lf 3211529)) (lf 5771788312))) (node (node (node (lf 4630683653) (lf 12214288438) (lf 4630683653) (lf 4630683653)) (node (lf 1548461) (lf 1035944469373550650) (lf 1548461) (lf 1548461)) (node (lf 59930430971973) (lf 1103503965503078436) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 12348686406) (lf 3162439) (lf 3162439))) (node (node (lf 29138736029715) (lf 136354475212896) (lf 29138736029715) (lf 29138736029715)) (node (lf 1646665) (lf 954873080621727816) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 138003205521478) (lf 69826438324327) (lf 69826438324327)) (lf 3424633)) (node (node (lf 53330676293657) (lf 8634058105779951190060) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 972852292208951304) (lf 2039929) (lf 2039929)) (lf 109955995090955)) (node (node (lf 846773498580074636) (lf 123153758814260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232909905947) (lf 1130496974890811412) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 101165807829024) (lf 3277077) (lf 3277077)) (lf 8456192024))) (node (node (node (lf 1122313) (lf 15301640250) (lf 1122313) (lf 1122313)) (node (lf 175926222913568) (lf 1117015860944044090) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 104458973921342) (lf 3473749) (lf 3473749))) (node (node (lf 1491095) (lf 1116987273641361452) (lf 1491095) (lf 1491095)) (node (lf 48933703852041) (lf 1035937873914544200) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947)) (lf 3408255)) (node (node (lf 15235113123) (lf 981884780365135924) (lf 15235113123) (lf 15235113123)) (node (lf 117112149942421) (lf 1103466580228128776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 828744804740546580) (lf 1007675) (lf 1007675)) (lf 1117012562409111563)) (node (node (lf 12953460909) (lf 7379562420672666271798) (lf 12953460909) (lf 12953460909)) (node (lf 6241869909) (lf 1103478675795738646) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 882795691616272420) (lf 3227941) (lf 3227941)) (lf 116554004594712))) (node (node (node (lf 9887652990688889487364) (lf 13422477384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 13624713411) (lf 954868679890862144) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 1103503966308384816) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375457) (lf 999917870841004102) (lf 3375457) (lf 3375457))) (node (node (lf 10404369013426501148682) (lf 1035922479140782124) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15772246211) (lf 1008922873220038740) (lf 15772246211) (lf 15772246211)) (node (lf 2023651) (lf 720650712538939400) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 1324087979878400006) (lf 105558888153140) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 66526426882133) (lf 134699301781512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371)) (lf 15033171992)) (node (node (lf 1387172460461588500) (lf 9150539923744552026166) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 972878685722574886) (lf 3309873) (lf 3309873)) (lf 1053965465221333016)))) (node (node (node (node (lf 1335443) (lf 475188) (lf 1335443) (lf 1335443)) (node (lf 136352328261814) (lf 1116998268757737530) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 1130525562998865952) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 8560262124484747264048) (lf 3309887) (lf 3309887))) (node (node (lf 5570207763) (lf 15704342614) (lf 5570207763) (lf 5570207763)) (node (lf 125907571875973) (lf 1008911878103760960) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609002) (lf 138001460625470) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391)) (node (node (lf 2214846487) (lf 954857684774584364) (lf 2214846487) (lf 2214846487)) (node (lf 1513254010252492816) (lf 9150593986731289870426) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 7969849198544423469064) (lf 8121147495) (lf 8121147495)) (lf 100059182432267)) (node (node (lf 59926403964965) (lf 123151745466420) (lf 59926403964965) (lf 59926403964965)) (node (lf 136904298930389) (lf 134702523580428) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7969786158045244817434) (lf 3326217) (lf 3326217)) (lf 100059450884120))) (node (node (node (lf 11074084997) (lf 12214517814) (lf 11074084997) (lf 11074084997)) (node (lf 69823350956091) (lf 128649974693946) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280644) (lf 1130496976098770982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 130854232637510) (lf 3293511) (lf 3293511))) (node (node (lf 14295408773) (lf 136354743648356) (lf 14295408773) (lf 14295408773)) (node (lf 40136939708425) (lf 1053952271081717832) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318350) (lf 138004682096710) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3539321)) (node (node (lf 15101075617) (lf 9150593961442522431532) (lf 15101075617) (lf 15101075617)) (node (lf 51132995624981) (lf 9150639028225121796196) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988130267224) (lf 8781623031379431981064) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 125351036928011)) (node (node (lf 1958065) (lf 1117021358502264884) (lf 1958065) (lf 1958065)) (node (lf 104576584825608357357961242) (lf 1103489670777962516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 87966299504672) (lf 3293463) (lf 3293463)) (lf 981890277923356696))) (node (node (node (lf 9740205143287027277830) (lf 1032250) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 106115557171377) (lf 1053968763756265530) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 134701583564842) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 8191327250706466537534) (lf 3408215) (lf 3408215))) (node (node (lf 18143619768329) (lf 7379517379178834346028) (lf 18143619768329) (lf 18143619768329)) (node (lf 128107668906181) (lf 981901273039814740) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007699) (lf 8559955857719852957704) (lf 1007699) (lf 1007699)) (lf 3539327)) (node (node (lf 55528894341157) (lf 105557411708980) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098995421161226388) (lf 1103472077786349576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007709) (lf 828750302298767380) (lf 1007709) (lf 1007709)) (lf 1117021358502264843)) (node (node (lf 1466419) (lf 8633941017687197483062) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 1103486372377247766) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 972867685371740196) (lf 3260711) (lf 3260711)) (lf 1053958868151468056))) (node (node (node (lf 253969) (lf 126457259802696) (lf 253969) (lf 253969)) (node (lf 15235375299) (lf 8486457142587358347328) (lf 15235375299) (lf 15235375299)) (node (lf 128108608659657) (lf 138001461477438) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 1071975465952673872) (lf 3514795) (lf 3514795))) (node (node (lf 10805797013) (lf 7379562415175108132908) (lf 10805797013) (lf 10805797013)) (node (lf 1654980) (lf 9150621005030519259220) (lf 1654980) (lf 1654980)) (node (lf 2056403) (lf 7010501413119470108680) (lf 2056403) (lf 2056403)) (lf 15033171975)) (node (node (lf 127005875298467) (lf 1035933474257109044) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287348761) (lf 134699301863432) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 1044916484390387732) (lf 3227907) (lf 3227907)) (lf 16643981336)) (node (node (lf 65425170161703) (lf 1116992771199778870) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332689952801) (lf 138001058578458) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 7969849215037097885734) (lf 3424565) (lf 3424565)) (lf 136347898544152))))) (node (node (node (node (node (lf 286725) (lf 109962706092076) (lf 286725) (lf 286725)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 12986944728738600452128) (lf 137999044706330) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408183) (lf 7969849217236121141290) (lf 3408183) (lf 3408183))) (node (node (lf 3288473613) (lf 119860995244116) (lf 3288473613) (lf 3288473613)) (node (lf 11953868501719538221060) (lf 1008911876090413120) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241481) (lf 134704671424600) (lf 15638241481) (lf 15638241481)) (lf 3457381)) (node (node (lf 12684845197) (lf 8412580083304722071596) (lf 12684845197) (lf 12684845197)) (node (lf 5436465227) (lf 1117012562409111638) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 7969759126551875895304) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1032199)) (node (node (lf 10994520700901422022666) (lf 981894675969933364) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66526963769429) (lf 1130525561388253192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163)) (lf 94563771711512))) (node (node (node (lf 1409359877) (lf 14630469684) (lf 1409359877) (lf 1409359877)) (node (lf 34638576050203) (lf 1053952271081603130) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 972881985465417790) (lf 3506497) (lf 3506497))) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (node (lf 47833655337027) (lf 1035933475868033088) (lf 47833655337027) (lf 47833655337027)) (node (lf 1126030764498763946) (lf 138001863278660) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3391859)) (node (node (lf 6375596059) (lf 981879282807259180) (lf 6375596059) (lf 6375596059)) (node (lf 5839167571) (lf 1035947769519194202) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 909801896486158344) (lf 8523800631) (lf 8523800631)) (lf 5771788299)) (node (node (lf 11068532859376786243596) (lf 1026940568519524404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136354476007636) (lf 1103509461450686476) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 1044919782925189146) (lf 3162383) (lf 3162383)) (lf 981884780365135896))) (node (node (node (lf 11074183301) (lf 12214845494) (lf 11074183301) (lf 11074183301)) (node (lf 11732696719070832541726) (lf 1035947767908483130) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 107598678076773038304034852) (lf 1130514568285077542) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178833) (lf 127555697705040) (lf 3178833) (lf 3178833))) (node (node (lf 47832447000599) (lf 15704506474) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933166964745) (lf 981894678385999944) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927409) (lf 134705073340496) (lf 16040927409) (lf 16040927409)) (lf 3416479)) (node (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 102762974726248130400632900) (lf 138002266234954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933496) (lf 7969786150348663422988) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1117002666804314123)) (node (node (lf 1958055) (lf 954863182198292534) (lf 1958055) (lf 1958055)) (node (lf 122610245001371) (lf 1130531059751780372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083)) (lf 109956934729752))) (node (node (node (lf 1638537) (lf 123158187999296) (lf 1638537) (lf 1638537)) (node (lf 869299194305052832) (lf 136347898544186) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1071984270166999206) (lf 1130507971886301232) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 1044942872669454404) (lf 3391835) (lf 3391835))) (node (node (lf 48929945329673) (lf 819749698637578284) (lf 48929945329673) (lf 48929945329673)) (node (lf 127556839309448) (lf 116556688965716) (lf 127556839309448) (lf 127556839309448)) (node (lf 111830139851395718072385586) (lf 8559964864919107715080) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 5771558923)) (node (node (lf 125905692565637) (lf 123151745237044) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232641470487) (lf 1103478674856214536) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 8560027921910960783380) (lf 2007229) (lf 2007229)) (lf 12214255640)) (node (node (lf 3959840803) (lf 8412616117599299239990) (lf 3959840803) (lf 3959840803)) (node (lf 69825364418639) (lf 1103500666028621846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789)) (lf 125351037157400)))) (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (node (lf 9076653869361651925158) (lf 1035927978309894198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958062240) (lf 1130496975696117792) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391803) (lf 8191327239711350259754) (lf 3391803) (lf 3391803))) (node (node (lf 5435957257) (lf 128657088397396) (lf 5435957257) (lf 5435957257)) (node (lf 14295802051) (lf 8412697187890150195264) (lf 14295802051) (lf 14295802051)) (node (lf 1925227) (lf 134705745166440) (lf 1925227) (lf 1925227)) (lf 3408231)) (node (node (lf 12684796045) (lf 864785694911365164) (lf 12684796045) (lf 12684796045)) (node (lf 5302214727) (lf 1117015860944044118) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 909828288926007304) (lf 958549) (lf 958549)) (lf 954857684640038919)) (node (node (lf 129204227498147) (lf 116554004594740) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426865689) (lf 1130485979237498892) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 1044936278686892054) (lf 3547567) (lf 3547567)) (lf 3892740120))) (node (node (node (lf 2483134469) (lf 15704342580) (lf 2483134469) (lf 2483134469)) (node (lf 11585104749883086422042) (lf 981901273039798330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8634112179769926238370) (lf 134701180911652) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 107764488208452) (lf 3195205) (lf 3195205))) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (node (lf 98530627489893313900199942) (lf 8265096218100487585864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 16442327110) (lf 7315742765) (lf 7315742765)) (lf 3252619)) (node (node (lf 1318945) (lf 8265123224305089069100) (lf 1318945) (lf 1318945)) (node (lf 14295916739) (lf 8634103170363527299168) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1044909887320539144) (lf 16712130791) (lf 16712130791)) (lf 8456142859)) (node (node (lf 846773498580123812) (lf 1026943867054456884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794139) (lf 1130491477332590612) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455)) (lf 100064014286872))) (node (node (node (lf 188423) (lf 704570) (lf 188423) (lf 188423)) (node (lf 35738356162593) (lf 1026943867054456890) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 1130534359494672422) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375445) (lf 882809985267433534) (lf 3375445) (lf 3375445))) (node (node (lf 12215050386) (lf 954857684640104492) (lf 12215050386) (lf 12215050386)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973810352) (lf 1103503968992739416) (lf 15973810352) (lf 15973810352)) (lf 3539325)) (node (node (lf 12013838499) (lf 864791188308672564) (lf 12013838499) (lf 12013838499)) (node (lf 102762974726248130400518164) (lf 1130484879457419272) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040507) (lf 8191327223218675843084) (lf 1040507) (lf 1040507)) (lf 8456421387)) (node (node (lf 1369129474381414416) (lf 1053942375476838454) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1126021967331803290) (lf 1103472078725873686) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321)) (lf 1053952271081603096))) (node (node (node (lf 352267) (lf 136352327729216) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 8633977051981774651456) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 134701986218032) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 118753162035270) (lf 3539291) (lf 3539291))) (node (node (lf 1269787) (lf 94563771826220) (lf 1269787) (lf 1269787)) (node (lf 12175256455500754599946) (lf 981901275455766612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 8559982879317617229832) (lf 2007251) (lf 2007251)) (lf 11543085067)) (node (node (lf 125355399856260) (lf 8456192052) (lf 125355399856260) (lf 125355399856260)) (node (lf 1777753) (lf 1103486371437723656) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 855785094202769428) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 14227767320)) (node (node (lf 1387172460461703204) (lf 8043735279319965663286) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15034212570) (lf 1103509462121775126) (lf 15034212570) (lf 15034212570)) (node (lf 3211569) (lf 101166210400294) (lf 3211569) (lf 3211569)) (lf 1008926169741606936)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 9076653868811560468630) (lf 1026926274868150330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 137999447359520) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875))) (node (node (lf 1204243) (lf 15033172054) (lf 1204243) (lf 1204243)) (node (lf 15369576645) (lf 8486511185782886891584) (lf 15369576645) (lf 15369576645)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 103364428988556) (lf 8486403088396713525292) (lf 103364428988556) (lf 103364428988556)) (node (lf 7449731143) (lf 1117019159478976598) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 1044936277747367944) (lf 2007253) (lf 2007253)) (lf 1053936877918584839)) (node (node (lf 26941055131661) (lf 1117009263874179124) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426767385) (lf 1130496974353940492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913)) (lf 123151745187864))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (node (lf 1564735) (lf 1053958868151468090) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 1103509463061299236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 118759604551750) (lf 3211591) (lf 3211591))) (node (node (lf 46732801155093) (lf 15033417824) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535120453701) (lf 981894675970048072) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 134705073340486) (lf 61030076833871) (lf 61030076833871)) (lf 3449251)) (node (node (lf 10625612834976808763408) (lf 9150566939844758159404) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981901281160872082) (lf 9150639026026098540640) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872496543863466164312) (lf 999873890375827464) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116553870163979)) (node (node (lf 1450155) (lf 1117018059967332404) (lf 1450155) (lf 1450155)) (node (lf 52232909840411) (lf 134702523645972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391)) (lf 900825483422728216))) (node (node (node (lf 9739988966106397196292) (lf 15435874362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106115691389105) (lf 123153758814266) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 134701583482922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 972881979022819390) (lf 3490133) (lf 3490133))) (node (node (lf 18143619768341) (lf 94566456131628) (lf 18143619768341) (lf 18143619768341)) (node (lf 57729796874249) (lf 9150639012831959007304) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931)) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 1008906378532012084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311307415701) (lf 1130488177992351752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 675621313334919188) (lf 2056427) (lf 2056427)) (lf 1117015860944044039)) (node (node (lf 1450157) (lf 8043645207327418089526) (lf 1450157) (lf 1450157)) (node (lf 6510321749) (lf 1130500273559961622) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407)) (lf 981901273039798296))) (node (node (node (lf 1206973497100812292) (lf 119860189937736) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1130525564072607792) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 1071975465952673862) (lf 3408225) (lf 3408225))) (node (node (lf 85232590957989897410068490) (lf 1053936877918699564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15772377291) (lf 8634103163766457532500) (lf 15772377291) (lf 15772377291)) (node (lf 2023635) (lf 7969714090555602108424) (lf 2023635) (lf 2023635)) (lf 14227767303)) (node (node (lf 1324114368157466630) (lf 981890277923356724) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48934106603545) (lf 137997836664840) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 81369229738004) (lf 3187075) (lf 3187075)) (lf 15301640216)) (node (node (lf 1499191) (lf 981884780365398070) (lf 1499191) (lf 1499191)) (node (lf 53332690051161) (lf 1130494776270176282) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326257) (lf 999900283486847014) (lf 3326257) (lf 3326257)) (lf 1117015860944044056)))) (node (node (node (node (lf 1597587) (lf 12885426228) (lf 1597587) (lf 1597587)) (node (lf 136352328261814) (lf 954873077803057210) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772459235) (lf 1103509462792863776) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 8781623053369664536624) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 16643981398) (lf 1812127763) (lf 1812127763)) (node (lf 15369674949) (lf 8486529200181396406336) (lf 15369674949) (lf 15369674949)) (node (lf 109412288167125515646877738) (lf 1103500668712976446) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309935)) (node (node (lf 4228128799) (lf 8043735273822407524396) (lf 4228128799) (lf 4228128799)) (node (lf 1513262256791076880) (lf 1008926171754922074) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147479) (lf 882780298453483528) (lf 8121147479) (lf 8121147479)) (lf 3892740107)) (node (node (lf 26941055082509) (lf 125351037157428) (lf 26941055082509) (lf 26941055082509)) (node (lf 136903762026697) (lf 1130507969470382092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 101165405093914) (lf 3178765) (lf 3178765)) (lf 864791188308672536))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (node (lf 69823350956087) (lf 136347495612474) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076773038304280612) (lf 134702523793446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 111063023091786) (lf 3342663) (lf 3342663))) (node (node (lf 116558232961156) (lf 15301853284) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933703852103) (lf 1117002666804428872) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648386740300070990) (lf 138002265931850) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3187075)) (node (node (lf 15033958561) (lf 1008900882987483180) (lf 15033958561) (lf 15033958561)) (node (lf 51133264076869) (lf 1117019159881777254) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456473) (lf 8560289124092278980616) (lf 136905775456473) (lf 136905775456473)) (lf 128649974464523)) (node (node (lf 1400999) (lf 128651317035060) (lf 1400999) (lf 1400999)) (node (lf 104576584825608357357895706) (lf 137998641971220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 972865486348402720) (lf 3408153) (lf 3408153)) (lf 1026926274868150296))) (node (node (node (lf 1122436) (lf 109964048269376) (lf 1122436) (lf 1122436)) (node (lf 106115557105825) (lf 1117019159478976570) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 138000118448170) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 107757508804676) (lf 3424599) (lf 3424599))) (node (node (lf 48930482233367) (lf 7822239236948668891180) (lf 48930482233367) (lf 48930482233367)) (node (lf 119310502109321) (lf 1008922871206690900) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007667) (lf 6051207670890045292552) (lf 1007667) (lf 1007667)) (lf 196615)) (node (node (lf 55528894275589) (lf 109955995090996) (lf 55528894275589) (lf 55528894275589)) (node (lf 1098997070629994644) (lf 1130493675550572552) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 958557) (lf 720657309608706068) (lf 958557) (lf 958557)) (lf 136347898544135)) (node (node (lf 3691421747) (lf 7822320307239519846454) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 1130507970141470742) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 1044925280483409956) (lf 3309863) (lf 3309863)) (lf 1117009263874179096))) (node (node (node (lf 647199) (lf 128656283091016) (lf 647199) (lf 647199)) (node (lf 1613893) (lf 8634031095177303195712) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 134703329247300) (lf 16712016103) (lf 16712016103)) (node (lf 3539297) (lf 1044957166320730192) (lf 3539297) (lf 3539297))) (node (node (lf 10805797005) (lf 7822284272944942678060) (lf 10805797005) (lf 10805797005)) (node (lf 13557596300) (lf 9150639019429028773972) (lf 13557596300) (lf 13557596300)) (node (lf 2056371) (lf 738665110377365512) (lf 2056371) (lf 2056371)) (lf 15033171979)) (node (node (lf 15503646887) (lf 1053947873035026484) (lf 15503646887) (lf 15503646887)) (node (lf 66526426882121) (lf 137997836746760) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 828750302432985110) (lf 3252619) (lf 3252619)) (lf 1032216)) (node (node (lf 11437512784544503578662) (lf 100064014549046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332555800609) (lf 1130507970409906202) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 8191327237512327004198) (lf 3473717) (lf 3473717)) (lf 11543150636))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 12986944727638820388896) (lf 1130525562596212762) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 7969876238833885413418) (lf 3424567) (lf 3424567))) (node (node (lf 5435957261) (lf 123159530176596) (lf 5435957261) (lf 5435957261)) (node (lf 11953940559313576148996) (lf 1026926274868330560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 138003206307928) (lf 136904835899593) (lf 136904835899593)) (lf 3506533)) (node (node (lf 10805747853) (lf 8486367059599694495788) (lf 10805747853) (lf 10805747853)) (node (lf 5436465223) (lf 1026943867054456918) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 855785093397463048) (lf 2007157) (lf 2007157)) (lf 1032203)) (node (node (lf 10994736873683535806474) (lf 1008916274136809524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287332377) (lf 1103509461182251016) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 855785094336987158) (lf 3350935) (lf 3350935)) (lf 981879282806915096))) (node (node (node (lf 2483101701) (lf 15033172020) (lf 2483101701) (lf 2483101701)) (node (lf 11585104751532957909034) (lf 1117002666804314170) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 999903583229689918) (lf 3522881) (lf 3522881))) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 1126030764498567338) (lf 1130525565414785092) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424627)) (node (node (lf 4228112407) (lf 1008900880974135340) (lf 4228112407) (lf 4228112407)) (node (lf 6107603027) (lf 9150639022727563657306) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 74772159971336) (lf 7986798679) (lf 7986798679)) (lf 119852807651339)) (node (node (lf 95119232770189) (lf 1035947767908483124) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354006204616) (lf 1130534357749841932) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211535) (lf 972862187813601306) (lf 3211535) (lf 3211535)) (lf 1008906378532012056))) (node (node (node (lf 13221666949) (lf 12885426234) (lf 13221666949) (lf 13221666949)) (node (lf 12953575607) (lf 1053962166686400570) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425541) (lf 137999850012710) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211601) (lf 999917876880851032) (lf 3211601) (lf 3211601))) (node (node (lf 84022336846697872777953286) (lf 16644030584) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729259986953) (lf 8412724213885960978504) (lf 57729259986953) (lf 57729259986953)) (node (lf 1949928) (lf 138003608223824) (lf 1949928) (lf 1949928)) (lf 3441021)) (node (node (lf 3422904355) (lf 9150638997438796218412) (lf 3422904355) (lf 3422904355)) (node (lf 102762974726248130400632852) (lf 138003608412254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521802424) (lf 855785093665898508) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116554004594699)) (node (node (lf 1958079) (lf 981884780365168694) (lf 1958079) (lf 1958079)) (node (lf 120410684874907) (lf 1130534358286712852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7969759141945038684196) (lf 3293467) (lf 3293467)) (lf 981894675969933336))) (node (node (node (lf 13422895236) (lf 125357211287616) (lf 13422895236) (lf 13422895236)) (node (lf 869298094524989600) (lf 7822320312737077985344) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108013067185963174) (lf 134701986136112) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440987) (lf 8191327254005001420868) (lf 3440987) (lf 3440987))) (node (node (lf 48930482233353) (lf 864785690750566444) (lf 48930482233353) (lf 48930482233353)) (node (lf 127557845983368) (lf 8265123246295321624660) (lf 127557845983368) (lf 127557845983368)) (node (lf 2023669) (lf 828747002958528520) (lf 2023669) (lf 2023669)) (lf 119852807421963)) (node (node (lf 94569074278532) (lf 125351036928052) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232641372183) (lf 1130500272620437512) (lf 52232641372183) (lf 52232641372183)) (node (lf 16779215036) (lf 828753600833699860) (lf 16779215036) (lf 16779215036)) (lf 475160)) (node (node (lf 3959840787) (lf 9150485880549023481910) (lf 3959840787) (lf 3959840787)) (node (lf 69825364418591) (lf 1130522263792844822) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440941) (lf 828759099599880230) (lf 3440941) (lf 3440941)) (lf 128649974693912)))) (node (node (node (node (lf 548883) (lf 125355869110316) (lf 548883) (lf 548883)) (node (lf 9076653869361651925142) (lf 1116992771602710582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101313184) (lf 1130500274231050272) (lf 15101313184) (lf 15101313184)) (node (lf 3440955) (lf 8560262121186212380714) (lf 3440955) (lf 3440955))) (node (node (lf 3288604689) (lf 136353669906516) (lf 3288604689) (lf 3288604689)) (node (lf 15369543875) (lf 9150566950839874437184) (lf 15369543875) (lf 15369543875)) (node (lf 61030211084363) (lf 138004280049768) (lf 61030211084363) (lf 61030211084363)) (lf 3424615)) (node (node (lf 87971266199692) (lf 7822320301741961707564) (lf 87971266199692) (lf 87971266199692)) (node (lf 6375989323) (lf 123153758814294) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 101164197216264) (lf 958517) (lf 958517)) (lf 94563771711499)) (node (node (lf 128654404575394) (lf 981901273039798324) (lf 128654404575394) (lf 128654404575394)) (node (lf 66526963769417) (lf 1130488178260787212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 1044917583902015510) (lf 3383707) (lf 3383707)) (lf 109955995041816))) (node (node (node (lf 4630618117) (lf 16643981364) (lf 4630618117) (lf 4630618117)) (node (lf 12953559213) (lf 1008922871206674490) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 137999715794980) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 972885284000301124) (lf 3227973) (lf 3227973))) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (node (lf 98531217785703672605851654) (lf 8412670170690432434248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 16844980294) (lf 7315693613) (lf 7315693613)) (lf 3375481)) (node (node (lf 53330676293663) (lf 8412697176895033917484) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295916691) (lf 9150612004428334268512) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 909801896888844296) (lf 16712130743) (lf 16712130743)) (lf 100059450884107)) (node (node (lf 846773498580123788) (lf 1035951066443415604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52233044189211) (lf 1103472078591655956) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 7969759139746015428640) (lf 3326223) (lf 3326223)) (lf 105557411708952))) (node (node (node (lf 319495) (lf 14630469690) (lf 319495) (lf 319495)) (node (lf 175926223028272) (lf 1035951066443415610) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 1103478677137915946) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 882809985938522174) (lf 3391829) (lf 3391829))) (node (node (lf 1237138) (lf 94563771777068) (lf 1237138) (lf 1237138)) (node (lf 48933166948361) (lf 1026930674659786824) (lf 48933166948361) (lf 48933166948361)) (node (lf 1900720) (lf 1130525566756962392) (lf 1900720) (lf 1900720)) (lf 3359103)) (node (node (lf 15235063971) (lf 900819985864507444) (lf 15235063971) (lf 15235063971)) (node (lf 119311307530437) (lf 1103464381204840456) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 8560262104693537964044) (lf 1007723) (lf 1007723)) (lf 1026940568519524363)) (node (node (lf 167129056116752) (lf 1116992771199549494) (lf 167129056116752) (lf 167129056116752)) (node (lf 1126020317460381850) (lf 1130494776001740822) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 855774094523088932) (lf 3277089) (lf 3277089)) (lf 1117002666804314136))) (node (node (node (lf 614411) (lf 12885934144) (lf 614411) (lf 614411)) (node (lf 5570601027) (lf 9150485886046581620800) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 138000521101360) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211615) (lf 122052099571782) (lf 3211615) (lf 3211615))) (node (node (lf 10404224882845061103626) (lf 981879282807029804) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12175328513094792527882) (lf 8412724220483030745172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 828750301493461000) (lf 2007219) (lf 2007219)) (lf 425995)) (node (node (lf 125355869642884) (lf 900825483422728244) (lf 125355869642884) (lf 125355869642884)) (node (lf 53332287348821) (lf 1130507969201946632) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 101165002522644) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 704536)) (node (node (lf 1387172460461703188) (lf 8412670160794827784246) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1835231) (lf 1130534358420930582) (lf 1835231) (lf 1835231)) (node (lf 3244337) (lf 909828290939273254) (lf 3244337) (lf 3244337)) (lf 1026940568519524376)))) (node (node (node (node (lf 1335429) (lf 11543756844) (lf 1335429) (lf 1335429)) (node (lf 136902151184567) (lf 1035933474257109050) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 1103500666699710496) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 7969849220534656024624) (lf 3244351) (lf 3244351))) (node (node (lf 1543675923) (lf 15301640278) (lf 1543675923) (lf 1543675923)) (node (lf 13490495621) (lf 8634085138372831739968) (lf 13490495621) (lf 13490495621)) (node (lf 58830516477995) (lf 138001460543550) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 103364831641740) (lf 9150485875051465343020) (lf 103364831641740) (lf 103364831641740)) (node (lf 7449862223) (lf 126452293746774) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 855758700689211400) (lf 2023543) (lf 2023543)) (lf 1116987273641295879)) (node (node (lf 59926672416811) (lf 116556688949300) (lf 59926672416811) (lf 59926672416811)) (node (lf 103971162662587912732344344) (lf 1103478675124649996) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260681) (lf 747682205236772890) (lf 3260681) (lf 3260681)) (lf 125351036878872))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (node (lf 35738356244535) (lf 1117009263874179130) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1130534359360454692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 122058139484230) (lf 3227975) (lf 3227975))) (node (node (lf 10182981044251920580612) (lf 126459138850916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 48933166964805) (lf 1008916274136924232) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 138003608223814) (lf 69826438324303) (lf 69826438324303)) (lf 3473785)) (node (node (lf 10625756950164884619280) (lf 981879285223211052) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1744981) (lf 1117015861346893920) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 1044909887320621064) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 5771837451)) (node (node (lf 1450151) (lf 1117019159478976564) (lf 1450151) (lf 1450151)) (node (lf 50033349713947) (lf 138001058529300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 855771895499833376) (lf 3227927) (lf 3227927)) (lf 954868679756480536))) (node (node (node (lf 79791760533807327459983364) (lf 15704342586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106115691389089) (lf 1035953265466703930) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 138000118366250) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 972881979022901310) (lf 3539285) (lf 3539285))) (node (node (lf 13745439023113) (lf 819749694074175532) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135754527527676485877828) (lf 1053952272424058952) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974899) (lf 666607516339306504) (lf 974899) (lf 974899)) (lf 3473791)) (node (node (lf 1351717) (lf 1116992771199516724) (lf 1351717) (lf 1351717)) (node (lf 1098997070630109380) (lf 1103469878763061256) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056411) (lf 8559964871516177481748) (lf 2056411) (lf 2056411)) (lf 1117018059967332363)) (node (node (lf 1581233) (lf 8412580088802280210486) (lf 1581233) (lf 1581233)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 90165322760228) (lf 3211559) (lf 3211559)) (lf 1008922871206674456))) (node (node (node (lf 1155205) (lf 123158724870216) (lf 1155205) (lf 1155205)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 15638257893) (lf 1130534360165761072) (lf 15638257893) (lf 15638257893)) (node (lf 3440993) (lf 1044957166320730182) (lf 3440993) (lf 3440993))) (node (node (lf 14698111123) (lf 1116987273641410604) (lf 14698111123) (lf 14698111123)) (node (lf 128657491845314) (lf 9150611997831264501844) (lf 128657491845314) (lf 128657491845314)) (node (lf 2023603) (lf 8560009900915381501960) (lf 2023603) (lf 2023603)) (lf 14227767307)) (node (node (lf 10847144912192639614982) (lf 1008911876090232884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53332287348809) (lf 1103492968507588616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 1044916484390305812) (lf 3195139) (lf 3195139)) (lf 15435874328)) (node (node (lf 34638307680295) (lf 1008906378532274230) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690051105) (lf 1130496975293464602) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375413) (lf 1044936279760633894) (lf 3375413) (lf 3375413)) (lf 123153758814232)))) (node (node (node (node (lf 1597603) (lf 13422362676) (lf 1597603) (lf 1597603)) (node (lf 16644513974) (lf 109956934729786) (lf 16644513974) (lf 16644513974)) (node (lf 15369789635) (lf 1130534359092019232) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 882809992917844030) (lf 3375425) (lf 3375425))) (node (node (lf 3422773267) (lf 1032278) (lf 3422773267) (lf 3422773267)) (node (lf 14295801989) (lf 8634103152771341254720) (lf 14295801989) (lf 14295801989)) (node (lf 109412288176132714901618730) (lf 1130525565012131902) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3342703)) (node (node (lf 6375612447) (lf 8265096202707324796972) (lf 6375612447) (lf 6375612447)) (node (lf 12396644407632502259728) (lf 8634103167064992415834) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 882780299124572168) (lf 8121147447) (lf 8121147447)) (lf 105557411659787)) (node (node (lf 59926672416805) (lf 136347495612468) (lf 59926672416805) (lf 59926672416805)) (node (lf 136904298930377) (lf 1103489670241091596) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 101165405175834) (lf 3195149) (lf 3195149)) (lf 900819985864507416))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (node (lf 69823350956063) (lf 8456421434) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598382910851810972958756) (lf 138001058676774) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457353) (lf 972888582535184458) (lf 3457353) (lf 3457353))) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 109959619199048) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943847) (lf 1130525565817438282) (lf 16040943847) (lf 16040943847)) (lf 3219847)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 51133264076821) (lf 1117021358905032810) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775456441) (lf 7969732107153134878732) (lf 136905775456441) (lf 136905775456441)) (lf 136347495383051)) (node (node (lf 1564843) (lf 136347898544180) (lf 1564843) (lf 1564843)) (node (lf 104576584816600607743361050) (lf 1130514567077117972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424537) (lf 1044923081460072480) (lf 3424537) (lf 3424537)) (lf 1116998268757737496))) (node (node (node (lf 13422895236) (lf 116561118134336) (lf 13422895236) (lf 13422895236)) (node (lf 106115288670369) (lf 126452293746746) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 1130525563669954602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 972885277557702724) (lf 3490135) (lf 3490135))) (node (node (lf 48929945346057) (lf 8043600165833586163756) (lf 48929945346057) (lf 48929945346057)) (node (lf 128106595131529) (lf 1026937269984608340) (lf 128106595131529) (lf 128106595131529)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091)) (lf 196619)) (node (node (lf 10773348923200854310916) (lf 116553870164020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 52232775721031) (lf 1130494775062216712) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 8560009907512451268628) (lf 893021) (lf 893021)) (lf 136347898544139)) (node (node (lf 3959857203) (lf 900819986804178998) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701903) (lf 137998776188950) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 8191327236412815376420) (lf 3195179) (lf 3195179)) (lf 116556688949272))) (node (node (node (lf 9961593097067841011718) (lf 136352864600136) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 55531042021443) (lf 9150539929242110165056) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257865) (lf 16443179078) (lf 15638257865) (lf 15638257865)) (lf 3375461)) (node (node (lf 12684894363) (lf 864785692227010604) (lf 12684894363) (lf 12684894363)) (node (lf 1654924) (lf 1117009264277127252) (lf 1654924) (lf 1654924)) (node (lf 1859795) (lf 738665111048454152) (lf 1859795) (lf 1859795)) (lf 15301640203)) (node (node (lf 1400875) (lf 1116998268757737524) (lf 1400875) (lf 1400875)) (node (lf 48934106505241) (lf 1103500665089097736) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 720658409120333846) (lf 3260675) (lf 3260675)) (lf 94561490010136)) (node (node (lf 11437512784544503578646) (lf 8265123229802647207990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287299617) (lf 1130511268944838682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 7969786166841337839658) (lf 3506485) (lf 3506485)) (lf 100067101294636))))) (node (node (node (node (node (lf 155655) (lf 11543429164) (lf 155655) (lf 155655)) (node (lf 101717107859607) (lf 1008906380545622070) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179297) (lf 1130534358689366042) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 972870983906541610) (lf 3522871) (lf 3522871))) (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (node (lf 13490495683) (lf 1116998268757917760) (lf 13490495683) (lf 13490495683)) (node (lf 16712016073) (lf 134705074077790) (lf 16712016073) (lf 16712016073)) (lf 3539301)) (node (node (lf 12684894357) (lf 8633941012189639344172) (lf 12684894357) (lf 12684894357)) (node (lf 6376005711) (lf 1035951066443415638) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 882806691161735176) (lf 991349) (lf 991349)) (lf 94561892663303)) (node (node (lf 10994736881380117200906) (lf 1117002666804314164) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426865737) (lf 1130531058946473992) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 101165136740374) (lf 3449251) (lf 3449251)) (lf 1008900880973791256))) (node (node (node (lf 4630585349) (lf 15301640244) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751532957909018) (lf 109959619084346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772442819) (lf 1130507971080994852) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 1116998269160849472) (lf 47834058006599) (lf 47834058006599)) (node (lf 1126029114627145898) (lf 1130534361507938372) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3473779)) (node (node (lf 6375596055) (lf 1116987273641639980) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 1117012562812010586) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 972852292208869384) (lf 7986798647) (lf 7986798647)) (lf 125351036878859)) (node (node (lf 97318390243469) (lf 1117012562409111604) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007624) (lf 1103464382010146836) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244303) (lf 8781623041275036631066) (lf 3244303) (lf 3244303)) (lf 1053942375476805656))) (node (node (node (lf 13221798021) (lf 13422362682) (lf 13221798021) (lf 13221798021)) (node (lf 12886466742) (lf 1117012562409111610) (lf 12886466742) (lf 12886466742)) (node (lf 128108474179749) (lf 1130525563401519142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 1044953873154637912) (lf 3244369) (lf 3244369))) (node (node (lf 84023517438318590189256710) (lf 94561892728876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973810352) (lf 134705744511056) (lf 15973810352) (lf 15973810352)) (lf 3473789)) (node (node (lf 11208532131) (lf 1053936879261270060) (lf 11208532131) (lf 11208532131)) (node (lf 102762974708232082422267924) (lf 138004682154094) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121530463204868280) (lf 972878683977744396) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 981901273039798283)) (node (node (lf 1450033) (lf 1026920777309962294) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 1130488178931875862) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785)) (lf 1008916274136809496))) (node (node (node (lf 106507) (lf 126456722931776) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 900825484362317888) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 138000521019440) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473755) (lf 8781623064364780814404) (lf 3473755) (lf 3473755))) (node (node (lf 10330573015638421454868) (lf 900814488306401324) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663051) (lf 8412697198885266473044) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 693629114103578632) (lf 2056437) (lf 2056437)) (lf 125351036649483)) (node (node (lf 125355869642914) (lf 126450682773556) (lf 125355869642914) (lf 125355869642914)) (node (lf 103367511432038939215151174) (lf 134702523547656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 7969741118750436147220) (lf 69826438225983) (lf 69826438225983)) (lf 12885426200)) (node (node (lf 12282388643) (lf 900819989488533558) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 1103503964563554326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325)) (lf 136347495612440)))) (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (node (lf 9076626847213796245654) (lf 900825483422728250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101264032) (lf 134702523744288) (lf 15101264032) (lf 15101264032)) (node (lf 3473723) (lf 8781623050071129653290) (lf 3473723) (lf 3473723))) (node (node (lf 5436088337) (lf 14228111444) (lf 5436088337) (lf 5436088337)) (node (lf 125908377182403) (lf 981890280339488832) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030211084331) (lf 134706147819630) (lf 61030211084331) (lf 61030211084331)) (lf 3457383)) (node (node (lf 103364831690900) (lf 900814489246040108) (lf 103364831690900) (lf 103364831690900)) (node (lf 7449731147) (lf 1035953265466703958) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 972878683709308936) (lf 2040053) (lf 2040053)) (lf 981879282806915079)) (node (node (lf 1417261) (lf 1008922871206674484) (lf 1417261) (lf 1417261)) (node (lf 53332287234073) (lf 1103472078054785036) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 720660608143589402) (lf 3178761) (lf 3178761)) (lf 116553870114840))) (node (node (node (lf 2483200005) (lf 1032244) (lf 2483200005) (lf 2483200005)) (node (lf 1581245) (lf 1026937269984591930) (lf 1581245) (lf 1581245)) (node (lf 55531981545509) (lf 1103500666968145956) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260741) (lf 111063023042630) (lf 3260741) (lf 3260741))) (node (node (lf 1220629) (lf 128657893703776) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848774) (lf 9150539933640156676168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 134704670638150) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 53328528744465) (lf 8486484153190006341676) (lf 53328528744465) (lf 53328528744465)) (node (lf 14698569923) (lf 1026943868799320160) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8560199052099731406856) (lf 16577781943) (lf 16577781943)) (lf 954863182198259723)) (node (node (lf 846771849111306380) (lf 1117015860944044084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133398212635) (lf 1130494775867523092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 101165807747104) (lf 3227925) (lf 3227925)) (lf 109955995090968))) (node (node (node (lf 581639) (lf 15033172026) (lf 581639) (lf 581639)) (node (lf 175926223028256) (lf 1053965465221333050) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867796758692) (lf 1130500274902138922) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424597) (lf 7969876249829001691198) (lf 3424597) (lf 3424597))) (node (node (lf 12215050386) (lf 1026915279751774252) (lf 12215050386) (lf 12215050386)) (node (lf 57729259970569) (lf 9150620998433449492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007735) (lf 1130534362850115672) (lf 1007735) (lf 1007735)) (lf 3383707)) (node (node (lf 12013887651) (lf 100061329932340) (lf 12013887651) (lf 12013887651)) (node (lf 119311307530389) (lf 1130485978969063432) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 8781623033578455236620) (lf 1007707) (lf 1007707)) (lf 1053962166686400523)) (node (node (lf 167130062790672) (lf 100064014319670) (lf 167130062790672) (lf 167130062790672)) (node (lf 6510321755) (lf 1130496975025029142) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 7969849213937586257956) (lf 3195173) (lf 3195173)) (lf 109959619084312))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (node (lf 5033746499) (lf 900825487046672448) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1103500667773452336) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 127550328799302) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1008900880973905964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14698504387) (lf 9150593983432754987092) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 720650711867850760) (lf 2056439) (lf 2056439)) (lf 475147)) (node (node (lf 1368103) (lf 954868679756480564) (lf 1368103) (lf 1368103)) (node (lf 48934106603593) (lf 1130511267736879112) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544365527102) (lf 972878684514615316) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 14630469656)) (node (node (lf 11363716796102272647188) (lf 8634031089679745056822) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1827034) (lf 1130491477735243802) (lf 1827034) (lf 1827034)) (node (lf 3260721) (lf 101166210482214) (lf 3260721) (lf 3260721)) (lf 1117012562409111576)))) (node (node (node (node (lf 1597573) (lf 12214255668) (lf 1597573) (lf 1597573)) (node (lf 12886417590) (lf 1053947873035026490) (lf 12886417590) (lf 12886417590)) (node (lf 7181492323) (lf 1130522264463933472) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 8191327243009885143088) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 15435874390) (lf 1812111379) (lf 1812111379)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609034) (lf 1130514569895690302) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 2214846491) (lf 900814491930394668) (lf 2214846491) (lf 2214846491)) (node (lf 12396644407632502259728) (lf 136347898544214) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 855758701360300040) (lf 8523817079) (lf 8523817079)) (lf 1116987273641295883)) (node (node (lf 24741897609229) (lf 119852807929908) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709622493385) (lf 1130500272888872972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 7969759136447480545306) (lf 3293449) (lf 3293449)) (lf 136347495333912))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (node (lf 35738356244511) (lf 116556688949306) (lf 35738356244511) (lf 35738356244511)) (node (lf 59930162274341) (lf 1103475378334548006) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 127555697705030) (lf 3260743) (lf 3260743))) (node (node (lf 14295408787) (lf 128658162139236) (lf 14295408787) (lf 14295408787)) (node (lf 57729259987013) (lf 1026930672914841672) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 134705744511046) (lf 69826438291535) (lf 69826438291535)) (lf 3506553)) (node (node (lf 10625756967207516225552) (lf 8486511174787770613804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 51132995625029) (lf 1035953267077333092) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 8191327221019652587528) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119852807700491)) (node (node (lf 1564849) (lf 126452293746740) (lf 1564849) (lf 1564849)) (node (lf 104576584825608357357961290) (lf 1130507970007253012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 7969849211738563002400) (lf 3277079) (lf 3277079)) (lf 105558888153112))) (node (node (node (lf 9740205138888510980100) (lf 16643981370) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106115691323553) (lf 125352782102586) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 1130514568553513002) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 1044939574134571070) (lf 3359063) (lf 3359063))) (node (node (lf 48929945346069) (lf 7084369473998944649260) (lf 48929945346069) (lf 48929945346069)) (node (lf 99135754527523827993837576) (lf 1117002667207360584) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1007715) (lf 666607517010395144) (lf 1007715) (lf 1007715)) (lf 3506559)) (node (node (lf 55528894275619) (lf 100064014286900) (lf 55528894275619) (lf 55528894275619)) (node (lf 1098997070630109332) (lf 1130491476527284232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007725) (lf 7969687075554907602964) (lf 1007725) (lf 1007725)) (lf 126452293746699)) (node (node (lf 12953460909) (lf 8486367065097252634678) (lf 12953460909) (lf 12953460909)) (node (lf 53332690034775) (lf 138001058545686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 972867685371658276) (lf 3227943) (lf 3227943)) (lf 1026937269984591896))) (node (node (node (lf 1417357) (lf 125357748158536) (lf 1417357) (lf 1417357)) (node (lf 14161633475) (lf 8412670166292385923136) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 134702926594110) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 999917870841004112) (lf 3490145) (lf 3490145))) (node (node (lf 14631002258) (lf 94566456180780) (lf 14631002258) (lf 14631002258)) (node (lf 13624713357) (lf 1026937271729553492) (lf 13624713357) (lf 13624713357)) (node (lf 2056419) (lf 6125057697579801018376) (lf 2056419) (lf 2056419)) (lf 704523)) (node (node (lf 12282290339) (lf 1026926274868150324) (lf 12282290339) (lf 12282290339)) (node (lf 66526963769431) (lf 1130514566271811592) (lf 66526963769431) (lf 66526963769431)) (node (lf 3219847) (lf 972858889278717972) (lf 3219847) (lf 3219847)) (lf 15704342552)) (node (node (lf 34638307581975) (lf 1053942375477067830) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797)) (lf 1035953265466703896)))) (node (node (node (node (lf 106663500726404) (lf 14227767348) (lf 106663500726404) (lf 106663500726404)) (node (lf 136352328261814) (lf 1008916274136809530) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 104465953243198) (lf 3408193) (lf 3408193))) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (node (lf 15369543813) (lf 1026926276613275712) (lf 15369543813) (lf 15369543813)) (node (lf 131407411765419) (lf 1130534361105285182) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 1513262256791027728) (lf 1026940570264436826) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523800679) (lf 7969876220142187741192) (lf 8523800679) (lf 8523800679)) (lf 109955995041803)) (node (node (lf 11068532859376786292772) (lf 8456421428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1117015867454554312) (lf 1130514566540247052) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 972878684917268506) (lf 3244301) (lf 3244301)) (lf 954863182198259736))) (node (node (node (lf 11074117765) (lf 128655075131446) (lf 11074117765) (lf 11074117765)) (node (lf 69823216705591) (lf 1008926169741606970) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678058756990325784612) (lf 1130507971215212582) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244363) (lf 118759604551760) (lf 3244363) (lf 3244363))) (node (node (lf 30238247673875) (lf 15436071014) (lf 30238247673875) (lf 30238247673875)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 1130534361910591562) (lf 1958123) (lf 1958123)) (lf 3375485)) (node (node (lf 2885984291) (lf 8634112148975479734316) (lf 2885984291) (lf 2885984291)) (node (lf 48933972254741) (lf 137999716098084) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 828753600296828940) (lf 136904835801273) (lf 136904835801273)) (lf 8456192011)) (node (node (lf 1958059) (lf 864791188308705334) (lf 1958059) (lf 1958059)) (node (lf 104576584825607806998102042) (lf 1130525562193559572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 1044923081460154400) (lf 3195163) (lf 3195163)) (lf 105561572507672))) (node (node (node (lf 13422895236) (lf 12885606464) (lf 13422895236) (lf 13422895236)) (node (lf 869299194305118384) (lf 1117021358502264890) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214755541699262988326) (lf 1130534359763107882) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277145) (lf 1044942872669372484) (lf 3277145) (lf 3277145))) (node (node (lf 18143619751945) (lf 8264961094718503436332) (lf 18143619751945) (lf 18143619751945)) (node (lf 128107668906121) (lf 1053958868151484500) (lf 128107668906121) (lf 128107668906121)) (node (lf 811059) (lf 675614715594063880) (lf 811059) (lf 811059)) (lf 94560952975371)) (node (node (lf 10773348927598900822020) (lf 5771837492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 52232775720983) (lf 1103475376321282056) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711434936395595868) (lf 828752501322055700) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 11543085080)) (node (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701855) (lf 1130514567211335702) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 8560262117887677497380) (lf 3244331) (lf 3244331)) (lf 119852807929880))) (node (node (node (lf 1140957193) (lf 13422805064) (lf 1140957193) (lf 1140957193)) (node (lf 55531042054213) (lf 954868682575216704) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915977) (lf 16443179088) (lf 136904835915977) (lf 136904835915977)) (lf 3391845)) (node (node (lf 10403094669) (lf 8043645201829859950636) (lf 10403094669) (lf 10403094669)) (node (lf 13557596300) (lf 1008926169741606998) (lf 13557596300) (lf 13557596300)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763)) (lf 15435874315)) (node (node (lf 58827831877675) (lf 105561572507700) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882073) (lf 1130522262853320712) (lf 66526426882073) (lf 66526426882073)) (node (lf 3285391) (lf 8560009908611962896406) (lf 3285391) (lf 3285391)) (lf 900814488306286616)) (node (node (lf 11437512780695877238806) (lf 8486484158687564480566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12986944728738600517712) (lf 137999044624410) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 855785095679164458) (lf 3522869) (lf 3522869)) (lf 11543199788))))))
set_option maxRecDepth 524288 in
private def p23342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3427a4c5cb0b271aac2c94f37809a3cda7a3c1f3048e09240e74f45809601f478f80c89e8715541b283ef188d3d06048807c9e7f07ac76c82269e7b1b3c3044f3b84e20c0279cc08d01122d5a2f5c5dd0bd6073202ec03700b93cde01180529953310c22c8ca89e6b1af42ce4ccf999e0732799cbf308b22ffa74ac4e30abe3a54350458d8b1a15b20c0c43b09c6060433e4eb582720992648cc4316ee3ca40448eb48c7701f403985a30d76166a31cc561006a00dc08945d3861e0c4c65445858c7601f42c285ac8b07174c2ed85730b06163c31c8c909e63169c03e4f2f80fa168c2d385730af6163c31a8c919922015a796c6ab0c693cae026804f1881306660c8f1119113ca60a081729e4f15541f74c0d81f63032792c053000203122f5c6bd0bd53c8e01b805a9e3b3c7403e4f218d5616d278fc5b50d56169a78ec5a91e333ac406245f18b0617c277ec11f02462fa2648c00505592d1e2498bde8dd701a40358bf48b8702440448b7a8aef012c2bb457f80fa2d1c2c742e98d32170a101c2530406091a09bc137036e31d209bc2e9026e15840e381bd0355112622485d285d30ba40f98f19026e069c63a8f1d17120224024857f183a069462f81c1020a312c5e28f0f0046174c2b9858f00a6324406a820517d90ba62bf8c1d05d2091a2bfc57f1e3a2e222bfcf19026e070462581a718ea1bac12382490afd1bae78c8137034e31d40d28c5f028207cc3758efc9e3b3c6401f805a9e371aec2e94f19826e06dc7844f0b8d7a16fa784c561186b06f40d646318d7618c2374c305009e048c03e85a30b4e15cc2bd86430c6a0c5c1eb82aa8b8f1af42d24137826e32422bbc09b00fa168c2d285a70ae615dc2bd85c70b7e16d409a80ef07ae031a09bc137037a317c0db8c750322064c61a8ba5007e1ba4123824904aa3074785857f8afe037c06c8bc517da17be05080ca8aff023478481330b9a15fc2f781ce8dd306f462f8137036e31d40c88c3503262e940e08c4b028207cc10286e917d91bae02681710ba615cc2c780891e121bac06c800100a51ba601f816500323c04603811f01361ba40828c1d0dd63c2e02d8b888dd7013406c80c502e216dc34c85d88dd3301c04d811f009a2f1402d8b8901aa008c04485b3818a014c2d984498d76163a174c2551921060636786a0826f154c40887ff037a317c0c08449101a12a420a86e90dd6155440488151e1608cc09b824703e607040db8c4b18ea05c42eb857b0b4e0ba403e808301122e945c48f17806a016a174c549090a0ba42b784971e2b1b44349c6c30d2504de64882490dd21bac785825504a6307409b8c749e2708140654eff8bb601f42c185aa82db155477f416782ce00540b64f11840a09541234f098aaa045c08c8f089e1f05040b84f0b8aaa3c2c1f78cd09dfb3bf45f64f0b8aaa049c0918f0997da301c77fc0a901ed072e0e58ccf80fa17a45a3c6bb0b4504de2aa808d039617a42f785730afe168c2e6807d090a33441f583f1026d12161888cb8889311245a38549046606dc40988151d1a11ac26344498892091c77f84851e162e24648853f04aa333c60e80e50ebd121677f84850892091c648853f04aa333c60e875f00c203945c44eff8892091c27784e70a86094c263444989ee139c77f8f0917123c2c03082df05b61122784cf091dfe13dc27784e71e1e112c2248543008e08145f6816500321d7c06a8bc506a602ea787cf091dfe14fc6484f09898a3c244094f0d87aa1032785c4f709ce00e401d844c9e1308cc2a48eff06d611ac40a8f078a2e15ac782ce8b0a653c0e28f856b0b1b1b342c686bf8d7e157a77fcefd1dfd3c062aa80f69dff333c5f6880706c232e2746c5171d193bf61028c908c0f144c14883548b17162c3034ed99db2182277dc3450ca614dc2c4c5890d6d3be61178ef78a26159277ac51908e214ca779c5171db93b3e76786089de31abc2fbc6c30bed161e35885870c420932777c5730c860c6276fc52505520d9a201c55f08063b7c3604eed8a5a143c10a85449dd719dc2c48623049d3b362878ecc9dd3163430e4ee78a4615b2772c131049d180636786009dc7121c2624ee187fe193476fc6c30ce53b762a5856c8bf317e412785870c413b6e3668ed98d9e17d276bc1ed1d5b157c75685f89dab141c29b4ed38a1e1592768c0c303f91a9635284e28c9f1acc32746618c961b3c3304ecf8d9e1ab2766c47b0a813b2e28784870a813b2609c840e8c0b161c30281fc9d8f0d9c762c64b0caf1b3c32b4ec38d6617e2215c019003610aa760c52906f2030c1b44ebf89ee13a474b4ebd85e60be275dc6b10d6619d275cc511089107ee291823b03f53ade285836f06460d0a75ac1cd1d67174c35d85e89d631a642db4eaf8abe1a04756c6b30d8905360a5814d0a053aae2a982f49d5313140dc84cc9d4f029c1994ea585b601722a3c39d0a8d3a8e28785469d430b7402f4e9f96ee0ecc5c14e9d8abe093436086c30c3d3a6e11885649d3313e42758e97845e159274ac6cf0d7d3a4e283853508763a46357867f8d8619fa747c3cf07713a3629a856b1d171ab4744c6cf0d993a1e283851b06fe14da742c5070a3a14da741c32b065a007a740c55103c208d41124e7f879e153c1eb8327076d39f673e89dd071a27d273ec37706f62782299c5070a65) (q (ReplayFast.packedGroup 6 0x125624a85a70d5618d424280491972329c42c82b907c20aaa25dc089011632640db8c6c892b159c42c43b5826e327a1d7c3af0366061c26443af83ea15542a982f504ce31543748c5a83f301f42d5866f0d3612ea0fac187076612140918069009232ec045807d0b521a6430b81f918ae07d464b81c1036e310c2b98c6883eb07d41d6c1b5099107d61d981f5197d07e60d984c883eb048c0fc41878aaa154c1d6818705ea32d41388ca5004e0ae466280690092022c18281c5193a04847cc4187875a32f41d783b5168a3e7c03480490a92331404583030372070c0e281bf18e6311c64e8c5d0282048403e85a50b4e1af435585dd0bae333c0c38f0f032a12540fa4ca18606012413782bf05592e5e7598f0e968701f477785a28763022403f8b96875b07141d985550aa60eb464a8c9719320bd413386e8875b070c0dc83ad07620ecc0918f9f00d201242aa85531f362d0c17a826704e232846368cad19460224188802705723e667cc807c9943048c034804901160c1c374807d1942168c1658eee968701242a48b43197631a4621808b060e050403e8eff0b4616942d386bb0d7a1aac2f485dd0bae07340c381710956105c0fa4f9b837e3e6c62a4f9f9f3e3e940e28c9c9f4b088c0df8c5c9f3f3e7c7d281c519293e961d98f9f0aaa154c7d282f504ce07143748c989f4b071464b4f9f84463e7c7d1c1bf18a93e862288efe9f3f088c7cdc3b30aaa154c7cd82f504ce1ba47cec1bf18b51ba6034808b057e1ba27cdc1bf18ad3e662d3859300ad3e5e668836517d916b62d6807c9f2b0d4c1d04f9381aa031a7c8c04901b2031a7a9c20d1ea6301a101c20319113e3e2c986469e5f012479745d38ba632e41858cbe9f1b168c03e45b98dd62fd40a08efe89230c445ff448f88b216e2121c459188907e62aa85490aa6159c1118a49048629841d983b1075a12442478c43168607d60fc81f51d293bfe77f81729d673acc0e74f8b8d861a8c2714f89847220c2500c555140208d411d8a489f0f15544e98a8f047e28427c2c049004a014a7c1c1d704c53e0611182408bdb164c2f64f2580920162790c02100e116e615c82ac8b6701242dc866f0bb605c400580030b6516e602485970b723c92242c315090928062aa8a01047227122e0cf210b81171e008807d0b8e15d27bcc12100d23de27bfc0a1019918b6355862c9efb059c0b58f7b829206b2789c0a11e253de612080ed0c3219bc2e241a5807e06947bbc14902c93dce2d2807c9edf09741104f6d837213127a4c1c3098d2f4e7a4813297932f245e943b9879e0c9c1eb83b89ebf0f5c59741af80ee06ba7acc06b0305198e28386629e23155400980f69df708e41264ebb8ac23a3e0d881b3035d305e368860b8d86182a2e5cf210b951686324861b0b412fe60db8bf697df1ac431045818cde16025f2c53517af157c35786c30d812f265eb8bc901ca2d3a5ebc0dd01b62d5a5e9cbe5182e03645bf4bc78a0e0c941c583d11df516262c4865297573aec2004b8b84a6091a331c5170a6915b636186628a6f071c23584e7895e131a106c553175621541068869118608e4095824f1eda187a106cbab041a139c5fd825517f1139e10684e7175604ac2aa8553114a230c2a480f70026028c09c8777115e016c1ec83cf0a6e100406e80d7169514de1ec86730cee1b0c33c86630dae3a3c269856c841b139c05e8bab0256154c42a8555114a230c27d84ef046608fc41f820d042a1ddc46085070a2e04e445783d9079e0e442008ebb0a6d1ac635986b0913316ac03e44e78aa6139c415460997f605b45ed44e79756154c42a8555114a230c5eb84e702da3c445fd823910d204e45f788ae89cf154c42a81dd0a1a18245eb81ed015e07ac0aa8bab0ac2139c27c8bc701f62e2c3bb80b311160d5c44c825d17a606c40cd881091330dac2a988550aaa2294461854910d208e47bb88988c1318245eb4bef87d23d7a304c553118621540ee85490bea1b3c3048227047221a47ad883f0bfe189c35c850d1756085446087770a2e14dc1c88139115d2eae2a98855118615847ac8233047208fc434883f04c20854460882b0eee141c28b81dd17562fbc7b781ed0bfe189c35c853706d60e4420788ae9edf154c3bb856109ce13e405780b301be222c1ac810f022a01040b6805b169d2fbe10a88c10a0e1ddc4158f6f1de23dca5d5c55310562fbc0b68bc91ef23d1c5d54f798aa61ddc27384f9015e02cc06a888b16ae0d6401d85530eee016c06a8b5697af2f5c0b68bf89eef148419383e106d215b47bac65d0cf21b5a7acc55310aa155445288c30a92226429083e10ada1b44361860b1eb11936361864c9edb1b0c3058f6c9ee7143406981ec9ee314340ee81ec9edf085446087770a2e036c29b4f6d8aa621542a48f589ed70934774cee90c113da629083db0ad93d9e0ee81ea9ecb154c0c68f6380323c027b0c46d1d253d7e1ec8c049ebb00840118b9b01fe2eda7adc1e1047e089a7acc22703ba20aa366c6cf0d9a3bca7abc1c71eab07142644f5397ea124c6004e9f9d3e2d4a7a3c0a31e013cfe28681dd1e7d3c660e384c88bb33c640bac04d0b52176403e84b702e915ee0c2807d0b8e17722b9c04d00fa169c2bd85d70b4615cc2f48f471e1d3d4635585d69e9f03540624f4d8112020c5a44f4b840a) (ReplayFast.packedGroup 6 0x164435e859d01e6046460880fb00e62e6a079c0c5001201643048bfb0aaa03dc0518bb701aa0ec479b858f0d76168c036804900fa0c340794009818a00240fbc1c3099100262aa8059090a03142aa80590012319c5ff8c41011205b407b80a303ed002606282430aa61554004857581ee152600d82f4801313ec02c8049180e2fdc5f98f33062602242d5827117fa0ae43748583001205ca27dc059009206fc2d5801b04e23c045fe8bf717fe1bac01382b90112015c2c786bb0b4601f41828c02897731a4627849318e9090e12180c50991090e0e18242887b20043ff82391029090e06282430bb205b41d8855501ee028c62084bb03ef2f740fb8bba8487070c121816d097603141d8855501ee028c0df843d18862f7c5de81f783ee03542d944bb80b21554242c3ef03290ec60438089181a0ec221ec26f061601b42aa80f70146024c0b6804900fa168c2d285a70d761af4355858f0aea16d42eb82af087a2f345d78f431f2510f62aa80f70146024c0b68049028200440118ba903ee3c3a157c55501ee028c0b68bb1179e0abc61c424380b23004062805917ee15541f78059061601b40448049032a01f42d186bb0c86090c60142af81aa3cda062c059041a15542a981b9018a2fec1da80f700360abc24983af85ea325a157c0c503663142062c1b500b215542a982af018a0bd45ff801b01ed031615781b90aaa13ec27785d902da084c1f781b302da01641068195075e031462a8cb518862f7c2b381f7139e05fc0e988e2818b155407b80a3012605b402c820d009201b4187849318722ec45e780d503ee03142db86990b5201f4043807f181603ec5c943af80b206542aa80f70146024c0b6804918be33442c2806b090a16dc34c85a9097601f2157c55507de13bc0dc84f708d2016402485550aa6065415782f50036099c1388f0117fa301c6028f3305720c4c2b382ad0eae18d435585a7040601f2157c4ef037213dc2348059041a13ec2e982af0bd205b410981b3075e01ac2a48493195232f45ef8567087915262aa80f7012605b402c819517da3e5c62581f71e8a12ee043807f0a910abe0dc85d300b2065410680490aaa13ec277808b140205b407b82130126028c0d983af097601ac03e85a70d5618d42da82af0b0a0d945a34a018116174c02c8c0717e6300422c81868d4701647a945e980b2300a21ec36516290ebe27784f708d2317421e83ae8b0b01245f68bc50b0a312a2ecc05917fd16160fb8f4e8a93307407d8ba4897701640ca84ef09ee11a40248cd118ba311c5f48bbf00d611640a081f701aa1764505443d98be116461c43af98be30e45e7856703ee282a101c059010e01fc0458c13174203ec60141f58c62163a0cac12502522fa40b68c04830f012403685851941016602c8089011631b40db8059011602240c3855518da326459184ba81e70fbc64e40f194023e1a02cc0f10992071402c409f80922e5a02cc0f10992027c02c81870aaa2c8c64c409f9f3a01660fa80f1099207140e18555075e016464a80590bd212bc078818700d201242aa85490aa601f42d185a50d761af42c785bf0bba13342358bdb044629145248b4501e60b2c005809f013a060c0ca81910406290c20b851f08b61a2434586cf0d8619f4351843d09c6290459f84471681080e1018c4097b701647d145e981e2319a02cc0f1099207140e18555075e0afc03480490bd201f42d185a50b4e1aec35e86ab0b1e16fc31a85d7168a088c61f8f0f00ae01640f980050556030c0688bda968b061c034804901e6000402b45e9968a0afc0df8069009201f42d386ab0bae169435e85bf0b461aec2f4858f030e30e462880570002000c0798171046a073a5a2c0f1037e313a591c223109903c60da80f0875f0fbc0908123193907d61828f2718b503c60db83af1932061c2aa80f107de06e42428cd106262d12078cf27075e31140908069009206e403e81870aaa13dc2778469168a03c422c8a431646088c2b381b318b903c62d286bd0b7e04840c3806901e207d21d7cf27075d0abe02482bf055d0ebe1d78c191929316e1838cb498330ebc0c381b9168903c611180f0968b155465a8cb90ace292411181b318a91ba6024807d0b461aec2c7805700063bfa1d7c18700d201242aa84f709de0c1415f81b908d20ebc64e8c3f076a048c22c807d1646168c2d386bb0d56190c31a831d07b60aba1d7c30500d2012409083ae855f0aac157826704de16ac6548cbe8c2f01f478f80c68b57155475544bb8366316a101c0491f41061e793818683eb06cc62f4187830e07d465a8617097616ac64e82031dfa045c60c420399a2080c18980690092050422c8efe8b5712ec03481210b56334465a8313009201f42d186bb0c860c646624617830e07d46688cb5062601a462e81bb188e116437481bd193a048430b46e983ea317404481b318e5185e2d58f2f196916ae65a82bf198912ee0458cc4891f116452c4203988e080c26441f5830e13240da81f4875f01f42d186bb0c86090e15f831883eb0ebc0fa8187048612ec0c381f5075e090c2aa855305ea09c41338485024601a4024807d0b4e1aac31a848f092b06dc264448f830e0ed40248c95187e123c64942438aaa154c17a827104ce13bc27b8469090a048c03480490446125403e808b195a33242b3824314b9))) (q (ReplayFast.packedGroup 6 0x432354c1eb0bee187c12641a983521592353c1f304310c7e7c7831e8b970fdc1af81350b96031a352c33f0169004610180108d4715f42fa46a184d20ab234fc2931d7e3ae234ec63909c51a6e2af8625049d1a6613a82730a051a5e30085f48bd7064409f85eb03091a462e9864907fd1a3e2c88f3500e513d60858564842304242b24209841213d410841c1812207022bbc1230aed1a360268efe8b1b152c2c641878616061a2c1c04f0b051a262a58e8c8d0704647c8468180ce3c8233cc5511e7d19de2a88f5a8013002474f466f8a963c1a334c54b1dcd151e287854680af012402b40558092015224ec54d0939126e2a6849a8933153424c44978a9a125a1dfc54f077d0eee2a783ba876f153c1db443f8a1210fa220c509088103b603480ec82e301340b8418580d60612077c06901dd0ab602782ac85db01b417642ab809e0aaa0b9c04d02e5032602580c8818f012c06342eb80da0baa039c06700e507be28681ee83db14340f641f18a1a07c21a3c50b068d0d2e285834a8693142c1a443458a160d120f5c50d03d514d628385348ad3152c2b442258aa208921dec54f077908ae2a8822a8453154411442278aa2089a29cc5070a710d0e28583428ad7152c2b5456f8a9615ba221c509088510e628484388877142421d465f8d661a9232ec6b30d19196e359865a8b7b1acc2de46538d661a022e6c6c30b99178e36185e28af31aac2bc45d18d5617422d7c6ab0b5d189e35d8f8c8ae31aec2b846258c4e1892309c6270c2517fe31385fe8c9319e433b463d8cf219a231cc6790cb918d633c86528c571a7c34b461b8d3e1a3a30cc69f0c79185634f86828afb1b3c2be46098d9e1a422f4c6cf0d11179e30d869c8bbb186c32445db8cde1a6a2ecc6990cbd175e35e862a8b9f1af42e7455f8d96157a2e9c6c90abd1736360855e8b7f1b1c2af45b98d8a157a271c6a909c516de35384e28afb1a8427140118afa00422bcc579002115c62b8801080a7012408b808901be008c02945b58a1a3d9a1dcc54f077116ce2a58f688897144422544a38aa6128a2a0c50f0a810d5e2898356879315541e444a78aa6129a1e5c55507950f362aa83cc878f15541e3444f8a22113a226c51108990d6e289835a86ab144c1aa43598a260d62252c553094912862a984a08a87143c2a145458a1e151203cc2e700f1065609081948b6314ac76645a98072017a2d3c03b1d4916960048b888b4700245c1459d80122dfa2c2c00916f516060048b768aeb00245b9457380122dba27dc00916c912ee0048b60896b00245ae44b380122d6a249c00916ad12460048b4e891f00245a5448580122d4a21ec00916d90ec60048b8680a72f4c02943af884e007a18dc1a10bf60c3634f85e6855f08b40d541c183820c1c1fc85a30d7605b6321831a8283101c1f641338cde1862079c04d02423e0478785d70d56185203ec3db124501e60db801480e3019c041819b005601c2032c0110b02176a00ac065002a00242aa807901ee004c02d8b7716da01b407c80fb02da00245b28b4f1e9a2d245a5804b024a00a403e80710b3a1af42d2814116f501f6004818f03263d945b04079801203cc00482af00ca005403c816d00122d9479c8b4f16ae04941258f471696034c004816d169e012c03685550266173434c85a900fa0c341f78b82855f01e45bb4065802a019407d82fc848700245b440f380f22db2065c3fd062d019600a806500f3158402d8f17006e0452032c0eb041a00245bb81b91712124c079401580ca13240e1801480cb06d400acf2700f23004036806517f62fcc0658bf700122d4c2b08137002a2fc45fa81ab032210f2065cbfb032a2fdc0268c05092200245a98249026e2fc40658f17171901e60328079192e3c9c64e83b300122db409b801518c6309c2b0855518a206ac0c88808802b154c09b801500b5032e0cd80830395005600a80351d76063203cc065099206fc00480cb00f22dda0e0c091060e01f20c1c5a900f9032e0328079019505061818f4081970484034800916ba2dec5b08b65009a02441818223028201f42d286bd0b7e17740c181931692032c0828b4b012e03b2065c2230aaa0fbc06541378072016a079c1b316c1032e20680090aaa3a7c5c18b7b16ae0fe451f40799e2e0bf2032c1b300f206e47a98065001213dc277855316ba2db45bb8b890446124c234848f16e50316065807b8026016a03cc00916c2019631c805a80b300ec0324009801207042aa8553018a15d4004805900f206f45fa407980b22fcc5ff80f300f601e40048049048604dc7998f290b060afc60140c5801206f4062800900b208341218f570975080e34c85b081e7002410181c101e615542a9857501e60314004805900922fcc5ff84fb026e0c4c22c81bd0b7103ce00481c1001203cc15781b707610abe044800900b22fe2079c009037a03cc062800900b208340248051048604dc25d8313061e12cc25a8c5510b205fc6484243838a0022079c009037a03cc035806d18ad03ce02c820d018a002407981bd038a12ec09b804900fa168c35d858f055e124c2b98c4281e700240de81c50d4503160db800980b215542a9800917f603dc00d83af00b2002410680c5187e06ec628849303860ed2062c06d00b200243048bfb0aaa03dc0518bb701aa03141d88f5d1e6e) (q (ReplayFast.packedGroup 6 0x14d27eac13908193f4e0598c6c9fa30e642a24fcf8032004c0b5417383860eb2001c00302e53f36292851b0a422cea7e5c2bf1f713c1609e81709b2b01340278d948d330ca41e446458a061a642eac425003d173e28b8f050ad1128621382f10941057e09e817102be173c2ea463f858e00b4042830504d2191431f86331e5a175c3238283070a0c5a322c2c7005a02141b983790506191418b4fc986e60de41bf8aee9d5714642098eab0a6917460ed8e9482bb167c2e8815c9f8f0f4419283429f8b0f2417a4fbf8d5e0f441928fbe9f8715a47458ed48d1b04f434646178232023430b4fc182ca11327dfc64d0685188e32486229f7b090c2b24fbb84220c027dccfb905960b3c7374fb99cb60b4c72f4fb784723e6a34ec3230d393ed6014808100e516be01480810b5d3ece27e83589f2f0af47cb4e999d320d625aec3d516b93ec620c8eb89f5f1ad429c4fad8c4a09327d5c17f1d0116262c485389f5317fc0f84fa78a363b527d2c5351de207b27d1c2bf1c7d3e861688e309f3f12b40ac81f11f3b32842214f9b8d9a198a0b6c62702d901e603c858098e70f446394ca7994e3dc27ccc4d503d93e5e15b8d1c9f271054254843a84b3159412c82209f23104c21c4f8f9cde0ae473144678bee07c2231c46709e2118a7c6c2b91c553e1e17b810c9f0b3aac29c4f818a2e15a27b4c2f309413d9e03b83009ebb08e47794f5b8d5e3d4e2fb81ea995b32b429c4f4f82b212b422145af80e616bc05a4f459e6634227a1c64d0ce607d61e984008007003c00181f49e830c8c76f4f3f845a075c1324f3b879e163279bc50f1d2d3cce15f82cb1c513cbe2c7863105553ca629682150a853c9e059834a9e430c8c1a14f1f87a60d0a354c1db0d511a8e35181ea9e1f32840f545ed8bda0732783c22f17b535ee0698cdc9ab3356406c80df1aa135666ac80d51af5338667080d319ad3b161e98ec4980330043384f038a5a150a77fc23b0cd2093477ec6250db13bbe11880770361300e1188c029dcf17dc0f64d5381b2037c6a94ed198c63dc234ec5250d3a3b7a762c3231d9a3b147604ecd81662fea2c1c2df00c500162ca8637057e0aac002805482e7160c0b9464189fa14040a9463f84d20ad415545e7806a017a175c2eb050618b431f42ed85da12e42ed86408193047c04d80c88bc309e42814185830a17842f384b89d7718242fa4eb3819a084a755c6af0cfe10e2752c39b0c0d2f3e13f8bcf068e13742708441194207b25e7c6510caa18542ff8bce9d4309fc74fc4150871134e26984d518d13a3628b853297ef0f4c5fb4e2d85e60bfa23cc41908f133461e783d9076d0a66118807703590a261448299003d332611d824e992f143464b4cc59a0237a415c8dea997f16e476181ea997b192c32b836888f311e475c4cbb890e150a609cc130801138e2718cb98c6a0d0a65ac4af0ad532b635785f71ee132a60f68ca78bfe1ae476a4ca5872e0d52651c43b194318542fd4c9f83b607b20fcc30f03f1327676185b49933141c11f8688992f3ab42da4c958d5e17dc2da4c93882a10ea648c17f093131d61c28c73864a0d12294c5291da131b61918373068931a61a28c6783da318e2ff865498bf18ac3074c5d8b7e185421c4c5b8aa217320a8c55102a1315628e8c548c0b18143694c5198a207f2622c5ff188931560fe8ed518a3162c35c4c4f83ba3b5a5bdcb7b0b71312e5e28342988f19fc2e684d70875311635c85349887152c25584b11e050546255817f0d7e3cf4112414f829e05442814571809a04f42b84c418a3e15aa61fce2d059638fa366c6cd0d5930e67488534984f105422047578eae0aaa60ec2170a89306602180ba81db047c04d80ec982719242e946a580621a9230bc04b0c2d30462978502981b0c4c22982ac98173b0c3104c05847e3a147458edc980701dc08a4c019d1215a25fec41308752fee191836d068917a62f4867c97ef0c8c5fb4181882606025fcc6490dad2fde1b685b3068a193c3694bf185220d6a5f6c3290c0d2fa6194835497bf0e645df4bdd86aa13e42b24bdb8aaa15925e9c6530d292f3e0f784df08812f362878e9a978b18d42e9440b8256102a5dfc32906ad2d262548b48977b0ca41ac4bbb847208a25dbc5530ac92ec62418eb8975f0a6c1ac4ba9852e0d6a5d2c1db047607f25d0c2f307992e6e14d844c972f18347618f709727106c2504261827209825c6c2f3078d2e2613d8354970f107c00f4b838ad22dfe25784c487770f641dd4b7b8c9e0d125bbc4ab09352dce28b8ed48c8b175c3224b6f8d5e3b525b6c13108092da605c835896cb107c20e801e877b0f441de4b6197de093a5aec12b08190efe19383be96b7157c2678ed496af2f5c2994b5383ae13225a7c1dd04552d2e1cd8eca969301b40358b40968f2f5c76a4b458d623b525a0c41509350ef619283bc967f004c0b245b78c3616da591cf3b05e9290e021816a83eb0ab40fa805694031084250475783ea0152375c03b1d411ba62c78056875f10a41d7459b8042166a12dc25b0ac9112609e8f85089205c2367c02105961b1a365c2d100aa16642ee831c8d930f3c2dc46c78d1e0152362c4130881166e2cd80728d8709a415545c980e63cd42e446c18d320a8235ec41b094d16be2d7859e8d77077411246b38b6a3b6411246ab8256) (ReplayFast.packedGroup 6 0x1b445c150fb85ce09ec17c4af988ea2be2609c131182543e61b783890fc143de1ba838f0fa143d6332864f1f8d2e0e29083db17053b0619383d71d8141d60599074a1e707240c150f18b9a1b442b44f598a96153459e45df815e043a2bcc0b318e904fe09f85790bbe3d62877c13104a143b648b847112853046288841918212d6e5ad85ff03d6136c26a8b46a1d72224238886ea1d343a483d431b863607aa874c38507122b1a873caf1071a2ac2872caf107221f722c4c589068d438e1e983d11631437e58c832515dd43761e983d1151141ee3f987cd07021f6a739cac7166a2ccc5858b31055212c4739466187a219827f6d07b1fda43443ed8fc915c141ee86f907b21b92ba61e78ae8a1c30f6c76250df95b62bbc1bd8aaaa1bb2b1c1b78b0aa1b7145c28e85191415436606682089f83007400b841d1f81435e1bb8980a1ab43544d483d7133d43561ed83d9132d434e869879306fe2662869c39106ee1e425ebc50717ad1fbe3f78379160543461c88377071a1f0a867d0cf06fe0e4c55a50cf8f8e0dec3f04db79b6e39541fc8e589daf143476b4b5b8d722d6a81bc32109c240da866c3db1501432e28d837b1e853fd60578ff4a1930f6c1bb85cea06f40dc1ac5019a0321792863c51d1e85423e2a7908ea18b0f6c1ff4bf586da2fd2861ceab127d19662fb8658a183196c33250bf8cc63d4e74986af09be3d4a85ec4d51e1d2c26584837f0fe142ee1bb838d157142e62568eaaa0870f6482150b7847616ca85ac159101542ce29784250a0542c60ac8812a15f0f841ec8b0a935b26b41e789a4a15b01d414e8300a157056440450a98a32146c58a4b578a0e2d5a5d5cbab1da9429e32e845aa14b3a442994fb188e23ec483250a3815e327a850c41908ea3ae284fd07f17fd240e25489029947328c0f846458a5e191284ec23b1d393c5625890651e2a310248dc91b079e247284dc159110d161e2c385349e3312bc78c4c39895230e474f505f838e417a84cd0651e2a424265cc4ad0b99309e13f8c2719721a12400c1591001412e82585329d5f3abc74f509781660d1284ac6d12121424e28c8f42a12312c428f8568a11f0c946254b6f83b63e2c5b7508d87a20f4c4d04b1b87a20f4c58d508b86e22c32844c4871d45240e25589028697319c1a5508787b615a2842c3a50811197e2a6850b092e1a543158ec30cbe16fc19c81eca10705647b0c4130a323d82293c1db0a4e15f2467c4a90956233a5c3c44f08960a7c5c35081895e132a83fcca103e141f61bb898aa027192431c86350a420c8c1ed9012a0f70dc41c38ab49897142c62550778a1641dc2e9507982b23d6e7ad8e84a0ef18d47e9507598ce3f4a82fc12b04a125fe82f897ea0e70e74765505b8a32416a838c4af0991132e0e384caa0df11f4262506d82b217860ed81ea84ef09dc2f04fa99f52157a835c47508c606d4265506982aa4172833c15903e109e600e801704f1419620b84b1092d418e0e384cca0c30c841a2427984f209c47e04fe38706134e2698fe2a0bf12c44bc505d883211d4225505b88da14d21a4c5fd0bfe18d42af84d90691118623d84609e8714345a34bf587b63d0c5fa505987b6304a82bc829105e20ac2588c40a0ab12a42e65053864a3f5a828c54d082a12a4827ceaf08753d6e0ed8f5aa09b0dec3e4504b8d5e15b473f504988e222d2823c0b7003d41167788538a0870f6c5804b69853a2da25a2c517168941061168ed297130dac5c449b38a0e14244d94ffb846a3fea81fc23b1ff53f6e28d8fda8c47188c128503d81d62d3a81dcc19207303dc0895037815e07b281ac2931ecd40ce05981eca06302cc5e34b4189522d02817c12b015e300a816c221184940ae291823b0ad540a600d80170175409e05780eb02253f5e2a684170a323e2c7eb50259db21aea627c5510a1a313a811c2390cc63b3c35d50219ee23bc43314ff99ff21b4a80fcedb0ad511e614984789fc73b5435785f70c9a3f8a80ecf5b0a713fce2a58ff29faf1abc29a4fb18a2e3f5c34a4f998b9a16e43578ec31f3214d223bc4771f612f165e28348a03714fc67644618a56118280ccec303e1405e1ec83db15b13fae1c28feaa02b0c94668501386860d9c15983fe8cc30c9433083bca0233a242d946618cc20d0a807c091168530fe61f8d0ea01b2d3c76c85b4a0171b3476a50098902112a24ec41709621272803c27f1d6d401624384cca0070a4c2265001808e0c027ffc29506013ff62ff81ec8dab18ac36a856a9ff72d847424ff98d62198a7fbc5070a16264a7fac15503e13fce2e686af0cc53fc611c86789fdf0d2c631cc6303e13fb61c0838306da2aea7f5c38106da1f0a7f4c3770fa13f9e52684b114a53f9660b856a9fc70d1427081ec9fc3152c28b8b4697af2f5c29c49578a2e14744ab4fdf8432320a7edc377168d3e5e1c183850f2d0bb618782ec980b148c60245cb823a172a755c46d1d5500160458004830f022c0c3409f8112027a766c3d31d993a861628f9698eb0f4463a4c2789523a82603c08500e50eee1e783ba8d9f021436746898a0e1a225ffc4a9184d02a605480cc97f708ec3344bf587a62fea340c07f0d012fce0348bff00d62fd40dd8bf3037e301c27b84ef1fb5000e22c80029fbb01a40358b4e9fb7116423486fe9fb305640d04fd78d62)))) (q (q (ReplayFast.packedGroup 6 0x3efe1078eb7815a140a0deceb70796111c1cf8fed037a3eb275bc3cb073e3fb42238b931d6e3eb611089429dff08e46214eb7831e063400c90d899330f4c75b419d84a2223c45988a9033a442a4a1ce131b9606447004641967a05fc53143cb879606e432084c4920b43b440946bd857a0b4c68446418bce01dc02083cb05ee06d403c81b30d7a06dc0dc828d0536071c13d851108d6111422385650206042464c840d081e270c1b583d51f7e007c32083cd128624144848eff11c1270e87f81531f7e007a482cfb70cc6270c35c89050ace3eb264ccfed073e24a41108c9887970f2c26650ed88e2203a829d0ed1291250e47b8949128e248449a894311c607842839052a2eb106c2538f7708950f2e17b83caa2db0f2408185649f6f3edc7e1515b8386054a87fc1e722e9433687f856487970f2c2644929924245e41918928993339247118905047232627dbc9051f6e326647884b111e524164828906879701dc8bd8447088a11ac0208511095e2e6c14683cb21fe15940818109081a070c7df801f02a6079c64c4fbfa2b60fba64cc7ff0ffa204c64c88148797071400a8565020604241f683cb1fda0e7c110916d0496433472249c393863efc47d517b837e13228bcc8f71292251c469894303ba141c7eb4b93897e2e4a8bbc9491242245c49489430a660c8c8918ede9c7b243471e493b927624d41eb8928a2eb07a400f5101847608fc42250ff838a0052874c517220141ee2b4856f0a3e296c11c8aa09f87145c7e150178aca08841214ae5a02e2b9271ed0e920f643fc57741879c7e38f46f88e231c66343c7248d9f08b204840c3517381ea0f328b8ca9509622a4a50bc2391dba305c11449d98b9e3e6c4ec823f12fd27664ec84b113ad25fe50b84b1142925ee4bf897aa2df198c7cd86ad047208ec74489cb212227227f3cfe7149d297e52f84b114b51ede1918afe8f6b1ed43db516d918a223c45f88a9105e1dec0598519178d45ae19383e11dbd4596741801f016e0d5a8aed15d10d9458e1c38383143d439e1ea8ff8966345948b190e6964315bc6208b2107b22cc28b4c1dd2039455e8ab8e22a2cf01dc17e4fe584723f94114516595ae2bf41c08b34a2c70e1c1c18ac893873a344e1866e9f7f3a34357864d1f8e274c64c8a10951f2a9c5518a6f14fe2a3c7df8ef48497388c709824b1b65458611c82248f6308d43d84ae595b60f845725117a22e1fac1f087e0a1f33fac87c515f87ae1fa28a6c3db07b22242866d0cd229945764218e8110b1456e19883cca2b3011405d5157847608e44e65143951a0f6454b49c3a2861abc11c864d13863f1c4e240a5814a029c2814bf581662fd2812c5b5047240924e7c5e1139d455664a8662a233446481551539db615a28a8c3ed0791453e11c8c40a29b29a45448a9315060f841548e34a2970cc41e451498472206286cc22121b142a629a86632151451e1188bb69ff33fe47c05143847619ba3dec7bd22860e241b787e88f7b2b8c3ee837d15611ede3de8a7c8f6b1ed41b887b507161eda8a1cabd06e61f3a651c5170a1230e419d8ff294e3056465147d98fb20dc41c587e48f6b29c41bf87b4a283450c8a0838906e62aea3deca8706e61ef23e8c38707261f42351c51d0d451e0e8a3837107161e0a8a3c91906fe1e023eccadf06fe1f62486c90d070e0dc4487490d92320dec486514594ca0dec53842fb97da0bea8a1cae10fb60df455751418f9a0dbc3f34f9d923e249c1b987888c0f3e740f542fb8522181c1ad832b081e041417a82faa17f056485f513782fa4502589cf2305c1255628f8b128f2f25f44ce89550f2e269c4de83e1064e44da8a0c2e70935436e20a84969c37436c2994de182b220126a7ce1b1a9e066c6f0513f8a5a41ca7bac5211eea15a2863cefd0ad514ae295839d08fe150285ec39d081d3f6e0ed90bd218d3de62838fda812f025c7bc50bd86d642f41ab4cbf8a1232fa85ec0af1dad175685e843a8847108c2ea513d85220be289dc37f0fe944e61458358a26f14840618bfb1eeb3dd41b44b5b8a122d6a805c517201544d67d7843a97130f4c4414b458b662d1436946a382b212b428486a30642056428e81db03d617ec2ff86150d7211045c48ed49e1f3c3c5ff511f8ca63b0c0f881eb015e137c88f8358a26709ec1ad51278952449a898c37707221f7a897c2e705f144b625684a9128944ae048831896b705645ad4faf8c2a3eba649cc930a7144a60488cce96df14745b745df81d6177a893c53319273a44649512587160dc43f051238cae1ab258dc52b08f6150a351c1db0d452bc658d8af0a067076c819512182b22052575c3d3079e2baa7d4c3d301663ea288fc27b088130066008400a23b0f4c48d407d87b201f288dcbfb22333b6c2f0511787b20f6c3ef50cd87b2433236ac6d5203124162588904a033105424c41a182b240640d0511589e63b2a757c54d1d5d26361e983cf1319444e0ac8f0f19253b967729111981607b213bc27705e932fe0ac8cbea21f11bc5fe510d99421102885c3cf211d442609b82e2a0a314248284c678166319a883c10f0222441601e80baa2073ae40238164997b0c8c65e50f9a1ee2aa41bc87c08f8f43e455a83730f8d440676a8e8b0ad543fe1c78aae8f0b04c43c250c1a18239fa87ec0d308013f862838fe09707) (q (ReplayFast.packedGroup 6 0x5204bc053045e179c288803f02be04e42b28243012e087460c801902ca075c122826282bf014c11785e70a2215941d48fed0b39025e0d2803f045e14442b282430976025c03b8164812f123c11782491ec6043c2428255043a10f40f9809681e716ac00a405380a6057c2f3851103520d6407984fd089906a6085901681e7069401f81550a22179c1e2824b00a6057c850835906b613cc27c84fd0a020ca4195832d06d606a475c822102ca11ac0a3840d07aa0334107916f094612bc079828d0bfe1ae485488c481e7173c079879722a607ac2da81db13990f16288815f00a60f141d38bdc878b014c0af810b074e0d6a1e0cb210da217dc2b6882d116216d46688a46866742bc58183db16310c6e4d38933148e4094592428d905e16d44e7409f8bf207aa029c0530a22027c1b585e7081e092e0849016813f014c0af8511013e113427b856502120a320e0c931096224ba04fc077007e059400e809e829b14347fb40f39f9a255204fc05300ee057c85085e70a2200fc0b2841f1d7211ac04f9017007e042420683d50ac2059400c81a502aa0ccc079814d0946145425781c1049614cc5938b3b137a2bf45318ad706362c5a0e0c5cf03810c6e19285b50cb23b7a079c03f02ca0554037856102120534206851507aa03ca04fc03f08d605940aa806f0aaa15940818109081a0f5404f84f30635027e2aa809f02990c6e1e6851505e603ca0e0c5690da207042fb8a350b6a264a079c0f322ee092c2998b3d137a298c32084ab03ba0c6a125c6af0d5a17dc32b823d0b6a267c4ca89b71e82262211eca5d146e289c7a08a3c81e7152c079897f14da25f45528a19154229f4543850d03ba105c34e40f381e643340e08a5f0ad1070636886d30bee196c0e085b51059070651d8a5b1e822892079c6631f6e3e6c7e186af0d5a08e425785e30cae13240e38a6b034612ac51c8a591e8228ca04fc3c105f1014e7f68b931662155403b815f214214447e08155007e05940d2841f1d7211ac17c8053038e130c2b281b7020604248a8806f06420f041cf809f22f2061c70286410a721abc2f181a3095626ec8b48a60813f0e7c0e080f31c16027c73b8e711cca25fc1598a6c813f0e7c2b3809f0446369a0e0c39f038239644ce824c83830e7c2f3823d0472382c035809f1cee39c469b8e651b82013c18282b3010e2d0a04fc39f0bce01bc2b388ef1cf234e473382cb0795014e235803f02ca051c0d281550aaa179c1f6916d06420f141cf8c3f049607040298233013e45c41ed897b150d027e337886a80a7179c0298e231c2a34647018df9043207cc04f40538bce07041088052838339143538dfa81e739546db8e531c9e0acc53440538bce15940858d9f043207cc0798dfd1a06365c6b480531b5903ce094806b01e6025c6ca8d991b4a07046c840978446025a079cd6701e6355a125c39f1eaa092a4cec61f0c4217dc3588b73138639cc2da83db1339092e108824a987f45e40c38221187d38167038e05056638228b6c55522d93f060af8b311f82113420f8075003e13f407a915097272cc41798b9291df23bc1ed88ea9c1f28542388a0e9c17383c2b38e0a920b241447c46418c822522598cb311f82057c8b7497b8cc625ec34450cda19a247a5d2c5231749092e110824aa2df0bd417c4a0d94c608d45064b3182be4284288841b089a3ae45c982e71661458e11c824e966311ac0aa85530bce069425184af09861594081810b0212458c1198b309db73b6c2da4b3196621a2459086d10bee15b441681eb0b6a13845238cd114a12cc6598916f0a7223128b7c6af0bee20bc2da8858a2c70e7c1108fed1b3d3f0603b815f1f81125e20b84ab092d457617782f89bf734dc7058e17013e37ea7d8c4ab1f61455e7118e499c8a159c72446978bc21a5c5d24db3848e08648ab4a5f9dba08e452f497f8a723f0c4bdc6af12f617dc2da897e9b3f35bc6cf8d0f1c2636cc1258052a203276c4f0838313c94346482880298a3145c6288b72a19b29f451a8afb132640960bf902482bf057c835c4c120d5424e27984649f1314bc87f85029bff26247ad89e695a326f47f78afc82bf057c75443cb830e29ac5b983ca94d71abc35c85e30c4a068c2558a6b1df6288a567c2391381270e52883db14750f2e5638ad3155e29b45678a2507a6142c77f418795622b545688ac913120f4c2a684ab21262b5a0afc5e70a22057c26182f7053606d40db80790aca040c0848187051b0e9420741878bce0e7c7f68221030d057e17b83cb02be13242578447088a11ac0208511219a040c084840d081e0f541b58f890b9e06fc0e181c5051a270c10c8dff219f44044204f898796057c26480410a224334084840d0206111c22281bf038a070c14689c3043237fc70dc84310b208d44364833932a3f1c4d4415f85ee0a6c0af41bda2023e24419415f837a0864123844708d60f2c2f3842d1fda0e7c4a18dcb1a1e388c0be81bb004a37c470d910102be20cc4189023108127668b789d89bff37fc6e481911c21386e598915d118a18343588e1a837b0a6c0de4fada1a2433a0dec3cb037a06ec223839f1fda3eb2885d163110a0e3450d50ed9896436625588c09e3f29f411c8a3495e314e4357864d0d123f0c57888851f8e2a2411c8a3e95e30f6478f8a2b047229ca575caeb15e1) (ReplayFast.packedGroup 6 0x52c0b290cd028e061c0cc831b0aaa424c859839f1b65061e47a89391212234411c81dd0cf20f4c7f78187013d05460ce801902923d640ca80531026054422782ff02aa0b9c0e041519eb2053413d88b110d622341e9815109c243b20cec053033a0c020e0c14d219a070412283d304f225a44da8eff137109e646084ab0d7e16e43048ec320ca16d452d419d88ea00640a48f59032a09ec0ce88b104f20d0e1e9888c86372a944be8a19152e12ac2da83d31d5909e6435814d02a213848768f1f15f6310c57c415190ae230411c8150848b29444d7902516650706552897d1542286425581dd0a3e105c258865e833b053447a891f127223444a0894507a6077428f841709c60c8c4934199a19a438c876832506362a320a4c019032a106c0a483cb08963ae417382f302aa09ec0238f77094612f40cc89bd15fa2bac56880b30ff106662578199033a08e442b419d8782121486f419992fa450c50c8edb20f5061e07580af0d55052602982fd0292111c18041498836113400c819509fe132424f8059075208844a18e331c7e343c15f8914803306540298199030e05240ce82fd20ba428414f8165028e052c00c8155083214441e28555212630442fc82191bfe0e7c71982bd1c7d06760a481870332172c02985cf038224a20a4c1870332172c0ca8053033a41740a482fd20ba428414f8165028e052c00c84190a220f142318555212612bc2fc8c111f8643a410c839f025238046f88e331c26351c71f806b009a0c1415e8083168506760c385cb033a0f542738fc2833b159c86890eb033a06545b986af0c9a17dc0c381990b96014c13c83c705fe0e7c190827b048a0d0c0aa83d307d6169411c84708b4b25d42da8e0e87d72dcc3568e890d5e17dc1f542798332061c0ce85a50ace4344875819516e61ab474486af0d2617dc17382790bc62e1c0aa83eb047219041e98471949a11c450f4567832a061c1cf82211c8d06760c381990b96014c1e282ff04f606745b986af0c9a43ac7e390d10bee0e7c12281550ace0d0c270832303d6265a2b3c3d3211a16d451f4245848a112a0cec5cb0332061c1e2805305fe09ec0ca819d03830e7c70c8d4d0336064c6ef81491c1906765b986af0c9a3edc0e086a711fd061e0cc805308d611d429c86af0c9a067432282ff1252159c0c3479787a6223a322c19908d614e435785f7033a1a4c23a82e70cb2014c3268929030e172c2b3879702aa16d40f58a61146e294c51e84db0c891e5e226839f048b107c0c682451bfa350c0cb8dc68acf09ec459888f193222720cec5cb033a0f548388fc2892f0f4c424419d80a60bf4029819d06010fae87490570b6a3f9c2d9884a848b09140c8819b1a81091669e81931b890676122847504f20b9c2d2819d032a066423585cb00a60a7c2228447003e1e5c1f590ff073e125c3db85671a9e06fc8ad47b79bba352c0cd8e16892f41c487443eb8a721abc349824713b208641f5823b0472159c4e5849713911e5e23584c9095e06fc33781c30d6e43fc0a946b7847608e446a424580a6091417e41c18a721ab474486af0c9a3edc35388ed125e07048a746a79f8e0f6448e469d8472089a122c19907890676029819d05f9072e0e58fb6833b06540cc847505ce11ac29c86b7039623ec47c890111fa067480941cb90d2219c7d8885a82bf057c27d419d91f60f4c48041998b96133402982fd032a11ac29c86b90c4a1abc32685f708ea141c02982f3048a2bac0cc819d04f60c020ceca8f10661a742da8f71015e0434095819d12423f1c49a419985e60b9c2b6864d0c1617dc07581cb060209ec419869d0aa216d45a781990b991a765248fc7146d0916179846b0b96065402984c9095e3f0c180827b15e2091457283d107a61eda2e5d06b0b9519664b589b71376234c20b817f16ed172e2e58f6c8c832dcc35b85170a96141c5a384ab149e288c8098a388b97065428a81b90b96071c23586411252223c42c88b3118622742a8864587a612ac7bc46418a721ae4312824d07da0e7c1108e488bf3191410c839f1c8d178e707890510d2219c0bf849c8b9706e42e584c48b9f414c0c38471117d172e0ca84c310da06dc1cf83ed0442455a2d2c0f52295145620d84ff836606e4251448596421b442b6888d202a229a1e5c41b07950fae7088d45033637221e5c44b22ea011c75c424596e63f0c3578ae50c9a3f1c1a183231121072e49083bd126906560298195027209120cac22f0492014c28885650aa615541e5818f03ae025c78481ad02c600540dd81bf0a92018479585a501ee13ec21e857507d60c4c5f98f4d032a072a1e5c511045e15942aa855300c6075427d8f57002a0f1613c82f4851b00b460342458a2208bc122856484e3152481d4149829206320a5c4ff0296440a125c17f2019006600c8b3e848b04447a38114821f09c400f409783ae06c2029c053045e144404b856509ee2e6c0298511045e15942f3810f0272092c1468053048a0872146c03f0aaa154c79f826502ca007417a8078821f014c288822f012e15942aa85e70486092c129825509f6124c79c828d090a043c1d38f130b3a12445e483eb0136172c2d1428d89f203fc5d7424b8a2208bc2b2801500ee09e42d5409780a6025c11785e70a22159427b8243089a0bdc00a8253034b3d5c27d415f9eae))) (q (q (ReplayFast.packedGroup 6 0x3ac11183cd05ce3c52577c4fd1761197e257865e95db08fc0f080c306fe3142574c17f13392a7e17984a694bb007c74191388f5b438c5748aee89e313c41054789860e04a43134447888e1e2411d823f0f59295e1178262807700ec02d46a1860a0acc3504a1387560fba18bc303062d1b0e04380e500a918ce15986c2850b18cc2eb82848b830afc2e040ab81563ada505c06b1e611706045805681db2e5c36640c9819217040764a099412347c15f8e6094130acc15c8d3093ab0e2c1c88aec9393223c4e3c23910910c4e1898a5d046a282a3dfca09153e08d452b47b18f62275411f8a128f6308ec11c89c68f570c4c11d823913911ade35b88d711ca08fc48546b78d6e238c11a88f68f13111c3d887be888f111c3d543eba19e0faa3c0c7810f1117ae04685ea96c330bc5e58b6118512dde78b85cb8b4e0c02065c3050195025604a85ca96df0e8c6414143828633025b0c36113b12d1e2878b46969f143c1108b98968f088463d4b458b263c9259fc50f20592cf64378b3b870621d2598c07702212c962878fde9647143c1108bb28d97022c3654a1993b2143c5918a1906e222c2591c50f0a260db41bb888c964331f41b28c868b43168418c4b198a1e08845b34447888e1e6a567c23b159d2c0e40d880110c92be64c28f71143d188e098862308012bc615f82b31a4102ee05080ba95cb3a147678e8095a30e5c2074aa7872e2ea24b4c96917f52a9606a8d6a89cf07742734aa388d60b147dc4aa1847e1632547c39b17e1191614d8644951b178c61c868709aa3ff2543d0a50bc529162aa8a4494d708e48639162949b14445264a5b970a296c6634a5f9d2210fa52dc2bf196d050e15f8cae8113022c0448c6a827b04f40a181ea94b30c1418c4a538a3a31142f04a4fa16a22aa526c1a702cd292626f81ea948f291c2898804948f1444289909a944731fc31f8c7c9433144c44249cd895a273250acf351f6918a63188628801b022c0064a0d89523aba28ac51d0a2928061c587e293b3143c289876d11020e2c44d48d580622352115c1dd02fe08aa4ebc5131d351ace0ee86b2939f02bc4e7420f841e3efc06649cf9ee20dac82249cd82b217524e5ccfd058637524e1c29b06a926ee28b84ad217d26e62898bda936b0f647c049b38a2e30e24d3cf2106463b1a4cec23f03c208920c3c421030d25fe25e8a0086272a8c50a823f13ad000e189800292fb01fc02b45ad8236023c2d6497b9d0208d47b549699dfa3322419c3990a81057645c90b1105900ae015819b02ba01c2063c0c701ca20ca063ccff01b6336a04dc09b018d255604d80ee928b08bc0884943804201524a0c2e7078d089e0f08226926b00dc05d40cb8576032a499c31506120ffa0ffc04b009a07fa497c0b31dcd175649784d10ba924be7a985348bdb02242f68056925314345b7491d86ee2d12482c519096215a23c1c6550c4a418c12847818f061e1c1c187808f13247c49c83850f111e0e1c8838b123919b63c18f9c87cf0f9c0778f0b0cd924062a98ed28b6f16dc22d48fd9d060d5247dc5ff0b6923e685386d291df08b47c14697873a15022f9c5230d2d073604881cd063217742f948d584d20ad419f82828dd31ba430f483381b236023fcc08900ad1ef631682848c0b148430285b28f6f0f4c7f147999dfa458a3abc291074d1ba630586cd83ba089a355c3d307062eaa353c0d501a633d2348c55103ba15f2341c5f70aa2077481b857c8ae300942b886e881d3022c04780e88cbf075c26346598d5e193479046459f661132032c13d00ca3c12002c3050009190603b82fe8c1312a486d45f9895240622f1c4a91d3d06762a5819c848b152c12245d18a1a26ca2e7c50d0ba107e603681f88b97012c78e457780d215da006c2cb004e0152000c0d9000a0afc7588683001a00043ab45a58a1232e22c4c3ff17f23b722b7c509188d159e7e981dd18cd14565b0853489ff06dc7aa44e7a222458a242cd6f1a1e03546c444758d9a3a32238c3d90cd1118e25181bb08d110760ee8239013d0a3e20e828f1d71112e1e8908e888f08e43cc44198a5e11920cac41f02c2112a00cc01904620654110851100c63ef2205c1150222028c60c43eb941a2a9a1e5c3db0d210a7e87a9014847b105c64841498472407c2da405382fe2eea00cc053029208f48a08018847b0064029823d06020a6c3de423d847a00641b5819500a60c042078409053604ac1ea8ea908d6198c7fc86b9095e189426481c704a20a7a1e2c4bf09fe13220cfc17f033d0f061ea840b049d0a7e8a28371070e299a11ec05302923fb400cd06b0031072e6ac8ced1af6334a00cc019032a014c14f830105fa09ec14d82e7164642141ea83c31d5211ac0e588c5029a08f429c86af0d2619640ee88bf111e230c44e83231fad08f652e8a27047a448c77a41cb8396204c86c88bd213223020e5c5171daa3f0c35686b9095e3a2431284c509923bcc23581c70396094411c812b021a02bc424858909c20c8c654895e873f3aec24c431b83ba1a7214fc4bf0a2a132213cc191049909162a8854d14c107062a8896a833b153c2a88a4883330a6c8504187897a128a0a8c1910d75052e25783d50add006600c805302930a6c18040198032231400c81491eb206540a680530a2206740a890a120ba106413d829f02aa) (ReplayFast.packedGroup 6 0x25b63db85c1138214746538a6512da25343d94da78be6036c04f457783c23a146028dad19ba315435786b9062a182c312869d0aee3bea653c7c1192b30145ae8cdc95633c3460247b7831a17044e08a211436283c5588e11143e3a141e986af192a256c81f902f0f6d32567048e129563283c6d3903f16ba402a4e0ca271562262428e87cf129b0e2c65345c193c6091c0c689e713821704289821b18f23a6c64a45c18a2e25344ed85c1194e1e72567c9e1123a2772113c23f1d123cf411386688c0b030c302422787aa2b3c1134d8187b23cea567c0eb0d3115de0468576955b04e452b49d195ae08fc0f0852315962abc5568e09064a0f4474a85cd0d7e10543688f3d15a626740be84a28b8338344ed418d831a27440c685c1141d06366c08235159e279a0a7c14f03193a062848c5c8d07104c28c85070d0539e64f083cf13bd39ce1bf8a1c992b253446c89c11ce6056464a4e7393ca1e7474389dc9cd705fc5a04e678a26140c13b834d05f139960ee8d4e9c8f391c40e4679944a318c33c440387ae100a4c0c9870f1a0dfc4c04e6195961f241bf8ab69cbb178464f81551cb302bc70c4e4984f624a681b89289c8f056440148e79382239c83c895a9c33300c82f8eee9927324c4154c6398c6261a0d7c231035d385e27e846898c7056448a48fb98c63f4a343c8fb0d0d3856126817d038e0a62709c5a511cd38468858a2488c710842314e0f845e2402706c37113b9382e23688789b4f0dc450e404180823af26d2cda71b4938262a888469c0f3bac2024e0585160d52701c1d31ddd02ae05580cc9c0309a41414dff86462dea6fec46b099937ee1178eb4994f02cc6534df98646138a6efd0bd044137260ed907484f308d413c8e8096272c4c6e44ddd86a645626eacf6909fa2e325e2c87d117211bc45e4af195e23e3c69a4af19f962bc46954349869207b426d84e1178936de06185f297a715747f74a4f8bc62f4c30449a1949e2092350d0d51b6e2682142c02d056609a414286a09b930e5c1ad4dc79d060d623edcae10fb50cbe198832f003d37161a88ea69b83152c2a88a62954b2a946824db793620f844cc4db387b20f5c55e4dad9d0a3a2c81549f9a24220ba3d4c99f06e226523cfc79f13f21ea41b887a093f30dcc1c589f88f3f1e7c4f4837f13e1369e7d68ac706f21f326bdc4831af606541444da59f5a1f9c55d838f16152ce6780801b0b5524f6896893d09562ce26cfc9c309fa2e6a6ccc0eb0dd1365e2a7855112c136560be8228941b14245064d918a0e3e626c4c4d51dcd36065678a269aff08e45f747bf87b21efa374c6e9049d2fbe1278bef0cc535ee75c8b6502c6113a6b7ced118e535766ae86a71afd35ae11c885494f329e42588a7a99bb33745b94d6982aa3fc23dfc23920151ec63d887be86cf0c9c1f083668b6708fc2d94b2786662c9a09ac117026932660988c988197023c0654d678a42421a578c2bd15e1067e255819e9ab30c2489542fb872e0bea319c3050c65355e2a98bcc928701fc4a142af83ae0aba4bec02112f929162a98a44994712a465144e38a16138a36ac4a90da9354618491288693142c1a44d4f8956444a6a6c4ad1fb1068625681a08fdf44c43f74097845a025a3e0c7c12281352e1f8911c97270e0487b4abf83ce42ca239c47320912ace5598ac307b62afa09ac0810269026e08f809a9133012c092889894132e4c50482c305760ad468e4b939726352c16682c71a49352e72d82d11a352e4e5c98e5c9a8f3d147184d4587321022211c0b9016e108a64cd16317de32621dbd12f076d16261ed85888a5308d4294441f9d4a13cc5a5429b85360a3e1478eb909fa107c1ac8b69208d350e77183a09a83120c2664aa187b62a82693c0c31a4d34f61ec85889a73075c7be80969a6308bc4dc4d27847e078430241f582620e140fa417982f2054a294c1e10a51347e29082391df63bf476e4d0387320d5a676c5071fe533765f791629887120c00c4b93972639aa3eac4830faa310c149841f02ca00fc1804b99845a2e62020c2a100820bf2341ceab04f6416c35786830d59336e0ac8bfc95c712a42568906955b14242858aac95b7106c00c87d585262ec23e8cae307161fa23e0c7c106f61f423e0c7c106fe0e2c55447c18f820dc43e147c7a1f21f1c55587d506fa2b6a669c353187d15ee035857a83df07740f74cd18612403a664cdab1b0603646804cc787323a8a5bdc50b16f532e628e8be58a0e2f9265bc55103c23e2a524c4ad02b219fc2fb8a490875128e20884d1196a128a54fca9f09fa2e82648c2391fc22dcc80586b907ea324264cc39116e53246312916298cf14347d44c5f992a2dca628c3771f4d311e11c85b2988b2b5c56483771579000618280008c0f07743034c438526113a61fc04520520a82360c0450d81170611a823f14dd16e62e083051e5d135e2dc84d70871089624c8c5f0449304611689b898030f646004c0786662cd2250c01d031a06fc2504bf987062d5a214c429153d2f762868e9c9793075c2664baf897a41ba570cfc915c20e2c1c88ada95c33f245858fc9070a2b825d5cd871ada035468647db97561fcc3ed836d0fcd12162428baf1aa2038c66e4baf81ba035c6694bab975644943ea4bab87063fa2130c22f04c12e660eb825e972728241658d26970f)) (q (ReplayFast.packedGroup 6 0x182c3dd819502aa178448b881a832b10bc29886ab043e1eec28e85330d5e182c2fb819506a20d7c48b9033100a3eac42449178ff63eac40c47bb8a22286c74d89e700310d7e3b289170ebd0d46355851d0a661abc2fb819510ba1d9c819881a832b10bc3228b9b017202dc5b241638032120c1a88d7b052e06540b1835e885f10bc3dd86ab0a3a14cc356860112ee25944cd49778f7610bc35589290a3a14cc357860b101a3eac42849298a3a14cc466c6af0bee1ae43128e5c885f1eec355851d0a661ab430086af0c1610bc49488cd13ca25da4f3c24305be3232466c4a9119924a628e85330d5e19fc7c981550bee41b44f38e03100910be35587bb0a3a14cc357867f0bc615342fb842f0d5a18043058a0f125225de3be852910311eee355851d0a661abc33f87bb12ed286e5928c851d3525de4328b031f251eee355851d0a661ab43008a1b150a25dc3dd80c303b61ec40fe4a1b8d562792507c51d13cb14cc357869313c9280e0bf84b10bf128060598cac8b7309a42dc495983c225624f3c4a91d0a1ab42a6851d03b615f47a149e58952449c20a8a8713c705544edc27b0c812336349860b0d56449c20a8a8702aa09ec32088cc92e324647d58a2892cb1e54294896492531aac4ed88cc8d2305540578644885f3d6c13d842f1251135e286869088e711cc5e243678a420d9a000c08700010d462418970814f0d44053427384e6371201bc32b227100d600985610aaa00d401b9038876f0f3c1db40658a12135a026c04d00c927861e78c0093bf0f4c5fc45b9857e16e2293c50d0a4d1e2e2a88c968efb1df47d5878a8c8306bc89b864093b714e435785f70cfe153420a8e490bc5275689985e291d73c8447549d187260dec3f249c18f6212b435b457d8a0e105461c83370af926d657b83d3165d26264f683d31405261e51583cf1459260e1e988aa819f033c2f7832d06ad2606412838320f91f0e14887c3060125c614b844e929f0a4418047aba1ca0e0c84545f38be628f2189c7ab06252336415897112be23347d5894e92db2a441e98a7685130a245d849418a223a5a49fca9907a629fa3cbc7971165240e57189031539247635f8e8917f608ec1fb869a92372a8c7508d1b0592349235ec6bd1a1a0b1471840bf8a6202fa48bc17f15c90fee1f983fb12d124566a5891b07a224aa021c03f00860452488d065121f0f544a040a7814e4562477c8ad07a62222473c531003116a62d48059089d05465b986b90c4a1abc305823918be054477d45b38b66280456e48d9895a12a449f48cf8ee60e444554169803a005c0b447dd93aa1dca239c4731c1611cc43b47d7a156208a3e8c22d1a711f361bd88948f93144c2aa83290a051f1625e84c48f873c5c17147b786f60e4c3b647b386fe0e4c50e47af89fa108c1ab478f9b0e0364686477fa08622aa3a1c3d107a628fa3a0c8cf10551ace831824c8d5711ac75446a987262af2351c6a30f1e0dfc4c546a386e20e2c3c846798fa217ce1b8837f0fb917062e08b0d07221fa22e0c377227516ce1bf83710fad11c62da8c0b1df50f9e4a6885086bf02dc6e342af87b60ddc7e14227855e02fc565850913ca289456b823f0a4608bc1138ac706be144c5db8ad3095236044dc8ac086bf2b2c4c38e09155e0f4c1af891518c612b464b435f83ae2b5c11f82991dde05f40aa86b2844f0abc10e8226855f02fc56b8acb13ca289411f824706be261c53682af0f9a086c63c89d718c636dc55d435f895212b456989150436154c63b8e9a855f02fc4c38ad714da289412389e503c208fc56587410e8627445608555043631dc7108e9b18c619e43549119013e045c6684261862a333a113cdfb036e098205fc0bf06be0f9c1138c451cfa21d41bb8a1d156e08bc2898bb721761054254823f0722145c2838e090f1a1a8c6c0877f18221f12113c22f0b662dcc3568e890b82211c11f85f310ea11c4113823f16e61abc305898318be41e435d8155055e24422e0c9e3137227845b986ad1d121abc70489df1cf226d42d284af16a623622d9c22f0a262edc2838e09144e2b344f38ac915aa147425484151daa1abc65b8321131241e47ed8917079e304456143e786be2cf41af83e710fe17045b986ad1d1221d42d988708be72dcc3568e89158a16cc55b45c1817e0d7c1f3887f0a3a288450f85c10be608cc48e45f391de239a2e0ca1f143604ac35583db14390f9e1af80bf1c12279c4f189db220227845b983d30d5e0f9c11985a511b223bc095851713c2276c35583db13b90f9e56789e686bf02fc09c883510fe211c1af83e6855f05f415743e782722ac21afc36b081d02fe0c685c10f6e1ebc05f83e71b4a0d7a2bbcab307b20f8455a435f83c23a1466e857718aa1abc0698c990bee2be205fc5c10f5e063405f87b7048e0d7c3d98aed14cd0d7e3e48c95043631e44eb8981121e1dfc3e181590be60d7c88d490f83c22bb448781591b4d1f263e48aed156d1ebe0c685c10f5e1eda48ec91d14391ebe50787af1ce61ebc74286ad0c0228740618ba512b51ede5378a270f9e1edc1bf8abc8f6f078428e8c551ff6034c6548988817f17040c689c10f6e25b405f83e794d2247453340bf817e2aac48e8aa8817f2cec0f0851d1d0a30146d68cdd18aa15dc3578315023a034c64c8aed017e182c5e383e70d39) (ReplayFast.packedGroup 6 0x258413c897292a71ae431286af0c1625d44a9827912c515be2b78915139a263e846898d131d203e1488e988d23028c8ac451d8cc614e429a851d0d21099616c8f6684af099440782571ea90996298822f01b708740ea826480fb152c03e80da930b0284883497787f22682407c53103aa203a471c9cd11d11a46503837713f508b611688e28cdf19bc348847491af12f40e984c89003235c4008a5292af292440d47b78a2e14743db895692e310841e24965895e086a471cbdb09d2237e25f8f6881b724dc46f892501b624aa3dbc9cd11c515be28485cd0ade365c0ac87b692b70ca44accf69171a12bc87347f184fe1fc2494c3971625038617380e089a310847c444cf82fa4582032c50700ca13442678c5c81b7104c06d48059112336c40248fb9b22133c26d8fa4884b02cc47d4179884a05e2195c32b1c0924762a5891c8f931f2473347e58a422a822c4c5210b1103de08a80a301ed05860b0899e87232c241bb83910fc9246e35586630d5e152c2d24917976e20aa407c22f101d243e40a88bb20da20ba407c21d04bd1fa62448c8a8f9f056440746a98aaa0ca47c4437b8d520dfc1bd87ce8d531aa43f448fd871a23f20bcc1e702f1053e29781bb037e385c0a748fd86f62c32293c3e91c8a38cc71f8d0f057e149a466c82513be207a41fc555128120f62a88858906320c41c690d6906326641bd89848ffb400c00c47f3939221723f8c3871f8d1f9e40583d31009054e0a9850285cb3c8c172415382a63a0a3f1c42108d11f2e3e5839106ee1db23e5c89306fe1dc2144cb6505111ede2a7855111d91ed66a98ce089430ebc250801e8f6714c43e68e608f4f146c28c8b0e8f4b05f454f47a185b23af23cfc3d314951e760988e068f2b05f40758a9e8d230f542578dd48c131a443048cd88f230a1c17882f88d7b104c22d85e90875109e21384a189421af23c6c54b21e11df6284904e8eaf3d7c58f46bd85e2129a199c333180e2c9c1eb8b168d4f2a946c246a5876634ba351cdbf057e36f2348cd5d01be03646aa42a180360a82304c6a719c5118e25e8462885f10bc34844858c1234021bac3751b4911563db848486eb3eb41ba445388a6115422b8e3888a737ac2298df6855f204c4058807055e2052348ce331f46343a304cdeb057e37ba2bbccff1bb20afc6eb45278aee2acc6d98ac88a2b246c57844858ef20df444d444d8b0a15cc159857487171af41c5435d9a8e0d747c68d0c86eb11341c783750fcd11363f9837d161510be2178d0d05763422217c2c31f410e2e6898e43057e38da1aecf330566341a1a8ccf5203633ca175c3ef081109b623e8ea8846b105c258909106ba116a10dc67f0d26178c87d860883ff2d042fc826b061e0baa0cac55d20ca243c8484163977e1d5c5de41618a360ddc5ab40658a6a1abc358867f00c904fe20a8c3913c63e4a070cb49027e2d0206dc3270a4d033e2a6850720a900460ca8011019e1e9c1bf89f6819f004406781950fca1f644e883770f960bec3f840cf832a0e2c1c9837f002214741b586ab0a622b7c55c80cf0a6a1abc2fb836b043620ac64f80af01ae0d6c24282dd1b1500460ca853100221e7c06d8011032a1e841bb87a506f60bec3ce40db832a0044298879f032a00441bf8393072227d417d89dc8023147435585350d5e17dc00880e10a9a0654298866d095632e406d833d193e1a8a06dc0110ed6038400881950d5610bc1c5837f0a3a14d4357860b12e100460ca80db00221aac0fe836b02c6294c0aa8d9e802307fc06d80e1032a1aac0b082fb002241343f140118a3a1aac29a86af0c1600443be41ff8ece036e0ca83510d56036c3d981950f6a07f61b5829715de0d52008c51d0a6a1abc2fb8c9f14a61ab430081db03fe00420b1c78d06f61e42070c19501c2058c35186ab03fa1a42008c02f0a6a1abc349854d0a0e10545a48c3902ae3e2c04c826d00221a920fec51d119a14d20b1c51d0d5614d435785f706d614c40fe823502c61e5211ac6ab0a6a1abc34984a9082a30e44f18e9283fb144c64f80af06ae13e474d4161a1a6147429a86af0bee19fc1b58c9f015e0d6c7d689d5052e233a070c19501c2058206dc51d0a6a1ab430081e1046a07f406d851482c30e2c1bf888081c306541c9851d0d561a4429a86ad0c021abc2fb836b0f6a1ff40b0818d0a2a038406d8c9f03fa07844ad4161852e2a9c65280b909fa23f40b0844c8ffb0e441c9837f156a0dac5d490a321a51ed60ca83930d5614c43da82fb044d1ed61c8837f0a3a14d435785f70cfe0dac8698b05193e02bc4ea46918a62065421787b50a62086c2898e9b048e111c63c442f832a14c43da8351832a0e441bf853106a22a0c17d801886a31a440ca839306fe14743558531044e0d44217469183b62562217c19507220dfc5414351950a14d4357854d0a0e105461c8f8b04f60d420cac195107e1a4421786ab0a3a14cc35c86250d5e182c2fb819510561784408827910a91a460ca882b085e1aac494442f90d206560ca8763085e06543558691102e20c450088368d231aac3fe86ab0a721abc2fb881710623dc434885b48ffb20f43fe89cd102d10be21785310f7740d400c442f8d56065429c86af0d2619fc41e84a9082a44d41afc9e30bc50d461908ca4832b10bc28e8531043e1aac29986af0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x264236ac83707a620ea26ac4150aba1b5426a82248fc706fc14c47438a1e1f8c4008bcd0aaa24143a18986920b2f342aa898f179a1554575831310f308e41ee480197b624523f1c2310fcd1e56291823f0ad61b44305899d0f2a19da3e8c55d12222412224c0df08911eee4b783d312e91ec63dd87af89023aa23cccbc909021eea04bc077012d1b2e0eb82988d47143434d8bdd0abe04ac0e385ff18063fd477746898442083a302c1550c4a39621eec3dd015e3dc42fa85f71e7a187c70a86ba87bb01dc1188c03022604ac6cc418587ba06122d4cd410031161e11c80770b0e187c2fb860b1ee2409c3664587a2c63bec09581c716623bbc0758d688693142c1a444f7879e34f2241c483051d12d62898952808704e4117809700861f42232c54b2139115e2868c5a87d702cc5e98bce876b0fac03e87b0844f008c365422386fa3b7a0a7c14f04460b1415e8cf0844736e41698cee831b0eac1f4416593021f744e68780821f010c0b24079802e017c0c68079002e006c00e810f0899063600b805f0486211c00b805f044e11ac1da84b509ee13bc2c38b8b036610f425d8575031a088c232845703ae08340bf89128b0f37f411343b5836a3d22113c01700be161c11383b108f620d400b805f10f2211c2a9887b10fe12c411f83b5038a10f22c3c019090216a41d8457783b608ec77244f5847e1812236c13117e9108e2fb864d084511863cc8c46884707b42709096873f12ac0bf839f1ee1098611c846d1afe27343448f9b0b0e023408e826088431aac4dd44198d5633b20cec42108c105ee2bb89cb05a20aec67d4179842e14b4110414f8d4633d208ac52d1d95028e08a8111014624d2030c6ab033a053c297806082bf1754649414f84ae0042030c19d0a2601842aa83291a622da4008814f1f120a2c8ae414f80c21554289819d1a62004440083290822108c1ac827b1d36053a030c06109fa10443d7842306d60d6413d814f1c06055452f8538829f0dac0ce814f095a3e120a7c36b1f5e178c4084061829e2da40ce807d02f610640bc847d00c201e603c815e82f7053c5b4807d0a263e24145803709ea0c020bcc17b02f1106602d83b082f310b420c846908fa06fc26182f505320a2c01b816900ba12cc2268e46829f0674289842d09f2140403e8277215a3a0c27c851322ce053c0b38178833b01f425e897f030e0bc40dd87e30a262da40ce47e389e61f8a3bfcd0b1a220ecc67247578eae1dfc58849c18d56145c5f246d786ee412a2dfc9f107a62812267c4a90a12283482885bf04f6055431586408947137c26784a28c930db41ed83d30646359c7ba86d10dae193432490fd18d9259626684c908d62592362c1590d8926e60ac81dd1e1d26be1598a588eaf1dfc3ab437386e60de444241bd837a386a195c8bb0656223a4d6c13b02290a8600982a08f271e4c432490f8a12243a4cdc83b0186224a2a2cd5b19e203546be434f8a5a1512107c4f3041d09ce1a7827305c125de35586888fb711f4232429786d63b243ed428f852e0a3a3d0c23113ae26e43d041ef9db207ba4b1c3d91dc231ca201c54f0805255e2968fd092a7154c74b43b784f60eda49dc51b0a322c1a487c50b0a1a264247ec27b1c5922b657d83d316650d0e1a188b090c73d9c8b3827b05ce0a7a41ec15918cd2016402888507a2227a402c3cf171120061948abf05390cae44e88bf0656230a3e5cc4b09ba3a023dbc51f0a42225a3d0c3e90b4519f642e83d310c506062ac855d0cfa20944428893115a0604427467d8aba0f4c4478881103e20143f990110cf91e4e42e827f10b51df621689a107a61df43f347878a9620f20c0c1dd03011df60ac881e8d6f124c2c284b312ee168a215c82b02b220421c5c38b0ebd02ae055842b0199149e59a83d315f901d614a80751c59083e27e8501041d0cae2378526853b0cac8b2829d01720d6a350c9af07a6264a314ca7d07a62a5a28ec4ad0a3915be3688cb48a4f0c8c1b78c2683030c8c0c043cb8a960f2a28ec1590ef90e061c0851f05520f6c4d344d1935e3e5c4c943a7865245420c0c52503010e2e0ac8760830314240c041ff82fe07fa189d0dd12a509e64d883d31329094653d83d3152908663148e00833b154c26840bf82aa380a03ec07d085a074c03b82311dde266c7be407d8d5614c412b8011043210b403e80bf12e210b42448063071501f612b801100fa1edc0ce836b081e14d409586af0d7212fc31284c9038e09444ab88011191067603e825700222ebc29887b7043214cc357867f0bee067413c8ea90aa60bac1f782d91f76103213cc247085a31dc0de890f108501f62988257043e004428e86af085a01f405f831304f215bc8568061074e149a2b7c42d017e09e412b82470a620ea42b789c11c4501f62988257043e004428e86af0cfe1a843e5819d00f91a8612b8baf002101f603e851c86270bcc17e897f0bce12241c5419d848e10b475e827b033a389c18989c11f2106762168167048e1e847118dcb037a27e203ec257048e1ab41f4807d033a389213cc393071a23f43c989bb0f0d01f635089cd00fa24ea0cec19d04ae10b44e086b712c62f5c4e68278933701d4800499980ea3ffa0c4c18905310106179804092c72f5c7b085d51359254e53983cf14e909e635c86250d5e182c4a983cf12a2) (q (ReplayFast.packedGroup 6 0xb608f8626805726042684005928601fc34740018056026c6f480450176360c6f780011be2026c6f4802d1bd60d8410c82dd000a340210cc00105ca00b20c0c3171bd9026e79181811b5637bc04d8d00830308fc6f780011be20ff4047802d0562003c18f800c823334040078b44800337bc0c0823f001e00046f4802b187a1b3c69f810b1da60e8a000cdab000201cc6c14001805a37ac16d8d01011e0ac4007800106ca37cc08c85951e4904661f483ab023200ac17489550d22364a0c0cdef005a0ac40c08de905b637bc680808b001e041469f80210d8d060611f809b801e04143678d3e805b00b401587c71be100b61d0802b805637aa002c00f000a08947588dab013603e46c9402b805637c46f782bb005a0604438402d805637c46f7833505620a446f48deb030200b469f8deb052237a4158802b1be237bc19a800f0c6618dc2ec839507fa04146d5402d8c6600b410c418186c20742015cdef066a0d4c6f4823f0056003c013800d0b22175c7008dea82130ccc03e875680f7041c77b400f9bde003c03d8dab0212028661d8c3d0ac9003e0078de9007634fc68080211bd61214042c30500e101ce0508ddc80e302142d08072801f003c015c2b10596018c680400f9a7e003c11e80850b420a32007c00f1a02379469f802b0b3e191c3408d59032637dc01cc1bf1bc500ae0c08d00801f34fc016805b0072370c12b8df5086a096c6f280710056167c00787bc84b737ac14281b908a5095e03182df1be218fc6f5423d861206e46fb407b847a340403d8d8301a63c8c6b2407b847a340403d80cc84a33c5c69f423f9e46340211ec051025603946f880df1aca332405080511bba37a4662823d220a0c0211ec3351bd6009c043823d0b22015a11ec5d71c0108961b0800083c301bc18041d19efe360a0c0c59312f905966f882bb1bd502765e18bc10ac9014e0298257030207440f08fab013a05fc4bd81650c261b6411281c70902131c257902b04f1060604e823c82cb014c0f98165030200441a1422584ae014c0e881e102fe25ec0e38fab0c1e18ac3068653013a15742c384150bf212bc263846b053210ea0f0c09d030220aa04ec181047e0894029825703c205940c081d1013a25b40bf815920da353c2fd846b061a18ac0cf90810bf108fe12d822504ae014c0e88fab0c1a3b0c14c85b4844b059433e81d104ae0604402825b0f2e0894812906911dd0606402805304ae1e5c179823f0f2a12bc6ea84a507aa05f43348c171339014e02986d4813b05941284053900a0274029852d0a8206040dc8d42830340141d040538d56014a04ec18108d6014e0e883ab02ca1e5c1a182570cfa08e43318d7f064225dc35786b907aa0fd418a811d095e182c31286fb0df2375477d88af21e605fc02982e922c20274077418188d611ec2408299062607440c781650301097e5ed8e2d00de040c3d28d4c847b1eec0b2c25f0a62201411781d1031e08f4355835f17b6059c14c8c3308fa05941d48c2e853307440c7877d13420f4c443423d900a3afc46f880504be1aac2aa894103a215642ae825711de146414c823d119a12c44e688ba847b07442ae85190a6a1abc349823d053307442ae8299210620aa1afc83f1009097e12f835f0d41097e40285551282097c2ad835f900a0cc62aa8f368627260c443429996560f4c579425f845e20142aa8ed303a20cc40ac8ebf04be11ac73288df1159097e4028ebf11be08bc40285551da62f6c0e8818f066222b40bf8299098e06cc12f429983a2063c19888ad02fe06fc12fc1671841096e45783d31115095e24b884e83df067c64e85e483a320140f783130fce01dc3cc822f04ae13b427281d104b60a647778c3503763f3c759425b80ee08bc12e840b1d1d074603b822f03a230d412f42579e0e0c4a0f7c7e70626095c11681ee84af0c4c22182570f5907be189844303de095c29341ef8fce110c189825b04ae16fc29188ad066208fc1af846b03de03ac33b86130db2197c2b5435f8aba1f9c1af84430626095c2df899d02fa1b2a1afc4150c1a183c329862b06be3e4a0f7c4430b7e1f9c03b8313045e044c05781d105323bbc0be815506621a840f7899c84b70c4c3f387990886156c4c486ab0a2e1f7429986af0c16096c3cf8a2e84b71554117823f08ea0f544ce867702fa03ac14c8b31079213ac12d458793560f4c4c8444388860c4c287822f1001110e189904100ee110c00a81d71732401410a80790b55110e0eb8f08882f044c0be903c86271d0c18984170fcd0c4e18987430fce161c03b86ab11fa02fc2ae85d50886263247ec0bf0aba17544c044438a723a4422143138e8622c43a187e70b0e01dc355855d11fa0c4c49f85170cc61abc33f8693027e2a541798e2d12fe09ec7558a9291fb213c48287e68887157422188fd02bd241635586290f5618144d846298462198c6bf82390d5e1ae4095860b0c4a2cc4482824c8b0f1ec4355896d0ab6161c5258629135524160e380eb1b2a0a62314c7b10fba18160ee8539195a407430286b88b0f0f4c482455b95ea0f4c59644178c5208c435083310b0e149a198ca3507a62942197c32f22e6007a190c6ab1f3508960ee82390ab215742ad851f0962105c62082250da2182c7c5831b06422e1a07ac0f506622e82482c7b1046225b44da8a2f0b0e) (ReplayFast.packedGroup 6 0x1aac4e6875f001a18143b2400d86061de40dc87730ec21aac4e6875f00ee08c400680af0612044c3b580eb067e0dc450689d9041a1592006c0550ece0c0c3bc87610d5623ec006876486130dac5f88455003100360dc877309521ddc3b086ab139a1d7c36e86db11ae1dd4006877a8607143c0dc8773060612b4254875f228e1dda181c77b00aa1d9c0dc87650a961d8411c878b0d4602ea02ac76103721dcc1818e0f0ef21aac02a89cd0ebd015670787790eca1aac3b0877b00aa198a181c76103721dcc3bb84a9060602ec3c58764860706e43b98777082a153435584ce85bf006412d842e85b7107c12d801908f60b6c28a42dd8ee21db43bd83db0ec2144c1e7876f0eca3c1c3d087670ebe02ec81242db8b620e643b8877b0eda066423d82270eee09ec16d867f17050b6e3b98bff02aa380c05d4227883e1d840ce87750032154c5e682270ebe02ec3b28773095a1a1c88741f5a0fe0a3a096c053121e07d44438885111e0f6c096836b05b60e843b5848720c6188a096c52d1dda16c4765854110ba222400c846b17260aa409641f580a614b428782df1dda16c4765801906060b740fa877b11760cac4178553084a3a6c89041f583ea1dcc236882683eb0f6c803827f0c9a0e0433981f50ee90b7e16f805306071dc441282e58ace213a16fc05305b60e8424382df02620b9441787831fa50b9632484af1dc50b7e243877b07b613340e38d1f0ec904b620986f30dea14841ed824910921fcc68f8c4708c216242c686d3025a12b432e8d5108b50b7600c885d0f26219c1c0886c85b70e84016876700a6206c42e856710890ab609884608533146c36b428f895a1b120c0d0090ff905ae28c8180821f15847b1810f1e221ec40b5428d8a9a15f211ac51f04690a1628986a8803321c414288750ed2207442381dd00320a3442d822f00c621fc27a8835042a090c769428d8ed20a1443a884710e204c4230887e850b21fc4238871103a00642908285025604e43b4885b0472139c8b180af016618744378e8917be3b741f08872850b103c142881d0ed20064423850f06d60e6443780b31ade2f6c43942859e1a211c117885b047208c44388521103a3b7436881b90bee21dc72385b484f302bc0384019803221fc43e82790f6221dc35580770462145c180827b187221ec46b8bb704421fa213cc87d100606e443b842110390066355887f04f2006443b427990fa207433186af139a200c0eb8278850712a409f4279885a13344b284c9091212f443d426f8d56198a021c077008501568aa90210d5e0554057805484d7075c80240d581aa36320cfcc430d3e0062090cc43051e0062041cadb105500c60ac8415095607740bf85b5201a3c3c2fd85f500620c343158f3d1a9a067c24c849b0d76020c18781210c75096e2f380590601095e2968b4a84a341d426d9076849735b429f8d76847f018c2ba423da1823b020cec4bd0339089e240829a844b41cc24381790a8d08667168329177a03fc5d0421186023c5c170420381a6337a0e8c4ab083106e63d781648303147c2928b1682cb059462184c482cb06e42d441358902310a08fc8f5129208e44844119917a226c154887c819727e445d40bb87161dca04accbd1fa5023e29083db06460db42a5850b20b237fc1e585d30f1a163408d808f0c720c2404a8368816b179c05140a1847219ba04dc32901ea256c5b483ae810b144c15885650602179c226408182fe135203fc4cb1df501c662f8b7302aa1abc02ac60b007308c403b8417035d00b610a80298a5a32ea007c23912ed003628c8260800f196462840059026230442b815d049620b2000c0011b5630ec61e8005042234fa000c00d1bda00041818dee8003021401c800102ca37ba000c0011bd200a46f380391be237ac0278def001a37b4036808f07fa16b42ee802c800300a46f3811b007237c40068ded00da00046b2800f067e01546808071000e16bc69f807f001a37b413580011aca00c400782830c5e080c05a4071801a37b403680391be200a46f3811b00aa34040008d6500e201fc69f8081142a3dca03fc2b10bcd01c601c8df10052379c038808f1bdd01c60068ded00da046c13580011aca0cfc0188f310c5a0a0a02ac049059a021c2bf807e805300e46f880011aca003c6f783fd0052089c6804029807237c46f780011aca37ac0148de900e22352014c0391be237bc0e28df702ca37ac0068ded04de00a43758df4805330347968028807300e402a8005090a179c69f40559bde37ac00780011aca026c6808023010e01542cc85dd001a37b418583188137026c02c80398072026e00682f880730ac40068ded1bd609bc185804f0002359400782db05b237bc6808df5011e008c02a81190b1e18c41568453038a379c08d8a0b007100366f78deb001e026c6f480a11a0200342cc85dd0116026c4d78de881430014128409b85ee02160028d3e80e318b4014c647019500160028df11bde00046b280291bd60aec04240059bd637bc0008d6500520c140028de9056601c2002c5a700023594014800f1a021214002407f804e1b0a000c0011a7e042c050402d85ee0602000c0011b2604040504001805a36ac7918d01004201fc00083f1001e172409a402d9e4603e46c981d11a0201fc02480671bde026c01683051bd5026e680807f0b35))) (q (q (ReplayFast.packedGroup 6 0x1a4c305806d04462d2425a821884471c9c7ee873880db15b4305806900da088c1428fdd04590a162b6860b0e663f74111422d877a1cda111c06900da1c841de8724843320ac7ee873a83433ba477d40b58c3e3862033c701016a019c0d04215816615da0d0c6f10df61c140d086d10dde311c37b41a180d201ac3058bbb0ddd058615f801880cf05846ab8bcd00da019c2aa8bf300ee08545cf416180da01ac0b08bf31eca2ce462b4161816a05840cac4871d51058637681a11da6065411180b304321cc41c481608447065437a8285044608b439a837d0e610a16034806d0e1a1c247ee82190c2202bc31e8bdf0e220efc11ec3d5081108b611185b10e621cd403480670dfe0aa46a481031b41088e034806b201a05640dc86fc83430dac1cc86f502c301a4036806b02c21c7438f87230e3606e4393827f0cc21c9439585211776285c7f2860f07aa12bc3158dd5169220aa0b0c1950166086438481b902c10656033806b0dbe1b847ee860f061a35340dc86e682c3019c03580b30342086439c40b582c21c0411a839d073208bc09c80b5032a01b46ab8bcd0aaa2fcc2c082158a923c020caced300d62fcc7b284ba82c31bec0b081950ea201a403687290eba0eec33586131fba1cf20cac069032a0a1410a82230dc60ee433586130459088e142821500da01a41118e7f07761d2a111c6650cd6196c3098fdd047a1bfc14c8735064e0f5c1118730853308d41cd8732847b08d4036829d05320e6c23f87451e5208f43974299853221c214ec2b10e6a0a6611a806d047a0e843968ef900c6015210ac23500d201b43b0872107361c8c38f832707ae0ee411e86650e32196c10a822316361bfa142c23506d601a4036806b077a1984333827b0c560a14707882b16921cac393849d08ee1bfa142c06d00d20ef433586130cca193c2bc822d9fba1b820cac1950e9108665cb8fdc832b1b94392806900d606543a387371fba4034306860f02aa3b0c3158f71015e08bc48086450e9e2d243a6419587a6159c39b41618662155439481610eb21cf47ee860f0c562d244a0875482c320fc3aa872900ce01ac39e8fdd0c1e0c346a6822d0e2d057e1bb8e8d0d5a195c8648367053245ac15182ec80cb0c4c0ca84ad031e1aac4e6882500ca09ec0b083cf13522fa410c836b13f2057a032c07d0d5627340c78513095a42e403289b7079e26a42aa832916d22afc14e836b0a721abc33f84390bc6104441584270509065635585170a9612b45f28319032a10841898825045e09bc35786930a260f3c4b08917079e280c03089a4863306546988312832b0c4c0ca86ab084209bc35786ad0d263a2448d8825079e25cc04d832910561f440308978832b1aac28b85350d5a3a243578693095a152c5f289bb062620941e78061062e25844b3809b06520654415431799220fcc7ae431380a612b418987ab16b60c4c02984ad104a267c0e08f788627014c2568531084200ac7f0416199da0c4c4d4854f02c10c4e5f4836b17ae153475e882a86130c24412430f8f6a15120d8cf7b03610c0e76b82eb83ba215a149cbb3176a159211ac00d046a0a4c1758ec906e50bae11a800d05260df400c82eb222a0d5a175cf2305d63bb406884911df10bae11a800d05260de47768ec913350a4e79b859d006b00d402d426d99423e4211fc05900ba0d6a11acf37046a13bc76542359e6e096c10d8871047e0aec2c2421b80c61672108c385131507fe7e78c1883fb0de42c4413f82f220ca03cc07901e500ce019813f03fe233c0fe8fac83ff00cc0ff8234806700cc4e882eb072207fe17d813e806712a42a6803303fe27042e041ff895204fc01986ab19da283413d892906f504fe01986ab0fb206e42d984a919da19e2019c6ab04da0c0c18782930d5609b4181830f0cf2198c35786930cfe14c43e08517056208441d5855d18723e4c09f821b006624640ff8a28861f0dac1948be917da270c13d82eb06f626cc3e6430384da0dac3ec89d117da0baa108c36b070e0dc4438821106060cd42d94303866a1aac3ec833d06760cd46518a8d0f510bae006837f10e10a4e1b585310b661f04108c293042109b6181836b05d508d60dc87b2843709bc3568e890d6a186c357830306e20dac3558235081209b44b2821b07aa28c40e381d51a3e29e2181c53106ea014c181836b0d560c3c1bf829117e23d9c0578825124a213c4e681dd119e3e9423c893a861f014c35587e10a3614d43578bf10bee02bc3b083099ee2213a181c36b0a620f3c1c6837710e22fb43f742dd84fe0faa16dc0b3069109e62da884e84bf20ac3558f92844f104c28e420d8d5614d202ac215048500363bd8055001a06e43b9820d044e107c16d877704b600643ba846f05ba12c41cc840904360f5484a420d83720154006876b0a1e0f443b785551d3602ec3af87610ee61d940ee855d03d617ec2fa8615061a3a2479e820d0eee383c12f876704f608e42518440841b1d84006876b03721dcc02a850f0eca07741e8876f0aaa3a6c05d81eb0bea3cf42fd86150ebe3e4c8128ae908d61d9c794876280ab1dec02a81b90ec21dcc006855d0ef21dec10687750d061d9202ac0550ed508363bc81b90ee60154030876a80ab1de43b081b90ee61d9435584210eda40843af837104f100363b081b90ee601543b383030ef2) (ReplayFast.packedGroup 6 0x940c885ec808f158c0018511008e059c03b8f7c804f012404384af0006009c266808908d6027402d82b100020f5428885ed0ff2063c2cb81670be2073c124806d167d027602d8087038a0ac40018c6b18ca318418282ed024a02a45e840278046009c0108bb901fe2e72043c003099101b6288850f02ba3fe4065405b80b6006403682c305a232aa036c05b00322de415d8b708003000c06c80890092028c04e85110a1e13ac0008c6f190610246608ccb17c63d2c18380a919360f24094833300da1d5a000c00301b2022402480bb0562028c287851307460fc4206800117aa2f845f38221060e095418e8bd9064e190a000c50f0a260e8c00184cd099214440668fcf038604e41108b3f010e000206cc0bb0562028c04e850f0a262de45c08b4d16fa02441838b71009e0e8c05483f116a20c74091829d0c8502ee04e805b8a1e144c02d80190a1e144c1d281428147027405181550176143c44d8821113a317c42540bb800614440518167031e02ec6618b8118e232cc15f8305039902ee025812706ca000c6558c6501220c1c14240a3813a028c00184c9095e1334235850f0176036408988bd0826143c05d88bd000614442648563118a04f4618815d037e06aa09ec54b0a4a144c287888d064620b400184c9095e1334235850506ca0bac2db41138006133423580bb099212bc06c8003099212bc287811300ca3bbc15741138a1e103409c822116410366288850f0a2622e44438827116a1e9c29988bb0d5e1ad47e1861b06ca116c00684df125d02ee00184c10991028e2878003099a11ac28888951136208444e89bb1dde201a048c003011202445b1409d86d6102450c409394a605c48548ef1027901b603282848027000c0368b95171e06445c840038126004c00185110a1e144c0e98167013a2d640ae890d00b50276001806280b70e945be40138a22063c0b3801300b6000c288850f0986122427484e5036a11a2049c09300060064287851319560b0c1d28cc08127000c00c850f0a260afc16883a5195d016e00180190d562e8c2f38a5a802706cc00181e10026006402c805b057e31640cb8c2a80b72d7c0cb8b58802730a40cb8c528007016c0018012810f009415882d9080e0d7c63e8c7f18f6321c1b2808b04d22f5418f80930199000e043809d0562143c1108b190986323c63e8c7f0116000c0da8000810f143c289825d010d02762b1850f0a2604dc37585831e463c5c08980a916c20274051825d052e320a051c50f04422d1c5a78a231905027628880ba80b7158c289805b1e2e028a02dc20700b62d6400681ff1811016e009850f0a220d9c103850f00b608840068253043a1444149809d01b2099406542938a1e144c1b5840f15c1099628b85110a26209c1f3888681b31444065851708d6036452389bb129a1ffa06cc0330d5a195c27284ed0a26208440f87fb064601947ea83d506d202f40da8212813b09946018c1516fa027406c8be280b7144402d8c250177074c05d42078ac6144c526840a813b158c28980a91309016e607856316ce0bfc06f8f7f0525004e28780131ede016a043c139052e2dba009c01300b71aac64540138d56306c1b0850f043a07cc2888563040e03347bf8c4900263f3c04e805b18662e14043844886c32fac1b0800c86cf074c0ae41ff83fe037c7bf8bac86c7143c1108c0f1632037c17f8f7f164507fe288851301be03645d381ff17950bfe17f8bd486c3158c06c80d3170a3c8c04e435f85b231f463f85b918f50bfe5b380d9181d0bbe2238c76850f01dc177828705fd0156287825b00aa3a5a1a4c4a918250c4e256883c83f717342af86d103f50266284855f0bfe173436886030a3e104c2e7902b193e08ec5d28bfb0d36119404c84b701a60d8c18943439df2018c259413f827e331a19fc1dd0519098605f85b4830b145c01986ad1d121abc2fb86ab0b6a3d74811800f04c2055c0c2411b82360bb219ec32507b20edc7e3418983a6062219dc51704c10c66479842b0b690b9611882a122b201dc81c4279811a0c8206ac0d51a6903de11780f7128909364d0824c849f014c1728884829f00340a78018849b09e441241fba0562fec18a823b03b618942ff858b049a093c2f081fb011a047418c43358a9e1b22101ced709c22dea0a7c30f0c12053c16982bd04063352198c8eb11d108364ca83d1115100ce3558539041a146428d866300662c545d7837a811f238c4ae406780ce023a130c06704c10cae0338898864f019c3c4404d80ce0132190c0670b8d0c7e03385708633019c346431380ce185a0b6c06702d90bb60338b428307019c0c142dd80ce3dca14ec0670c4d0a660338f3082eb019c0ba428580ce333a0e5c1cb001909be0da8208845b06e4244422391fe1e14495421986fa22420ebc46f1145066e11a8c1c83270e2416e407f8166108a036c06d032e066c626406d9842064c611403180ce00c2035c50d0aa2077426b84e31d2a17d421b85b4807302bc01c406983ae1f8c5a940678e0a086435780670dde198c235806900d601b403385171fca12bc10c861f00fd086610c860b1fba1bba10cc60b00da01a4035871b17761caa036c06d00ce09bc382406d8de21abc0dc806d0c16088c033860b0d262d2410c86ab1e0e13ac274822d1fba256439f422d80ce2564395406d8d5e)) (q (ReplayFast.packedGroup 6 0x15201fc1350535006e4a78291177a2fb41cb801a802f0a447b38016807b00045db40178522005c5de894f1d7a0bec00dc0ff074d005e01e913d05ea00dc4a78105002e006c00e8057083e00fc01e82fb051205a403c800109920fa435b825880f3090c0858ef6807f107c000803d052200fc03c87c3129e130c08281c514ad01e6000807900ae06a44a74079807a0a441ad835909e613e427e85010f91015e78b894e807f0d6427984f90a0209dc89e403d80f2253c78b803f101e00f201fca8f04e63a9201ec94f007a0004148805706b100f64a78f1704e600044a782910aa600f401f8dc7028e1a2201ec94f01220a4417c82f1007a154c00084fd065a13cc4cc8a5d02ee054a048c07900020a441ac8a8f05f2127c2a981bb041e09642644079929e000402bc10b176d00f628090ff007a0d6202ac333191100c6018839e80773bec0c89160805b1554010c0011d2d002e010800b10c1009e1ae80188017009c005802d1e6e018c121807917160692016c00b004e01540108860804f06e40058027073a4224013800b073a08d489f8216804f22a40168027132e20943b089511a4e2582013c00b007608d41cd802d004e22a42a5805713fa27cc3d189eb0c920c4c2578b5311b9015e005803b046a0e6c01388a90a96015c3ef8aff15b20c4c135892280af015c88b83db049d015e2918053001608d41b58057110a1fac061809480af015c870800c80af1f4c6938a2a807700b4454802115022a244e987b91a4e2842016c021001600ec01687b8807722a40108057012200ec1ed8a8881230084048800a80af00840058057012300b4540405791520084005803b151225cc02b825710b9015e1bc852103e60f4c3248ecd012a02cc2b3864d01822fdc3398401126609040978133065500ee016800a804f00840058a8b160208d41ce839b0fda2b9c02989a30ace2902010c0211045008e2a5850d004d0086011800d004200ec09888a902b21074426403b8042227c006802302b2002c01d88830326065400c403b8016008c0ac84ad085a063c45483990076015c12b81670032018c0bd405780160e642d8819b13fe13cc2098d0306aa02bc13d910d03e100ee02b906c8047008c04888a900160fa405180bb019600ec8a680ee8077002c1cd803a81df2f3403185a281b3076c11d809e8197008c05d8091046222a40068249019602ec006813111520f6c2308969138902ee011889e8147008c44f88a900460fa412480910462003405180bb019727cc2bb80af00ee26b205dc23100160de41ed8ccd1da5028e011800b00760244005800d0a5a08c47698b4b043602661c780188123008c45482491256088c491846111d9008e404800b0372092411880210046006404880631da611ec09f82e50ae609fc4414091801a008400c800b04623b4c03181d704860ec429f82190435008e005913f00460924112800a804700041248e9b01e2091c031843c804306e4450400b91520244453800b0022008456d88a08043229c03e800b914e0084011842112c2229c0108023001600cc357867f0d56178c13d8693225e39aa011c1b90042002c011817f114e1aac0488a8b2046268a010c0210132028c3d88a408147008445380330d5e17dc130809900421ec44d140998042002c45380330d5e1a4c33f86ab0a2e0a0a010c8a70016122c0dc80211259002e45380330d7218943568e890d6a186c357860b0d5607cc28b8091013202ec47f870f11da35fc77d800f1eba0474046831501460b742bd8f0b00160514077869c8177229c01988a515b602ec3568e890d560244032842112c225cc6bf8b5d1eb902ee35785f701222a2c52089a3013b16d40ee80468133000404c8a451d35026604e8098814708e48b0822909be07940f180ef0b8a0ba42ed8175030612e4027845e813b229c01986af0bee098204cc8a70d5602443148972812300041178bb70132229c04880330d5e1a4c33f86ab1152145c14188a4813300044538091115208bc5db802180661abc33f86ab085a1f5c7c9802104bd024e0aa81808123067c45040898002254a043c6630d5e182c81085df045501b620a8159006239940f78537073d016e2568cbe80af08ec2fa85f71d12187c1e08bfa809309fc00c40478d721894357860b22c63bec2f59160807706e40968890804f02640fd40258d56367c4e78644804706e452040219262108458e401380fe19ca002cb2900ca24da000c0011e2e00ec1804003858e0062000c4eb000a00041e680208003000c26481c5000a000c264805b037e008417384af099a11ac00085110ac613ac0128ba10046101c170827b05ee0a540d68f7d002620345278810804b0fb4000402382e6016c00184e509da158c1318ddf06c6082c177402187de0002002c001000a0f0c1f74005800a000c8bd400580b60ac400185110ac6021c25781c5000a2dc45ba8b6b009e0c2c355802102ce2de40d6809101f6046c5aa402180020f54001856316b206ac0364005804e158c2748001094e021c25783d5000613342358047035600140368c22800b008400280488043008c0108025171e03fc5d640058006158c0d5817300b6133416c846b011203ac27484e50fb60ac400083d50a22143c28980570bda163c0098f1b01f6103c0368005185e024c4c0404982e6016c1588c37183e) (ReplayFast.packedGroup 6 0x46e1a9814e80df0564254909f20ce09ec2fd83010c2a0c340378f93034611ac831406180c2033c04387e5010504663c58086800b001445c4113800a0c0a088c005023d043e00281188213001445e4105800a057207fc005127903de0028dc081eb001438a40f1800a1d4a077c0050eb503860028a3a81b700144c940d9800a22c2067c0051189032e002891e8187001449c40c1800a242205fc005129102ae0028a628143001458b409d800a2cd204dc00515f9025e00288f48127001451a408f800a26f2044c00511c1021e0028856810b00144934083800a226a03ec00511a101d6002881280e300144164065800a21aa030c0051081017e002888c808734c4005404188de0062019c00511810096194800a801f03641fb911a800b003c1f88005004a0104428803300a6221c45d838309a62dcc05786af0c9a15b4038833d101a002c0a8855500422192019c041000a22ec007801100321aac01280050082214401986af0bee3dc405783f10a62141c44a8163001602ac0af40418f621f5447340258a6200940908005104d00960028827105e003c1f880530a621ec43fd81d10105003e00281b9004a21940028851001e22ea012c0050372209c01286ab045e04e402188bb101a022445b808710a1009600288ab0f62010445788b3000a22ac41280330d5e17dc405884f0b6a07440aa802500a5010600288ab104a00cc35785f70836213c04985b480732ef40054015802a275a002c04100661abc349867f0d56001401c855d0baa055403a841500bd00e6032804100661abc30585f7000a018403e8039147101f601980cf0d5d01860308019008201d42a684a9219501d601986af00ca01042fb80750b6a215203ac0bf000901962a98055000901860028011008200cc357860b0bee00e4349867f0d56003403085170506019423380b3031228ca032c0330d5e1a4c35580050022010430585f7007219fc0308517050600340aa81af10aa2124818800b00ea0a1c0c580f5003d018602080330d5e182c2fb80050072003400886930c9a19fc3558a370be602cc6c48c730506002c5308075050e0bcc030832e801f00cc35c86251df63c640074061831610a2020c0050312010202fc9db0bc5010635580330d5e19fc41585e304f6097c0aa86930952001420a8640800b010400280330d5e1aac02f8a49011220aa02fc04100661abc2fb805f063220aa02fc089000900b6016800a8083001401986af03aa259201bc3c70015001e34c800a800b10b406585f70d5600cc3568007000a00dc020805f09521d044a3809d11e5017e01b8005000e091401986ad0d56032c349867f0a0e173402f88f711e61c1c46388e90a2e178c7c9828d04f609f414081df01c20be202fc005019600dc2838007048a173402986ab00661ab402085f70cfe023c0608f71128e24841a085e2808309142838ae312162394464890710ba173428b833e806f032c3558a49000e1a4c33f882b0bc609ec17c82e71cd62062002c0070d56032c33f853100c2004400c8005149220ac85685e304f6017c1168514800b004400c8061000e00cc3568e890d56032c33f8005011e01f4020806504f60c0417c8085021600dc17a408f918e026c469400580c2001c01986ad1d121ac435580cb085a001446388c911a61d04061831710490016216850700fa01940058335109e1a0c002407d885a12a446c8903128e1c4c19d88f280cb0ca412286930cfe141c02085cd04f62fa45de836b015e32b447b88f30fa223c2023c10b060101062f190c2800f010400380651029001e2168041019615b432685f7008e0044126807d00a6019424586ab000e0e0c04b4007800e002c3df833d10b9001e75e80a110be09ec003885c80fb014c032884f11d20e0c19e800b1d7a09ec1984047808201943ff804100ca1aac0238825119220c43df80a10015011e216848b0066032c2fb80468083122c01980cb0bee10b4047804100fa026c023c1dd0b6a011c581409b8182232203ec8150083023c03e80190d56032c524804100c21d841c9882f00661ab432b86ab0136002c060897922d6217a060c6ab01810106065808f0aa21aac52485a5084e01f400c864d085a0104005820d0fe22174060c2390181023e213807d00321aac065842d0ffe12b4524896b19da036c047804107a2002a06dc96b00661ab432b86ab00c2026c006896700160e4c8b5895e80fb01f42988791133243fc27f84bf04420f1426481b509e1032e35780328187141c2e68ced038103065f78b5d1f35025e42e86ab11961c2c4908185011d005604b8137048608bc3d880c1002a030c00c80cb05ee1132065c0cb045e00542aa8553036215245219038819708bc12e81a7021e0442061c5550aa6004403b82708183155412a807701ed010e3d8804281770dbc00c40b983420c6a055c3cf0a9a1abc356856d0b9a3a2473f848d1acd0296191889c814728241708018812b05640fa40918016155402a40398b6a3dc40aa803880030004055407980022f6a02bc0010d8101560008e9a803b0004052401b8002159200bc0010a05004620f82911252120c00d8011002e0fa4084880f00a90046008801d129e44f408585ab1ded015612380548023253c03b80b9016e128400d810b020a005c0084055843e0ed471240119dee0fa406d821f0022)))) (q (q (ReplayFast.packedGroup 6 0x866948d230766339a004c005001208d401a80208013001479b8487001100d602f8009806a0014794804709de150c068812f046a0e740c6804d0b461244017804b0926034c24790290b563d1c004404b800a04bc11a839d031a168c093804b04aa097427d85c30aea0c441b282991e5a064413380f280db2c6c002406b9bb633f40a88dd280cf05440a98d2480c301840b8815d00cd01860308d21030234aa034ce6f02ee34d2033c17f1a3501960d78ce880c305cc0b08e5e809b0014117823507363b4c026805f8a7e018c121404d800a08bc76982350736011e031804383420ec2019c193006638da01fc4311fdd00ee00e9158805f00bc8af87f4805f0f84017403788f60012019c1711c6100be1ec87e0805716c40024019890e001200ace6d1cee05d46994005803200fc03880190022001401d8087002a02fc01584ad0b6a17ec30a802f12e202fc077800500da00ca00ac0870076010c00c80050472011c0428521006e071c00a8033099225942b740158032010c043803b008e021401b81c70a4208e40088015000a25c4264810908e612bc20988f90ad5011e00c8011000a12b40ac90250b6a00cc2fd861512e200ba01dc01900220054006804701c204f401d8f66808f01dc1808019002200340218879014204f400a803b80aa15d42d38cb0805f011c0024015805e08c400c8011002a096c11082431ded00be04380cf00e2001401781590b6a17d474480190076010a023c10908e62ff2021c01500c900ee11c8ff101d6020c2908edd07aa0f84003402f802a01c400280190222030404b8085017e003400880370a42013c0c18185005e3b741ea83e107ca001c0758ff10dd203b40ab815b011a06fa01bcd1f01720f541f080eb000d00be36886d90bee182c31285b51ee21b348b18157005e02c408b8278805702fc0028159011d005603480150372006409c8ad102ce04141a140158056006400a80370332001425680430a5e118c019811900762094078806d109d010e00c802b033200dc00284ad0ba2010c01d80d88087018406c403b80320f3c02140378032005403a402d87da04cc016402b837200aa016c025006d00ae00c84b50032005407f8033020a04240b58005005611cc067810f09621af2015c0110033017c00c806b0099006602380f700a6053400c808f01b620942e9863d005600b419283d9076e112a016c02d007501360a68019008e014c07b804d0ba618d441280db007608bc0068c7500f1013602380f700a600640894047835600ea01ec1df009900ee038806500de019c023803d029a006402985510d7e3cf422b861f03ba1e2c03e809b0076032a03ec05300321e2c0a685510ba618d435f8f3d08ae187c0ee807d1e420db43c0803b013901f6050803b0109019e032806f00a600f40a6801901ee024c42780ab0b9a0b6c3688066808f006401e806f00a6011c16d800c808f0194023809280df017c0388065007a053400c806f0bf617d42ff85f70c2a3a2430f80870aa2157c1e8812f00aa01f411c91631df604ac0e3840d0296132203ec1b9000a02fc4dc8f4f051e00cc23587c5021101be0438f7100d702cc006403d80ca00f402f404790f2026a01ec071007a09ec7b3403d84f6006403581b9000a059c00682210166357c01e81f1006617ec20a806f0c2a10ec05f809708d6418c238403d808e00f2033c06701c101ae0aa8105026a113a033d0b700cd0066091801900fa01ac0b28005095200cc256855d0aae032c05f8e3d01860124044897f0212104c28f81c11bf20212044c2e7053e04ca00cc07d00d6059400284ad0246032c05f80190176021200cc00507e212a401984ad0aba001402480f5010a3c843258f3d0032118c0c3852f02fa26740444019800a012479086510c3214840848473026e269c0c7801907c60f94045816c80fb059400284ad0246025a035c165000a12b40918085017e148404b84a900662ebc0848413095a032c04283230aba01f4336806a8247059400284a9024507060ee807c837f02c419041bb86a233c40bd8cee8347068c3bf81611c6a366c1d98e2e8327064c0b4817f1a19064e0c98d12836b06d468381611c5106d60c081731a1103566698d790b4e03520d9ccd71af205a46b941b19b0e38fc06e805d1a1906be69683b31a6506b67158d0d02ee38c2073c5bd01cd025605980948347068c71d41218826048411341ab83aa3d5455641a99a761a9467541a7834e36e46df816919e1069e0d3816102fe33d20d3ccef02e236f20d2cd8701a636c20d1ce41076636720d0c57502fe16120cfc13108c229520cbc02506ad065607c800683270584721419185620aaa00cc2d70031063e16a801883170a9400c4185854600620c1c2a700310606159801882ff0af400c417b857600620bbc2b9003105d6161801882e70b2c00c417185a600620b4c2c50031058e166801882bf0b0400c415d859200620a9c2b7003105461678018828f0e2400c4145856a00620a1c2d1003104f61be8018826f0aa400c400b8792002a099c2f3001504be2aa800a825b0f3c201412987f62472033c3d300cd04961e8896282470624019407d80fa048c019407d895612a403e87b10009048e2a98adb000a12b402a807c80f301e400541218aba29c208fc1b9104d04766d7853f1b750466082811900e1) (q (ReplayFast.packedGroup 6 0x393a001c0031ca205147264003800605ec725400588d602c40a181610009005600a801f803e34a40bd8d36803f050c0b08e70803b0f5c1f088b2802f019c05c400f801e015405a801700ba028a00bc055008a00a400780ad00d202d4046805d0b0a029c01d801704ea3bdc05b810b02020ebc17e83ed1f89005e0078029015a02d4046805500ba161401d80a70046007400b81e70516011400f40b580d20154007802900ba015c0338f95017101a605f80b480cf019c03440bf8052015c75440b99a3a398c0b48e5a816b003c02a802900ba161405a807b081d02d6056805d0146023401dcc3f088a00ea002c11d000902c60dd8004801300244d640ad801205e2055c009037902964ab8004814332ec002409fa27e001204ecd450009026e0048b02813320cc00240978d2e001204ac52b0009024e7658004811f0e74002408d8a820012045c53d000902262968004810f0e6c002408380122192040c00910b901e6004824680e70024434406b80122a6a032c0090f35017e004894a80af14fc002401b87320012009c009137d003e002801900ca14b434b805500ae0e6c029802906d60034012801b001e004c0398fd280af04540024055800a015424380250012001402f805700aa00a4007832300d6014c0bc8ecb06d60d14039c6550c9a17fc33990c5061101ae002800900aa00a40bc8696807f10cc01f405f80ae0154014802500be004e004800510be2204006821702f244fc765805311260dac0098b6c80af00145478055800a01546bc824b00ae35cc0ba86eb19ad015e00280551af2092c6b881451ae501562358d730366057c0a98d770b4e35c2007c047110200a40118009000a003c442913f005214b4216885d00be003409e80551bc2059c3f98849185a37646e6841d0a7e0804102812b00c601ac02b830e80ab001489f805500c61612011c009042d003e004805f10ba14341f8805300e6003c03c83cb008e008c4f44079801201cc00783f100a6217403c8523047613dc2c48047095a024448c4079837227b425684a911b606244f7400f80e6017c004885d0a1a20dc094800f0372221c2548de10312222a039c00d001221741f8805300e6271c3ce4073801a00141b5852d1d96026202fc0730ec201e4041800900e6017c03c808110ba395411c895c810300243b0885d02620fc4029836b16da020433d40798ec2017c03983f100a60e1404281fd00f204ac202867b0c4a002442f916312bd02168a4806e80bf08cc03983f100a61d840fe80090ec20fc4029885f13160e143ce401b8ec20024039801b04660fc402981fd042202bc42f898b16da049433980770c9a418402f401b80e61d8400d838501070de44c5401b80121d84057807307e2014c00d83d9024a0ffc42e867b02620206312916312b9006e03281f30ec202bc03983f100a601dc00d8079010200241f8805307b60ffc339864d18da2174156895c810301f411c813116da363c33a80c901cd01f6004885e80f300242c48db50262217a00dc12f020e006a03bc12f0202006a039c825000a01942969073103e01cc3b0814700de018c2c28005037211ac4138049008220a40ce8075905606e441384a910420c8c2a580550ff62064625823916fe0202039c00500ca01bc29680050ec2051c01481b9104e2064024823900e614fc27f8e5480e7001401485411cae398c7a580d480e312b43e5406f8012206a032c009042e00a202fc3ed00150146410889502b2201a014c029001900ce081801a8063377402f8cd2805332040188d0d005201445d581b1035a3774669803300bf001429d844500390146004800500a236c40188d0d1efe03340688d6d015a038c71f805f073204ea02fc0050a5a32040f48017005200c478181ad088a0a82028c0290062343407280df0f1e38fc6b68073004d00a600280311a1a00a402840318062017c0d28f231ad9017e78b80311efe02a40864031800a018c02d839d0061016e004813a80a30024028805f1b6204ec02d80d11755017e02880df0f1e17bc6b6405b800a00c41ce8c810bde01743c78db1020e3b4a018c0051c7e0d3c0188d6d0bde361c06e8f231a1900c607180d71a1a03146c3402da1120012012c1b9105e22ec0068025111e02cc02d803110b23dc42fe802d0c6a01240a380a5068d00b60028859004a223c059839d005a04bc1e88c4e806300c444e402580220092018c88f00a60942016c0550012001442c81dd10da27e40f585f50c0217ec30a8815113a14a4421852d0a8211ac6a78bfd1186118c45f402580120014012813f08d60e6411f889d027a1674216805b00aa21640b389f919fe181c0bb8dd6804b0014459805b004a00c41e7812f179a2164016881503ba230c4dc815d1a9d016e00284ad095220546ab88c2806300244368859189e1e2c22b80af02aa02d44fc4025801221b4098889d0a1a04b409780250062223c002804900aa205442c8095137222fc0ce88c2806300240028031073204fc1aa8d0308d609ec0578f9f00aa2052018c00511661c0c5e688590f0e20544fc81dd00b612b40f5809f223e0f3c2fd82370c421a54016861521de230c7c981c9082a00c4735804103f100e602c805d00710136002823b17f61b6431284870d65012e0cd8004808f06e44434035801a20ec6e48892804306a4010817f00c9) (ReplayFast.packedGroup 5 0x5603b8006800b004c00b823f07e200140c68014800b08fc044808d07e2065c057800f000a0fe41f6801e802f0fc403183ed0076005c00ac01507b2009201dc02500ae0dac01883f107da04ac3db800916fe2782004c00701f203f407d80088007006c207400180062dfc00080570095000e0068b7f0006016c01d81b902ce015c09e805100b2038c072816302ea35846e88da9008a30fa02ccb7f000600ec02d81b9027a0144257816700b20eb4033405b80322dfa01dcb7f003200ec00181b902ce2dfc02b87ff103221440ac8dd7026e212a01dc0030372059c5bf8057007608e404d80651bad00ee2578059092a015c01d40598032018a001c18916fe006402d84b110562dfc02b846b0a9601a40068059000606e40b388b7102210ac0908cf901c6373a034c4b11056016403983dd10a901662588d6b00e5000e02b80590005016e5bf84b100b5019e67b845919f5016e02d82331056015c00c8073001a06e445b885500c60f7441581670856031c20e4065826e01f2030c55d06720cdc13681ec80bf07cc009405d8f6e15a2000c08b0001015e02b800080b7081400040558112004a022c05d00f616742c2817b0ae900d604e801d002900c601b8ea880170b8c005402d80aa00b40bf817119a900b666c81611ae9009e0bf81691a65008e01080311cf605a47364017832a065a009c0230001002e00080a300ae018400b40018026002c016808f0372029401382a10002033401a400183ee132425f8013001600b4047806d00c6090c0dc8089038a00041044027805a002c0478063004d00d600981b704dd002e036800a80530f7c1f288928017004c04480a1005a0e840318029085a016c1f6802719a60d3401a80a9001500d6016842d004e334c0e540298372004c04480a1004a0fb40148035112a0f6c45540359c6a04dc44a4029912e2ca40358b37033e1fda009c0d10025002e01481b5021a002c17b81a2806300840b081711cd239d41d98da2802700c40168045010e014c033803500d201f4040806f00263b14006401380ca017c2b3801280d300c40228067006a00b4043805306d6003409884010ce61934034881710723f4c41b4069805a0dac0068131080219c47448bfb0049019e018804500ce00d60168087110a2094029803480cf00b40228087004a0f6c03e800d1072220410a8820808b019c03c802901560112033cb770059011670f81611a0900c6016808f0062179c2e54031805201e4016800d0486023c0558d050d4e05c40b98e2700623872016c02d05bd00ee022803b028605ec68a40459a2e39440ba8e54807734640b08e528007000c7298e550302))) (q (q (ReplayFast.packedGroup 4 0x1c02b8015103e206401b811f1052012428f800114d604ac2078053002e000c40f80250a96001c23580710ff5001e00181b9002a207c41380250092208405d852100220024790864b1d12131425780070ad50046001881f104200942908015017601bc0dc882700921fec256844b002204bc414897100e9005e001881f002a20947f5802510c6024200ac1b90006243c0378827004a00544148001002e023c04f8817047a013200bc003004a208440f88250c92003200ac00300de00942a58821012a25c40158053104a20ac1b5800d07b60d22008c4130082000409b84390bd2116a004c003103e0f440484007810a0092002c20309b2136c63440038022004c0028009000600541f68089011a00e400340158012000c00283ed00ae00540cb4009800a002402b8045032d00260098089013202340a08008800b004c0448063003a001404c8016800b00140318057142600d2002c0050036284c2044005800a224a00ec00507aa027400e8892802f063400b80271cda05c469440179cf634ec0b08e74800b0014031805700160d4c0218017034e00ec1f8801f005a008401982fc80430634011802101be00ba01dc00500c6015c00b800b06a600ec054814e80770d4c7c3401f800a015c00b8039003e001e00380a90236002a00fc3f107d9) (ReplayFast.packedGroup 3 0x140408007109221e46f0814880130014001888e800b000c003800d00aa004c059800b000a1574029809f008201247c886850c6a0024270834680170dac0498146800b001c00680b300260154012805f0022024c1b58005007e0034059800f0032024c1b58025012e000428f841308a201fc002868b0da2116c22e805d0ad6013c1828029002a09ec21b800b22123c8c6b14015846605bc03f85bb01663fbc1a58f0503b23d441098299017a03a2008c0b30002147c20980410092051c79386510c2a186c21f845b08ba056c0c5803d06950026024834700c20d2a003c003000e005440f81470ec1001e001806f004a)) (q (ReplayFast.packedGroup 2 0x1c000814701660024048800b03ba3dc41a585fb0bfa157430a8635068e13743e78440801700044294009800e02cc0a380011ade214a002c0011169000e00188888003009400280070a3e000400481b9001a02cc005856b0da217dc7b88850801706e4041823910a100260018047000b000c00480010a3e) (ReplayFast.packedGroup 0 0x80191d5100060dc80310002000c00680050092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23342 : (runProg 6 (evenMask 217) (s23342,get4 s23342 0) p23342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h87 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s23342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5060 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1368,(R Z5487 u127 127),Z1368,Z1368⟩,⟨(R Z2477 u64 64),Z6272,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3572,(R Z7648 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1732,(R Z5617 u107 107),Z1732,Z1732⟩,⟨(R u120 Z2703 120),(R (R Z6552 u28 28) u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3778⟩,⟨⟨(R u78 Z684 78),Z5240,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5790 u107 107),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z6808 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z1041,(R (R Z5354 u90 90) u107 107),Z1041,Z1041⟩,⟨Z2253,Z6018,Z2253,Z2253⟩,⟨Z3325,Z7211,Z3325,Z3325⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5526 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z6354,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R (R Z7736 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5166 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1762,Z5645,Z1762,Z1762⟩,⟨(R Z2766 u118 118),(R Z6604 u99 99),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5276 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6861,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z1101 u30 30),(R Z5390 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6084 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3380,(R Z7379 u99 99),Z3380,Z3380⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5100 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1574 u23 23),(R Z5560 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2585,(R Z6424 u99 99),Z2585,Z2585⟩,⟨Z3668,(R (R Z7760 u28 28) u104 104),Z3668,Z3668⟩⟩,⟨⟨Z500,(R (R Z5188 u20 20) u84 84),Z500,Z500⟩,⟨Z1826,Z5685,Z1826,Z1826⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z6674 u104 104),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z3874⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2154,Z5922,Z2154,Z2154⟩,⟨(R Z3118 u128 128),Z6978,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4505⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5419 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2332,Z6162,Z2332,Z2332⟩,⟨Z3445,Z7483,Z3445,Z3445⟩,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5119 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1655 u128 128),(R (R Z5583 u93 93) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2660 u99 99),Z6498,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3733,(R Z7808 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z559,Z5220,Z559,Z559⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5759 u107 107),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u57 Z2947 57),(R Z6759 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z897,(R (R Z5332 u90 90) u93 93),Z897,Z897⟩,⟨Z2198,Z5984,Z2198,Z2198⟩,⟨(R u126 Z3199 126),(R Z7088 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2413,(R Z6214 u104 104),Z2413,Z2413⟩,⟨Z3525,Z7563,Z3525,Z3525⟩,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5065 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1388,(R Z5498 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6294,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3589,(R Z7678 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5152 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1741,Z5625,Z1741,Z1741⟩,⟨(R Z2716 u84 84),(R Z6560 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3784⟩,⟨⟨(R u78 Z692 78),Z5245,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u7 Z1987 7),(R Z5798 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6841 u28 28) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u87 Z1053 87),(R (R Z5362 u90 90) u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2257,Z6028,Z2257,Z2257⟩,⟨Z3337,(R Z7253 u28 28),Z3337,Z3337⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1471 u30 30),(R (R Z5542 u93 93) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2551 121),(R Z6374 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,(R (R Z7741 u28 28) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1773,(R Z5663 u107 107),Z1773,Z1773⟩,⟨(R u62 Z2777 62),(R Z6632 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3840⟩,⟨⟨(R u7 Z725 7),(R (R Z5284 u107 107) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z6866 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1119,(R (R Z5396 u90 90) u127 127),Z1119,Z1119⟩,⟨(R Z2294 u76 76),Z6104,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3386,(R Z7404 u99 99),Z3386,Z3386⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1606,(R (R Z5565 u93 93) u127 127),Z1606,Z1606⟩,⟨(R Z2607 u118 118),Z6442,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3696,(R Z7765 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z519,(R Z5195 u90 90),Z519,Z519⟩,⟨Z1830,(R Z5692 u127 127),Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6688 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z3878⟩,⟨⟨(R u65 Z843 65),(R Z5312 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨Z3124,(R Z7018 u99 99),Z3124,Z3124⟩,(R Z4591 u107 107)⟩,⟨⟨Z1196,(R Z5426 u93 93),Z1196,Z1196⟩,⟨(R Z2344 u110 110),Z6176,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,(R Z7522 u28 28),Z3470,Z3470⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5123 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),Z6512,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3739,(R Z7821 u99 99),Z3739,Z3739⟩⟩,⟨⟨(R Z571 u28 28),(R Z5225 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1885,Z5766,Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R Z6774 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5338 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2212,(R Z5992 u28 28),Z2212,Z2212⟩,⟨(R Z3232 u64 64),Z7114,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5464 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6224,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3545,(R Z7589 u28 28),Z3545,Z3545⟩,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5069 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1392,(R Z5513 u93 93),Z1392,Z1392⟩,⟨Z2507,Z6316,Z2507,Z2507⟩,⟨Z3595,(R Z7688 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u102 Z1749 102),Z5632,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2732,(R Z6568 u28 28),Z2732,Z2732⟩,Z3801⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5250,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u7 Z1995 7),(R (R Z5806 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4223⟩,⟨⟨Z1077,(R Z5376 u90 90),Z1077,Z1077⟩,⟨Z2261,Z6054,Z2261,Z2261⟩,⟨Z3352,Z7303,Z3352,Z3352⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5546 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2572,Z6390,Z2572,Z2572⟩,⟨Z3642,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z443,(R (R Z5176 u20 20) u84 84),Z443,Z443⟩,⟨Z1818,(R Z5671 u127 127),Z1818,Z1818⟩,⟨Z2836,(R Z6640 u99 99),Z2836,Z2836⟩,Z3860⟩,⟨⟨Z777,Z5288,Z777,Z777⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6874 u104 104),Z3071,Z3071⟩,(R Z4375 u93 93)⟩,⟨⟨(R Z1128 u118 118),(R (R Z5402 u90 90) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2308,Z6124,Z2308,Z2308⟩,⟨Z3417,(R (R Z7448 u28 28) u104 104),Z3417,Z3417⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5109 u20 20) u84 84) u93 93),Z141,Z141⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5570 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,⟨Z3712,(R (R Z7777 u99 99) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5206 u90 90),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1836,(R Z5701 u127 127),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩,⟨⟨(R u65 Z856 65),(R Z5319 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2171,Z5966,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4643⟩,⟨⟨(R u87 Z1210 87),Z5431,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u62 Z2354 62),Z6190,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,(R Z7539 u99 99),Z3491,Z3491⟩,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5608 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z6522,Z2674,Z2674⟩,⟨Z3758,(R Z7827 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R Z623 u14 14),(R Z5230 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u102 Z1903 102),(R Z5773 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2955 121),(R Z6788 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z5343 u90 90) u107 107),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2245,(R Z6002 u99 99),Z2245,Z2245⟩,⟨Z3317,(R Z7147 u104 104),Z3317,Z3317⟩,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5471,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3550,(R Z7593 u28 28),Z3550,Z3550⟩,(R Z4885 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5519 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),Z6340,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7728,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1754,(R Z5637 u127 127),Z1754,Z1754⟩,⟨Z2741,(R Z6584 u104 104),Z2741,Z2741⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R Z5268 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5821,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z6852,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4255 u90 90)⟩,⟨⟨Z1083,(R (R Z5383 u90 90) u107 107),Z1083,Z1083⟩,⟨Z2280,(R Z6062 u28 28),Z2280,Z2280⟩,⟨Z3359,Z7349,Z3359,Z3359⟩,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1557,(R (R Z5555 u93 93) u107 107),Z1557,Z1557⟩,⟨Z2581,Z6404,Z2581,Z2581⟩,⟨Z3649,(R (R Z7753 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5181 u20 20) u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1822,(R Z5676 u107 107),Z1822,Z1822⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6652 u99 99),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3864⟩,⟨⟨(R u78 Z800 78),Z5296,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z2143,Z5858,Z2143,Z2143⟩,⟨(R (R Z3097 u28 28) u64 64),Z6880,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5413 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3428,(R (R Z7469 u99 99) u104 104),Z3428,Z3428⟩,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1643,(R Z5577 u93 93),Z1643,Z1643⟩,⟨Z2632,(R Z6474 u104 104),Z2632,Z2632⟩,⟨Z3718,Z7791,Z3718,Z3718⟩⟩,⟨⟨Z551,Z5210,Z551,Z551⟩,⟨Z1858,(R Z5753 u107 107),Z1858,Z1858⟩,⟨(R u57 Z2943 57),Z6746,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩,⟨⟨Z882,(R (R Z5327 u90 90) u93 93),Z882,Z882⟩,⟨(R Z2187 u110 110),Z5974,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 Z3182 62),(R Z7072 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4715⟩,⟨⟨Z1235,Z5439,Z1235,Z1235⟩,⟨Z2404,Z6198,Z2404,Z2404⟩,⟨Z3503,(R Z7557 u104 104),Z3503,Z3503⟩,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5133 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1704 65),Z5612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2695,(R Z6536 u28 28),Z2695,Z2695⟩,⟨Z3763,(R Z7845 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u78 Z679 78),Z5235,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5781,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2959 121),Z6797,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4161 u20 20) u84 84)⟩,⟨⟨Z958,(R Z5347 u90 90),Z958,Z958⟩,⟨Z2249,(R Z6010 u104 104),Z2249,Z2249⟩,⟨Z3321,(R Z7165 u104 104),Z3321,Z3321⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1359,(R Z5479 u107 107),Z1359,Z1359⟩,⟨Z2463,(R Z6256 u28 28),Z2463,Z2463⟩,⟨Z3566,Z7601,Z3566,Z3566⟩,(R (R Z4903 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5061 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R Z2478 u64 64),(R Z6276 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5149 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1734 u38 38),(R Z5618 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2704 120),(R Z6554 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3780⟩,⟨⟨(R u78 Z686 78),Z5241,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u7 Z1981 7),(R Z5794 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6825,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4185 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z1044 u23 23),(R Z5355 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2254,Z6020,Z2254,Z2254⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1461,(R Z5528 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7737 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5167 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1767,(R Z5646 u127 127),Z1767,Z1767⟩,⟨(R Z2767 u118 118),(R Z6612 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3835⟩,⟨⟨(R u7 Z720 7),(R Z5277 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2086 57),(R Z5831 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z6863 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z5391 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6094,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3382,(R Z7381 u99 99),Z3382,Z3382⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1579 u23 23),(R Z5561 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2586,Z6428,Z2586,Z2586⟩,⟨Z3689,(R (R Z7761 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z503,(R (R (R Z5189 u20 20) u84 84) u127 127),Z503,Z503⟩,⟨Z1827,(R Z5686 u127 127),Z1827,Z1827⟩,⟨(R u120 Z2911 120),(R Z6678 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3875⟩,⟨⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2157,Z5930,Z2157,Z2157⟩,⟨(R Z3119 u128 128),Z6988,(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4507⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5421 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2336,Z6164,Z2336,Z2336⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5120 u20 20) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1656 u128 128),(R (R Z5586 u93 93) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2662 u99 99),Z6500,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3735,(R Z7810 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z561,(R Z5221 u127 127),Z561,Z561⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5760 u107 107) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u57 Z2948 57),Z6762,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z909,(R (R Z5333 u90 90) u93 93),Z909,Z909⟩,⟨Z2202,Z5986,Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z7093,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u57 Z1253 57),Z5448,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2418,Z6218,Z2418,Z2418⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5066 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1389,(R Z5502 u127 127),Z1389,Z1389⟩,⟨(R (R Z2503 u110 110) u128 128),Z6304,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5153 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1743 102),Z5626,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2719,(R Z6562 u28 28),Z2719,Z2719⟩,Z3786⟩,⟨⟨(R u78 Z695 78),(R Z5246 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u7 Z1990 7),(R Z5800 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4213⟩,⟨⟨Z1056,(R (R Z5373 u90 90) u107 107),Z1056,Z1056⟩,⟨Z2258,Z6036,Z2258,Z2258⟩,⟨Z3339,(R Z7255 u28 28),Z3339,Z3339⟩,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1472 u30 30),(R Z5543 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2556,(R Z6382 u104 104),Z2556,Z2556⟩,⟨Z3633,(R (R Z7743 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5172 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1787,Z5665,Z1787,Z1787⟩,⟨(R u62 Z2781 62),(R (R Z6634 u99 99) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩,⟨⟨Z758,Z5285,Z758,Z758⟩,⟨(R u121 Z2117 121),Z5839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R Z6867 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R Z1124 u118 118),(R Z5397 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩,(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1614,(R Z5566 u93 93),Z1614,Z1614⟩,⟨(R Z2608 u118 118),Z6448,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3707,(R Z7769 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5198 u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6690,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z3879⟩,⟨⟨(R u65 Z845 65),(R Z5314 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2162,Z5960,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7031,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R Z5427 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2345 u110 110),Z6178,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5125 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),Z5594,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R Z6514 u104 104),Z2666,Z2666⟩,⟨Z3741,(R (R Z7823 u99 99) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z599,(R (R Z5226 u93 93) u107 107),Z599,Z599⟩,⟨(R Z1893 u38 38),(R Z5767 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),Z6777,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7128 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5465,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6226,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3546,(R (R Z7590 u28 28) u99 99),Z3546,Z3546⟩,(R Z4876 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5071 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1393,(R Z5515 u93 93),Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R Z6332 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z387,(R (R (R Z5158 u20 20) u84 84) u107 107),Z387,Z387⟩,⟨(R u102 Z1750 102),Z5633,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2735,Z6572,Z2735,Z2735⟩,Z3803⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5253,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u7 Z1996 7),(R Z5809 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4237⟩,⟨⟨Z1079,(R Z5380 u90 90),Z1079,Z1079⟩,⟨Z2262,Z6056,Z2262,Z2262⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5089 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1553,(R Z5547 u93 93),Z1553,Z1553⟩,⟨Z2573,Z6394,Z2573,Z2573⟩,⟨Z3644,(R (R Z7750 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z456,(R (R (R Z5177 u20 20) u84 84) u127 127),Z456,Z456⟩,⟨Z1819,(R Z5672 u107 107),Z1819,Z1819⟩,⟨Z2837,(R Z6642 u99 99),Z2837,Z2837⟩,Z3861⟩,⟨⟨(R Z779 u14 14),Z5290,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z2131 u107 107),Z5848,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3092 u64 64),(R Z6875 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5406 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2310,(R Z6130 u28 28),Z2310,Z2310⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1637,(R (R Z5571 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2619,(R Z6466 u99 99),Z2619,Z2619⟩,⟨Z3713,(R Z7778 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z547,(R (R Z5207 u90 90) u127 127),Z547,Z547⟩,⟨Z1837,Z5703,Z1837,Z1837⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩,⟨⟨Z859,(R Z5320 u90 90),Z859,Z859⟩,⟨Z2177,Z5968,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7048 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4665⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),Z5435,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u62 Z2360 62),Z6192,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,(R Z7541 u104 104),Z3498,Z3498⟩,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5130 u20 20) u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6524,Z2680,Z2680⟩,⟨Z3759,(R Z7829 u99 99),Z3759,Z3759⟩⟩,⟨⟨Z625,(R Z5231 u93 93),Z625,Z625⟩,⟨(R u102 Z1905 102),Z5775,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2956 121),Z6789,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4149 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5344 u90 90),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2246,(R Z6004 u99 99),Z2246,Z2246⟩,⟨Z3318,(R (R Z7153 u99 99) u104 104),Z3318,Z3318⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1341,(R Z5473 u107 107),Z1341,Z1341⟩,⟨Z2455,Z6244,Z2455,Z2455⟩,⟨Z3551,(R Z7594 u28 28),Z3551,Z3551⟩,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5522 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2538 121),Z6342,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7729,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u102 Z1755 102),Z5638,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2744,Z6586,Z2744,Z2744⟩,Z3824⟩,⟨⟨(R u7 Z713 7),Z5269,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5822 u127 127),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),(R Z6856 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z1088,(R (R Z5384 u90 90) u107 107),Z1088,Z1088⟩,⟨Z2282,Z6068,Z2282,Z2282⟩,⟨Z3372,(R (R Z7355 u28 28) u99 99),Z3372,Z3372⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5095 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1560,(R (R Z5557 u93 93) u107 107),Z1560,Z1560⟩,⟨Z2582,(R Z6410 u28 28),Z2582,Z2582⟩,⟨Z3651,(R (R Z7754 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1823,(R Z5678 u107 107),Z1823,Z1823⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6656 u104 104),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3866⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5297 u127 127),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z2147,(R Z5868 u127 127),Z2147,Z2147⟩,⟨Z3105,Z6881,Z3105,Z3105⟩,(R Z4407 u93 93)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5414 u90 90) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2319,(R Z6144 u99 99),Z2319,Z2319⟩,⟨Z3433,(R Z7470 u99 99),Z3433,Z3433⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5115 u20 20) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1646,(R Z5579 u93 93),Z1646,Z1646⟩,⟨Z2634,(R Z6476 u104 104),Z2634,Z2634⟩,⟨Z3719,(R (R Z7798 u99 99) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z553,Z5212,Z553,Z553⟩,⟨Z1859,(R Z5754 u107 107),Z1859,Z1859⟩,⟨(R u57 Z2944 57),Z6750,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨Z884,(R (R Z5328 u90 90) u93 93),Z884,Z884⟩,⟨(R Z2188 u110 110),Z5976,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3189 62),(R Z7077 u104 104),(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R Z4729 u127 127)⟩,⟨⟨(R u57 Z1239 57),Z5444,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z6200,Z2407,Z2407⟩,⟨Z3505,(R Z7559 u104 104),Z3505,Z3505⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5134 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1712,Z5613,Z1712,Z1712⟩,⟨(R u120 Z2697 120),(R Z6538 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3764,(R Z7846 u104 104),Z3764,Z3764⟩⟩,⟨⟨(R u78 Z680 78),Z5237,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5784,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2960 121),(R Z6799 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5348 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2250,(R Z6012 u104 104),Z2250,Z2250⟩,⟨Z3322,(R Z7192 u28 28),Z3322,Z3322⟩,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5480 u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2467,Z6260,Z2467,Z2467⟩,⟨Z3568,Z7627,Z3568,Z3568⟩,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5063 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨(R Z2480 u64 64),Z6284,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5150 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1735 u38 38),(R Z5619 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2706,(R Z6556 u28 28),Z2706,Z2706⟩,Z3782⟩,⟨⟨(R u78 Z689 78),Z5242,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u7 Z1984 7),(R Z5796 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2965,(R Z6839 u28 28),Z2965,Z2965⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z1046 u23 23),(R Z5356 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2255,Z6022,Z2255,Z2255⟩,⟨Z3328,(R Z7248 u28 28),Z3328,Z3328⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1469 u30 30),(R Z5530 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7738 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5168 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨(R Z2769 u118 118),Z6620,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3837⟩,⟨⟨(R u7 Z722 7),(R Z5278 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2089 57),Z5833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z6864 u99 99) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1108,(R Z5392 u90 90),Z1108,Z1108⟩,⟨(R (R Z2292 u76 76) u107 107),Z6100,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3384,(R Z7388 u104 104),Z3384,Z3384⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1584 87),(R Z5562 u93 93),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2589,(R Z6432 u104 104),Z2589,Z2589⟩,⟨Z3690,(R Z7763 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z514,(R (R (R Z5192 u20 20) u84 84) u127 127),Z514,Z514⟩,⟨Z1828,Z5687,Z1828,Z1828⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6680 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z3876⟩,⟨⟨(R u1 Z828 1),Z5308,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2159,Z5942,Z2159,Z2159⟩,⟨(R Z3120 u128 128),(R Z6992 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4555 u107 107)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5423 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨Z3447,Z7508,Z3447,Z3447⟩,(R Z4841 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5121 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1658 u128 128),Z5588,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2663 u99 99),(R Z6506 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3737,Z7812,Z3737,Z3737⟩⟩,⟨⟨Z564,(R Z5222 u93 93),Z564,Z564⟩,⟨(R (R Z1869 u99 99) u104 104),Z5761,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u121 Z2949 121),(R Z6769 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4019 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2207,Z5988,Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z7097 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R u57 Z1254 57),Z5452,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2420,Z6220,Z2420,Z2420⟩,⟨Z3530,(R Z7578 u28 28),Z3530,Z3530⟩,(R (R Z4872 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5067 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1390,(R Z5508 u127 127),Z1390,Z1390⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6308,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3593,Z7683,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5155 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u102 Z1744 102),Z5630,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2722,(R Z6564 u28 28),Z2722,Z2722⟩,Z3787⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5248,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u7 Z1992 7),(R (R Z5801 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5374 u90 90),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨Z3341,(R Z7285 u104 104),Z3341,Z3341⟩,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1541 126),(R Z5544 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6384 u104 104),Z2560,Z2560⟩,⟨Z3635,(R Z7744 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5173 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1788,Z5666,Z1788,Z1788⟩,⟨(R u62 Z2790 62),(R (R Z6636 u99 99) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩,⟨⟨Z768,Z5286,Z768,Z768⟩,⟨(R u121 Z2119 121),Z5841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6869 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z1126 u118 118),(R Z5398 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2299,Z6114,Z2299,Z2299⟩,⟨Z3390,Z7430,Z3390,Z3390⟩,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5567 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6450,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,(R Z7771 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5199 u90 90) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1833,(R Z5697 u127 127),Z1833,Z1833⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6692,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R Z5315 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2164,Z5962,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7032,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4627⟩,⟨⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R Z5429 u93 93),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R Z2346 u110 110),Z6184,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,(R Z7534 u104 104),Z3472,Z3472⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1668 1),Z5596,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,(R Z6516 u104 104),Z2668,Z2668⟩,⟨Z3752,(R (R Z7824 u99 99) u104 104),Z3752,Z3752⟩⟩,⟨⟨(R Z620 u14 14),(R Z5227 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1894 u38 38),Z5768,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2953 121),(R Z6783 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5340 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨(R Z3234 u64 64),(R (R Z7132 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5467,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6232,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3547,(R Z7591 u28 28),Z3547,Z3547⟩,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1427,(R Z5516 u93 93),Z1427,Z1427⟩,⟨(R u57 Z2512 57),Z6334,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7701,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1751 102),Z5634,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2738,(R Z6576 u99 99),Z2738,Z2738⟩,Z3805⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5256,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u7 Z1997 7),(R (R Z5810 u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6849 u99 99),Z3018,Z3018⟩,Z4245⟩,⟨⟨Z1080,(R (R Z5381 u90 90) u127 127),Z1080,Z1080⟩,⟨Z2264,Z6058,Z2264,Z2264⟩,⟨Z3355,(R Z7325 u99 99),Z3355,Z3355⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5090 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1554,(R Z5549 u93 93),Z1554,Z1554⟩,⟨Z2576,Z6400,Z2576,Z2576⟩,⟨Z3645,(R (R Z7751 u28 28) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5178 u20 20) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1820,(R Z5673 u107 107),Z1820,Z1820⟩,⟨Z2839,(R Z6644 u99 99),Z2839,Z2839⟩,Z3862⟩,⟨⟨(R Z780 u14 14),(R Z5291 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2136,(R Z5852 u127 127),Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6876 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5410 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2313,(R Z6132 u28 28),Z2313,Z2313⟩,⟨Z3425,(R Z7456 u104 104),Z3425,Z3425⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5111 u20 20) u84 84) u93 93),Z163,Z163⟩,⟨Z1638,(R Z5572 u93 93),Z1638,Z1638⟩,⟨Z2620,(R Z6468 u99 99),Z2620,Z2620⟩,⟨Z3715,(R Z7787 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z548,(R Z5208 u93 93),Z548,Z548⟩,⟨Z1839,(R Z5704 u127 127),Z1839,Z1839⟩,⟨(R u57 Z2941 57),(R Z6741 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩,⟨⟨Z864,(R Z5325 u90 90),Z864,Z864⟩,⟨(R Z2183 u110 110),Z5970,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7051,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4687⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),Z5437,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3500,(R (R Z7547 u99 99) u104 104),Z3500,Z3500⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z5131 u20 20) u84 84),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2693 120),Z6532,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3760,(R Z7830 u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u78 Z632 78),(R Z5233 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5777,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2957 121),Z6791,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z943 u23 23),(R Z5345 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3319,(R Z7156 u99 99),Z3319,Z3319⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1352,(R Z5474 u107 107),Z1352,Z1352⟩,⟨Z2458,Z6248,Z2458,Z2458⟩,⟨Z3563,(R Z7595 u28 28),Z3563,Z3563⟩,(R (R Z4888 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5523 u93 93) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6348,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z7733 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u102 Z1756 102),Z5639,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2745,Z6592,Z2745,Z2745⟩,Z3825⟩,⟨⟨(R u7 Z714 7),Z5270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z2055 u56 56),Z5824,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6858 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z1089,(R (R Z5388 u90 90) u107 107),Z1089,Z1089⟩,⟨Z2285,Z6070,Z2285,Z2285⟩,⟨Z3373,(R (R Z7357 u28 28) u104 104),Z3373,Z3373⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5096 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1563,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1563,Z1563⟩,⟨Z2583,(R Z6412 u28 28),Z2583,Z2583⟩,⟨Z3656,(R Z7755 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z493,(R (R Z5185 u20 20) u84 84),Z493,Z493⟩,⟨Z1824,(R (R Z5679 u107 107) u127 127),Z1824,Z1824⟩,⟨(R u120 Z2852 120),Z6664,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3868⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2149,(R Z5871 u127 127),Z2149,Z2149⟩,⟨Z3106,Z6955,Z3106,Z3106⟩,(R Z4415 u93 93)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5417 u90 90) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2320,Z6148,Z2320,Z2320⟩,⟨Z3434,(R Z7472 u99 99),Z3434,Z3434⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5117 u20 20) u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1649,(R (R Z5580 u93 93) u127 127),Z1649,Z1649⟩,⟨Z2635,Z6484,Z2635,Z2635⟩,⟨Z3722,(R Z7799 u99 99),Z3722,Z3722⟩⟩,⟨⟨Z555,Z5214,Z555,Z555⟩,⟨Z1860,(R Z5755 u107 107),Z1860,Z1860⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z5330 u90 90) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2194,Z5980,Z2194,Z2194⟩,⟨(R u62 Z3191 62),Z7080,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4731 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5445 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2409,(R Z6208 u99 99),Z2409,Z2409⟩,⟨Z3519,Z7561,Z3519,Z3519⟩,(R (R Z4867 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5136 u20 20) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1720,Z5615,Z1720,Z1720⟩,⟨(R u120 Z2698 120),(R (R Z6542 u28 28) u99 99),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3775⟩,⟨⟨(R u78 Z681 78),(R Z5238 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5788 u127 127),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6801 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z5350 u90 90),Z1023,Z1023⟩,⟨Z2251,Z6014,Z2251,Z2251⟩,⟨Z3323,(R Z7197 u104 104),Z3323,Z3323⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R Z1364 u28 28),Z5481,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,⟨Z3569,Z7639,Z3569,Z3569⟩,(R (R Z5058 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1375,(R Z5493 u127 127),Z1375,Z1375⟩,⟨Z2487,Z6292,Z2487,Z2487⟩,⟨Z3579,(R Z7669 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5151 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u102 Z1739 102),(R Z5623 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2709 120),(R Z6558 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3783⟩,⟨⟨(R u78 Z690 78),Z5243,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u7 Z1986 7),(R Z5797 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4197 u93 93)⟩,⟨⟨(R Z1049 u23 23),(R Z5361 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2256,Z6024,Z2256,Z2256⟩,⟨Z3333,(R (R Z7252 u28 28) u104 104),Z3333,Z3333⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1470 u30 30),(R (R Z5531 u93 93) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2550 121),Z6368,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7739 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5170 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1770,(R Z5652 u127 127),Z1770,Z1770⟩,⟨(R Z2770 u118 118),Z6628,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3839⟩,⟨⟨(R u7 Z723 7),(R Z5283 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),(R Z5837 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z6865 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1114,(R Z5395 u90 90),Z1114,Z1114⟩,⟨(R (R Z2293 u76 76) u107 107),Z6102,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3385,Z7394,Z3385,Z3385⟩,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5564 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2602,Z6440,Z2602,Z2602⟩,⟨Z3691,(R Z7764 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z515,(R (R Z5194 u90 90) u93 93),Z515,Z515⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6682 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z3877⟩,⟨⟨(R u65 Z840 65),(R Z5309 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2160,Z5950,Z2160,Z2160⟩,⟨(R Z3123 u128 128),(R Z6997 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4559⟩,⟨⟨Z1182,(R Z5425 u93 93),Z1182,Z1182⟩,⟨(R Z2342 u110 110),Z6172,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,Z7518,Z3469,Z3469⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5122 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,(R Z5589 u107 107),Z1659,Z1659⟩,⟨(R Z2664 u99 99),(R Z6508 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3738,Z7814,Z3738,Z3738⟩⟩,⟨⟨(R Z569 u28 28),(R Z5223 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6772 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4027 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5335 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2210,(R Z5990 u28 28),Z2210,Z2210⟩,⟨Z3231,Z7103,Z3231,Z3231⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z5453 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z6222,Z2423,Z2423⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5068 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1391,(R Z5509 u93 93),Z1391,Z1391⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6310 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3594,Z7684,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1746,(R Z5631 u127 127),Z1746,Z1746⟩,⟨Z2723,(R Z6566 u28 28),Z2723,Z2723⟩,Z3789⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5249 u107 107),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u7 Z1993 7),(R Z5802 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4221⟩,⟨⟨Z1076,(R Z5375 u90 90),Z1076,Z1076⟩,⟨Z2260,Z6046,Z2260,Z2260⟩,⟨Z3351,(R Z7302 u104 104),Z3351,Z3351⟩,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5545 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2570,Z6386,Z2570,Z2570⟩,⟨Z3637,(R (R Z7748 u28 28) u99 99),Z3637,Z3637⟩⟩,⟨⟨Z440,(R (R Z5174 u20 20) u84 84),Z440,Z440⟩,⟨Z1790,Z5670,Z1790,Z1790⟩,⟨Z2825,(R Z6638 u99 99),Z2825,Z2825⟩,Z3859⟩,⟨⟨Z776,Z5287,Z776,Z776⟩,⟨(R u121 Z2126 121),(R Z5842 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6872,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4331⟩,⟨⟨(R Z1127 u118 118),(R Z5401 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2304,Z6120,Z2304,Z2304⟩,⟨Z3415,(R (R Z7446 u28 28) u99 99),Z3415,Z3415⟩,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5568 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6452,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3710,Z7772,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5202 u90 90),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u57 Z2938 57),Z6700,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R (R Z5318 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2166,Z5964,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7033,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4635⟩,⟨⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R Z5430 u93 93) u127 127),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u62 Z2351 62),Z6188,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,Z7535,Z3489,Z3489⟩,(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5128 u20 20) u84 84),Z247,Z247⟩,⟨(R u1 Z1672 1),(R Z5597 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6518,Z2669,Z2669⟩,⟨Z3756,(R (R Z7825 u99 99) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z621 u14 14),(R Z5228 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u102 Z1902 102),Z5772,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2954 121),(R Z6786 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨Z917,(R Z5342 u90 90),Z917,Z917⟩,⟨Z2244,Z6000,Z2244,Z2244⟩,⟨(R Z3235 u64 64),(R Z7133 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1312 u28 28),Z5469,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6236,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3548,(R (R Z7592 u28 28) u104 104),Z3548,Z3548⟩,(R Z4881 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5517 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z6336,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z7727,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨Z2740,Z6580,Z2740,Z2740⟩,Z3806⟩,⟨⟨(R u7 Z707 7),(R Z5257 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2052 u38 38),(R (R Z5816 u107 107) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3019 57),(R Z6851 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4247⟩,⟨⟨Z1082,(R (R Z5382 u90 90) u107 107),Z1082,Z1082⟩,⟨Z2279,Z6060,Z2279,Z2279⟩,⟨Z3357,Z7339,Z3357,Z3357⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5092 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1556,(R (R Z5550 u93 93) u127 127),Z1556,Z1556⟩,⟨Z2579,Z6402,Z2579,Z2579⟩,⟨Z3647,(R (R Z7752 u28 28) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5179 u20 20) u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1821,(R Z5674 u107 107),Z1821,Z1821⟩,⟨Z2842,(R Z6646 u99 99),Z2842,Z2842⟩,Z3863⟩,⟨⟨(R Z782 u14 14),Z5293,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z2141,(R Z5856 u127 127),Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z6878,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5411 u90 90) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2316,Z6136,Z2316,Z2316⟩,⟨Z3427,Z7457,Z3427,Z3427⟩,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1640,(R (R Z5576 u93 93) u127 127),Z1640,Z1640⟩,⟨Z2623,Z6472,Z2623,Z2623⟩,⟨Z3716,(R Z7789 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z550,Z5209,Z550,Z550⟩,⟨Z1842,(R Z5707 u127 127),Z1842,Z1842⟩,⟨(R u57 Z2942 57),(R Z6743 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩,⟨⟨Z873,(R (R Z5326 u90 90) u127 127),Z873,Z873⟩,⟨(R Z2185 u110 110),Z5972,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 Z3181 62),Z7064,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u120 Z1223 120),Z5438,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2402,(R Z6196 u28 28),Z2402,Z2402⟩,⟨Z3501,(R Z7548 u99 99),Z3501,Z3501⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z5132 u20 20) u84 84),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u65 Z1703 65),Z5611,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,(R Z6534 u28 28),Z2694,Z2694⟩,⟨Z3762,(R Z7843 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5234 u93 93) u127 127),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u102 Z1957 102),(R Z5778 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2958 121),Z6793,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u87 Z954 87),(R Z5346 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2248,Z6008,Z2248,Z2248⟩,⟨Z3320,(R Z7163 u104 104),Z3320,Z3320⟩,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z1358,(R Z5477 u107 107),Z1358,Z1358⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩,(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5078 u20 20) u84 84) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5525 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R (R Z7734 u28 28) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5165 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u102 Z1757 102),(R Z5642 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2761,Z6600,Z2761,Z2761⟩,Z3830⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5827 u127 127),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z6859,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4267 u90 90)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2289 u107 107),Z6080,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3375,(R Z7358 u28 28),Z3375,Z3375⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5098 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1566,(R Z5559 u93 93),Z1566,Z1566⟩,⟨Z2584,Z6416,Z2584,Z2584⟩,⟨Z3665,(R (R Z7759 u28 28) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z496,(R (R (R Z5186 u20 20) u84 84) u127 127),Z496,Z496⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,⟨(R u120 (R u87 Z2855 87) 120),Z6672,(R u120 (R u87 Z2855 87) 120),(R u120 (R u87 Z2855 87) 120)⟩,Z3873⟩,⟨⟨(R u1 Z817 1),Z5303,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2151,Z5898,Z2151,Z2151⟩,⟨Z3117,(R Z6961 u28 28),Z3117,Z3117⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5418 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2321,Z6160,Z2321,Z2321⟩,⟨Z3443,(R Z7481 u104 104),Z3443,Z3443⟩,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1654 u128 128),(R Z5582 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2637,Z6492,Z2637,Z2637⟩,⟨Z3729,(R Z7801 u99 99),Z3729,Z3729⟩⟩,⟨⟨Z557,Z5215,Z557,Z557⟩,⟨Z1864,(R Z5757 u107 107),Z1864,Z1864⟩,⟨(R u57 Z2946 57),(R Z6757 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3983 u76 76)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2196,Z5982,Z2196,Z2196⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7085 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2411,Z6212,Z2411,Z2411⟩,⟨Z3521,Z7562,Z3521,Z3521⟩,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1726,(R Z5616 u127 127),Z1726,Z1726⟩,⟨Z2700,(R (R Z6550 u28 28) u104 104),Z2700,Z2700⟩,Z3776⟩,⟨⟨(R u78 Z683 78),Z5239,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5789 u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1032,(R (R Z5351 u90 90) u127 127),Z1032,Z1032⟩,⟨Z2252,Z6016,Z2252,Z2252⟩,⟨Z3324,Z7200,Z3324,Z3324⟩,(R Z4772 u76 76)⟩,⟨⟨(R Z1365 u28 28),Z5483,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2475 u64 64),(R Z6268 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,(R Z7643 u28 28),Z3570,Z3570⟩,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23342 ok23342)
