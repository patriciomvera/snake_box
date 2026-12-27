import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s21287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543511084) (lf 90117) (lf 90117)) (node (lf 11611234445) (lf 900822186095870010) (lf 11611234445) (lf 11611234445)) (node (lf 17047478478) (lf 693636811356061718) (lf 17047478478) (lf 17047478478)) (lf 3473749)) (node (node (lf 79791760605869320014209030) (lf 16643981402) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 855786745484361882) (lf 136347495694426) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16712016073) (lf 7969741127546529169444) (lf 16712016073) (lf 16712016073)) (lf 3473791)) (node (node (lf 12013756563) (lf 94563637559340) (lf 12013756563) (lf 12013756563)) (node (lf 48933166964805) (lf 6125039683181291503624) (lf 48933166964805) (lf 48933166964805)) (node (lf 974903) (lf 7969885260326791331908) (lf 974903) (lf 974903)) (lf 5637570571)) (node (node (lf 105563922088080) (lf 6845792308) (lf 105563922088080) (lf 105563922088080)) (node (lf 16040845519) (lf 8191020978444014092300) (lf 16040845519) (lf 16040845519)) (lf 3277077) (lf 15301640216))) (node (node (node (lf 1597573) (lf 16643981364) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 105559962058816) (lf 12819226795) (lf 12819226795)) (node (lf 15772459235) (lf 7969741119849947774998) (lf 15772459235) (lf 15772459235)) (lf 3490145)) (node (node (lf 9887652990688889487364) (lf 139654620758136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 864796144299262110) (lf 139646433280096) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7315742821) (lf 882806693175001126) (lf 7315742821) (lf 7315742821)) (lf 125353386082328)) (node (node (lf 3691241495) (lf 900814489514475564) (lf 3691241495) (lf 3691241495)) (node (lf 48933703852041) (lf 747672310303211528) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007707) (lf 8560289168072744091736) (lf 1007707) (lf 1007707)) (lf 9060532278)) (node (node (lf 12013854883) (lf 1117018059967332404) (lf 12013854883) (lf 12013854883)) (node (lf 12544308436063486623764) (lf 6124994653782087483412) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227943) (lf 136347495333912))) (node (node (node (lf 4630585349) (lf 12483035194) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 109958008569928) (lf 3959873587) (lf 3959873587)) (node (lf 127558718603460) (lf 999881586957221910) (lf 127558718603460) (lf 127558718603460)) (lf 3506539)) (node (node (lf 1433745) (lf 136347495333928) (lf 1433745) (lf 1433745)) (node (lf 5033746499) (lf 101166210834470) (lf 5033746499) (lf 5033746499)) (node (lf 1949928) (lf 8781559997477323096102) (lf 1949928) (lf 1949928)) (lf 1138772)) (node (node (lf 1269787) (lf 9150611975841031946284) (lf 1269787) (lf 1269787)) (node (lf 1044953874296258696) (lf 7969849198544423469064) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140203706269886) (lf 1116998270033264704)) (node (node (lf 56627600613411) (lf 105559559241782) (lf 56627600613411) (lf 56627600613411)) (node (lf 6510288969) (lf 8560009907512451268628) (lf 6510288969) (lf 6510288969)) (lf 3424567) (lf 136347495596056))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 125351037239380) (lf 16644571321) (lf 16644571321)) (node (lf 1908841) (lf 1044936279357980704) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 5435957257) (lf 136347495596072) (lf 5435957257) (lf 5435957257)) (node (lf 15369543875) (lf 8191020976244990836744) (lf 15369543875) (lf 15369543875)) (node (lf 1728691) (lf 999907981276201030) (lf 1728691) (lf 1728691)) (lf 105562176487464)) (node (node (lf 6375858207) (lf 105558753935412) (lf 6375858207) (lf 6375858207)) (node (lf 1695823) (lf 8560262102494514708488) (lf 1695823) (lf 1695823)) (lf 3293449) (lf 128652189450342)) (node (node (lf 57727112224777) (lf 128649974726710) (lf 57727112224777) (lf 57727112224777)) (node (lf 2031833) (lf 999900282278887444) (lf 2031833) (lf 2031833)) (lf 3227975) (lf 12885426216)))) (node (node (node (node (lf 155655) (lf 136350985551916) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1053944574500356154) (lf 1433647) (lf 1433647)) (node (lf 139652943691934) (lf 7305631311597431685142) (lf 139652943691934) (lf 139652943691934)) (lf 3408215)) (node (node (lf 109960357789828) (lf 15704342624) (lf 109960357789828) (lf 109960357789828)) (node (lf 35738356211743) (lf 1144039658134208602) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030076604459) (lf 972878685588357156) (lf 61030076604459) (lf 61030076604459)) (lf 9060532235)) (node (node (lf 46732801155093) (lf 1053936877918650412) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729796874311) (lf 7969714090555602108424) (lf 57729796874311) (lf 57729796874311)) (node (lf 1693419988264583272) (lf 8191327254005001420868) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 6442876939)) (node (node (lf 105563922088080) (lf 6443188276) (lf 105563922088080) (lf 105563922088080)) (node (lf 1513254010252492816) (lf 5903651734897633214476) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326231) (lf 17046683672))) (node (node (node (lf 1597575) (lf 13422362678) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 1026926274868363328) (lf 16040583343) (lf 16040583343)) (node (lf 1053967672365564066) (lf 101165136740374) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3424613)) (node (node (lf 774698310208405636) (lf 94564442800168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1144019321196232862) (lf 1053967664244637796) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69826438324327) (lf 972878685722574886) (lf 69826438324327) (lf 69826438324327)) (lf 139647037456408)) (node (node (lf 10134634630) (lf 94564443127852) (lf 10134634630) (lf 10134634630)) (node (lf 119310502125765) (lf 8781397851398063046664) (lf 119310502125765) (lf 119310502125765)) (lf 2089087) (lf 136348770959414)) (node (node (lf 29140078370853) (lf 139646433280052) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376071239) (lf 7305586274501646270484) (lf 6376071239) (lf 6376071239)) (lf 3457321) (lf 6040240152))) (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 109958008619080) (lf 29140480991253) (lf 29140480991253)) (node (lf 127558718357668) (lf 828752502127362080) (lf 127558718357668) (lf 127558718357668)) (lf 3482023)) (node (node (lf 1695883) (lf 6845546536) (lf 1695883) (lf 1695883)) (node (lf 15235326147) (lf 7305541231908302716936) (lf 15235326147) (lf 15235326147)) (node (lf 974899) (lf 8191327237512327004198) (lf 974899) (lf 974899)) (lf 1138784)) (node (node (lf 86871821664394) (lf 109955995058228) (lf 86871821664394) (lf 86871821664394)) (node (lf 12175328513094792527882) (lf 882780299124572168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3227907) (lf 6443139083)) (node (node (lf 88858040197222780681601030) (lf 109957605818422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286937) (lf 738671708118220820) (lf 5973286937) (lf 5973286937)) (lf 3277119) (lf 128649974726680))) (node (node (node (lf 319495) (lf 139651399532616) (lf 319495) (lf 319495)) (node (lf 16644571321) (lf 139646433230932) (lf 16644571321) (lf 16644571321)) (node (lf 66527500755017) (lf 8191237162221244547104) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)) (node (node (lf 10805715081) (lf 139646433181736) (lf 10805715081) (lf 10805715081)) (node (lf 1026930679425286276) (lf 6124994647185017716744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958549) (lf 118759604551760) (lf 958549) (lf 958549)) (lf 9060384808)) (node (node (lf 14966595743) (lf 1053947873035026484) (lf 14966595743) (lf 14966595743)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (lf 3244301) (lf 139647305891942)) (node (node (lf 58827831877675) (lf 128649974775862) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033349713947) (lf 882786896194338836) (lf 50033349713947) (lf 50033349713947)) (lf 3162443) (lf 786472)))) (node (node (node (node (lf 286739) (lf 12885426228) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 1144016568389992506) (lf 4228243495) (lf 4228243495)) (node (lf 53332287299617) (lf 8560009908611962896406) (lf 53332287299617) (lf 53332287299617)) (lf 3391835)) (node (node (lf 221195) (lf 128658162139236) (lf 221195) (lf 221195)) (node (lf 69823216672799) (lf 1144042956669141082) (lf 69823216672799) (lf 69823216672799)) (node (lf 109412288176132714901618730) (lf 8191237164420267802660) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 9060024344)) (node (node (lf 1220754) (lf 94564040228908) (lf 1220754) (lf 1220754)) (node (lf 57729259986953) (lf 7305649318299359805448) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775456441) (lf 999907975236288582) (lf 136905775456441) (lf 136905775456441)) (lf 136348770959412)) (node (node (lf 2886000675) (lf 136347495645236) (lf 2886000675) (lf 2886000675)) (node (lf 696403) (lf 8191048000041778364428) (lf 696403) (lf 696403)) (lf 3293467) (lf 6040125464))) (node (node (node (lf 1335443) (lf 15301640246) (lf 1335443) (lf 1335443)) (node (lf 1581229) (lf 1026926274868412480) (lf 1581229) (lf 1581229)) (node (lf 59930430971973) (lf 882787995705966614) (lf 59930430971973) (lf 59930430971973)) (lf 3424615)) (node (node (lf 385031) (lf 1144008871808172072) (lf 385031) (lf 385031)) (node (lf 21475368992) (lf 1117021358502264934) (lf 21475368992) (lf 21475368992)) (node (lf 13503584176538181550126) (lf 8191210143922015158310) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 425995)) (node (node (lf 48929945346069) (lf 1144008871808499756) (lf 48929945346069) (lf 48929945346069)) (node (lf 119310502125705) (lf 882806691161735176) (lf 119310502125705) (lf 119310502125705)) (lf 14093884496544902398014) (lf 102263910350906)) (node (node (lf 88255274378863047984037892) (lf 102260621656118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375923735) (lf 8559964871516177481748) (lf 6375923735) (lf 6375923735)) (lf 3375413) (lf 105558753935384))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461588500) (lf 109958008668232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 57731273252903) (lf 8560027928508030550048) (lf 57731273252903) (lf 57731273252903)) (lf 3473779)) (node (node (lf 1695903) (lf 102260219002920) (lf 1695903) (lf 1695903)) (node (lf 14161633475) (lf 6051198663690790535176) (lf 14161633475) (lf 14161633475)) (node (lf 811091) (lf 999903583229689918) (lf 811091) (lf 811091)) (lf 15704342539)) (node (node (lf 2214846487) (lf 6845546548) (lf 2214846487) (lf 2214846487)) (node (lf 15772278987) (lf 891787498379329544) (lf 15772278987) (lf 15772278987)) (lf 3449251) (lf 139647037456468)) (node (node (lf 95668720124038) (lf 6443139126) (lf 95668720124038) (lf 95668720124038)) (node (lf 53332287332377) (lf 747678907372978196) (lf 53332287332377) (lf 53332287332377)) (lf 3440961) (lf 139646433230872))) (node (node (node (lf 1368199) (lf 835668) (lf 1368199) (lf 1368199)) (node (lf 11585104751532957909018) (lf 136347495743572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500738601) (lf 8560181050895361425440) (lf 66527500738601) (lf 66527500738601)) (lf 3441021)) (node (node (lf 1543675923) (lf 125351171489832) (lf 1543675923) (lf 1543675923)) (node (lf 6912794691) (lf 7305586267904576503816) (lf 6912794691) (lf 6912794691)) (node (lf 8121147495) (lf 1044953873154637912) (lf 8121147495) (lf 8121147495)) (lf 9328967720)) (node (node (lf 12819095703) (lf 109957203165236) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (lf 3162383) (lf 11543085080)) (node (node (lf 129205167038635) (lf 1053967664244621366) (lf 129205167038635) (lf 129205167038635)) (node (lf 12765696388194831515674) (lf 8191246162823429537812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178833) (lf 16643981352)))) (node (node (node (node (lf 1106053) (lf 786484) (lf 1106053) (lf 1106053)) (node (lf 1433767) (lf 9150485886046581620800) (lf 1433767) (lf 1433767)) (node (lf 6913040483) (lf 7969732112650693017622) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 1269899) (lf 16643981414) (lf 1269899) (lf 1269899)) (node (lf 140200686117039) (lf 1117018059967332448) (lf 140200686117039) (lf 140200686117039)) (node (lf 130857656139946) (lf 8191327236412815376420) (lf 130857656139946) (lf 130857656139946)) (lf 109960223064088)) (node (node (lf 1237015) (lf 1053936877918666796) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 828753600028393480) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905708208312) (lf 8781623065464292442182) (lf 136905708208312) (lf 136905708208312)) (lf 109960223064118)) (node (node (lf 11476967587) (lf 136347495694388) (lf 11476967587) (lf 11476967587)) (node (lf 14161559698) (lf 972878683977744396) (lf 14161559698) (lf 14161559698)) (lf 3244321) (lf 1026915279751708696))) (node (node (node (lf 1089541) (lf 17046683702) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1116998268758048832) (lf 1466419) (lf 1466419)) (node (lf 107598678076773038304280612) (lf 8191246163922941165590) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359083)) (node (node (lf 81605370723245044590002182) (lf 6040223784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953526433) (lf 972858891627593748) (lf 12953526433) (lf 12953526433)) (node (lf 17114718383) (lf 7453376409769309945894) (lf 17114718383) (lf 17114718383)) (lf 12483387450)) (node (node (lf 18143619751945) (lf 1144008871808548908) (lf 18143619751945) (lf 18143619751945)) (node (lf 128106595131529) (lf 999900281473581064) (lf 128106595131529) (lf 128106595131529)) (lf 140203773386943) (lf 900825487650652224)) (node (node (lf 125355869642914) (lf 1116994970222805046) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510288981) (lf 7305631310497920057364) (lf 6510288981) (lf 6510288981)) (lf 3506485) (lf 109957605818392))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578646) (lf 125351037190228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 108203214782563847118798886) (lf 7969741125347505913888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375481)) (node (node (lf 1140957193) (lf 6040485928) (lf 1140957193) (lf 1140957193)) (node (lf 55531042054213) (lf 7231790284410349322248) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023651) (lf 972885284000301124) (lf 2023651) (lf 2023651)) (lf 9060122664)) (node (node (lf 4228112411) (lf 102260621656116) (lf 4228112411) (lf 4228112411)) (node (lf 13624713357) (lf 8781541966586139164680) (lf 13624713357) (lf 13624713357)) (lf 3178761) (lf 136348502524000)) (node (node (lf 95668720124038) (lf 136347495596086) (lf 95668720124038) (lf 95668720124038)) (node (lf 66526963769369) (lf 882806691967041556) (lf 66526963769369) (lf 66526963769369)) (lf 3227973) (lf 11543085096))) (node (node (node (lf 40134926082057) (lf 786522) (lf 40134926082057) (lf 40134926082057)) (node (lf 104466155454634) (lf 1144050653250650196) (lf 104466155454634) (lf 104466155454634)) (node (lf 13282128667113555558440) (lf 8560289137286418513952) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103)) (node (node (lf 10403094675) (lf 1144042956669141032) (lf 10403094675) (lf 10403094675)) (node (lf 113263121064070) (lf 8191029983444245594120) (lf 113263121064070) (lf 113263121064070)) (node (lf 1040503) (lf 7969876249829001691198) (lf 1040503) (lf 1040503)) (lf 139647305891880)) (node (node (lf 1318945) (lf 1144024264971190324) (lf 1318945) (lf 1318945)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 13422362648)) (node (node (lf 8633913991695749628042) (lf 1117021358502264886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8523620447) (lf 999880487445594132) (lf 8523620447) (lf 8523620447)) (lf 3342673) (lf 102266124582956))))) (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 9371846811632964010042) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966964382) (lf 6125039690877872898070) (lf 14966964382) (lf 14966964382)) (lf 3490133)) (node (node (lf 79174032212100) (lf 17046683738) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564735) (lf 139646433230938) (lf 1564735) (lf 1564735)) (node (lf 136355080077512) (lf 8560036937906308562980) (lf 136355080077512) (lf 136355080077512)) (lf 3506559)) (node (node (lf 14161240211) (lf 94564040212524) (lf 14161240211) (lf 14161240211)) (node (lf 57729259987013) (lf 828750301493461000) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114800375) (lf 972885277557784644) (lf 17114800375) (lf 17114800375)) (lf 9328820276)) (node (node (lf 10805821584) (lf 128649974677556) (lf 10805821584) (lf 10805821584)) (node (lf 53331750412361) (lf 8559955859918876213260) (lf 53331750412361) (lf 53331750412361)) (lf 3162391) (lf 835608))) (node (node (node (lf 1138823) (lf 17046683700) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 1053947873035190336) (lf 16040452267) (lf 16040452267)) (node (lf 15369789635) (lf 8191102048734865047574) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 1206973497100812292) (lf 94561490010152) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1144019871287689390) (lf 1117021358502264928) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7315742765) (lf 891813892429758502) (lf 7315742765) (lf 7315742765)) (lf 9060532248)) (node (node (lf 84022336846697872777953286) (lf 900814489917128748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729796874249) (lf 7969741112153366380552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007675) (lf 8781650096957661364312) (lf 1007675) (lf 1007675)) (lf 9328967734)) (node (node (lf 15235080355) (lf 1144039658134208564) (lf 15235080355) (lf 15235080355)) (node (lf 102762974708232082422267924) (lf 6272568606372032331796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260711) (lf 139646432870424))) (node (node (node (lf 1409392645) (lf 125356808634426) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 1053952271081701448) (lf 12550824099) (lf 12550824099)) (node (lf 127558718603428) (lf 1044917583902015510) (lf 127558718603428) (lf 127558718603428)) (lf 3285391)) (node (node (lf 1695889) (lf 139646432870440) (lf 1695889) (lf 1695889)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (node (lf 1007735) (lf 972868784883367974) (lf 1007735) (lf 1007735)) (lf 737291)) (node (node (lf 10404224882845061103626) (lf 9371972904725949218860) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1044953874296242312) (lf 8560145008904202862600) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3162371) (lf 109960223260744)) (node (node (lf 56628003282983) (lf 1026926274868150326) (lf 56628003282983) (lf 56628003282983)) (node (lf 8120967257) (lf 6125057704176870785044) (lf 8120967257) (lf 8120967257)) (lf 3522871) (lf 6443188248))) (node (node (node (lf 1105927) (lf 13422608456) (lf 1105927) (lf 1105927)) (node (lf 16644571321) (lf 6845890644) (lf 16644571321) (lf 16644571321)) (node (lf 66527500755045) (lf 7305793446681575456800) (lf 66527500755045) (lf 66527500755045)) (lf 3506553)) (node (node (lf 5436088337) (lf 139646433132584) (lf 5436088337) (lf 5436088337)) (node (lf 15369576645) (lf 8559955857719852957704) (lf 15369576645) (lf 15369576645)) (node (lf 135255098540210) (lf 1044943977549987910) (lf 135255098540210) (lf 135255098540210)) (lf 105562444922920)) (node (node (lf 10805829787) (lf 105559156588596) (lf 10805829787) (lf 10805829787)) (node (lf 5436465227) (lf 8781623031379431981064) (lf 5436465227) (lf 5436465227)) (lf 3326217) (lf 136348502524006)) (node (node (lf 1333122667058085924) (lf 136347495645238) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16644776136) (lf 1044936278552674324) (lf 16644776136) (lf 16644776136)) (lf 3293511) (lf 13422362664)))) (node (node (node (node (lf 155659) (lf 139649520484396) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 1116994970223067194) (lf 3154468903) (lf 3154468903)) (node (lf 53332690018385) (lf 720658409120333846) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 109960827576454) (lf 16643981408) (lf 109960827576454) (lf 109960827576454)) (node (lf 69823350956087) (lf 136347495743578) (lf 69823350956087) (lf 69823350956087)) (node (lf 109412288176133265261609034) (lf 999900283352629284) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1105944)) (node (node (lf 10182836929063844724740) (lf 1116987273641361452) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 44535120453641) (lf 8191075019440519381000) (lf 44535120453641) (lf 44535120453641)) (node (lf 1693419988264583256) (lf 8560262135479863541828) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125351036878859)) (node (node (lf 12886220944) (lf 125351037190196) (lf 12886220944) (lf 12886220944)) (node (lf 1513262256791076880) (lf 7231817308207136849932) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3195163) (lf 94560953106456))) (node (node (node (lf 1204363) (lf 688182) (lf 1204363) (lf 1204363)) (node (lf 1433773) (lf 105559962107968) (lf 1433773) (lf 1433773)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 139275) (lf 1026915279751708712) (lf 139275) (lf 139275)) (node (lf 1581121) (lf 1144039658134224996) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 999900283486847014) (lf 69826438291503) (lf 69826438291503)) (lf 1105960)) (node (node (lf 10604437638) (lf 1026915279752036396) (lf 10604437638) (lf 10604437638)) (node (lf 128106595147973) (lf 7010528434717234380808) (lf 128106595147973) (lf 128106595147973)) (lf 69826438225983) (lf 139647037456438)) (node (node (lf 55528357437477) (lf 1117021358502264884) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376071191) (lf 675621313334919188) (lf 6376071191) (lf 6376071191)) (lf 3260715) (lf 139646432886808))) (node (node (node (lf 4630683653) (lf 12885590080) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703204) (lf 1053952271081750600) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 57731273482311) (lf 7231862355198526914592) (lf 57731273482311) (lf 57731273482311)) (lf 3359091)) (node (node (lf 1302663) (lf 128649974431784) (lf 1302663) (lf 1302663)) (node (lf 13624729795) (lf 7969624018563054534664) (lf 13624729795) (lf 13624729795)) (node (lf 1007715) (lf 8560262118987189125158) (lf 1007715) (lf 1007715)) (lf 15301640203)) (node (node (lf 102265185853578) (lf 6040240180) (lf 102265185853578) (lf 102265185853578)) (node (lf 12175328519692063694858) (lf 7969876220142187741192) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 3318163) (lf 125351037141003)) (node (node (lf 88859811084653856798556166) (lf 1117002666804314166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120901657) (lf 8560027921910960783380) (lf 8120901657) (lf 8120901657)) (lf 3350935) (lf 139646433181720))) (node (node (node (lf 581639) (lf 737364) (lf 581639) (lf 581639)) (node (lf 1531963) (lf 125351171489876) (lf 1531963) (lf 1531963)) (node (lf 66527500754985) (lf 891800692518862880) (lf 66527500754985) (lf 66527500754985)) (lf 3375485)) (node (node (lf 1187977) (lf 125351037239336) (lf 1187977) (lf 1187977)) (node (lf 1630279) (lf 6272568599774962565128) (lf 1630279) (lf 1630279)) (node (lf 958517) (lf 122058139484240) (lf 958517) (lf 958517)) (lf 9328869416)) (node (node (lf 10671579287) (lf 1116998268757737524) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 5903624713299868942348) (lf 5302214727) (lf 5302214727)) (lf 3260685) (lf 1144042957541720170)) (node (node (lf 90068884478223274941366282) (lf 136347495694390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12765696389844703002698) (lf 7453376399873705295892) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195211) (lf 15301640232)))) (node (node (node (node (lf 548883) (lf 13422362676) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 1144016568390041658) (lf 7449468967) (lf 7449468967)) (node (lf 1585320401457315920) (lf 8781370837496880168982) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440987)) (node (node (lf 352267) (lf 136354743648356) (lf 352267) (lf 352267)) (node (lf 96114251527134608856825886) (lf 1144050653250650202) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407411962027) (lf 7969885242734605287460) (lf 131407411962027) (lf 131407411962027)) (lf 94567060045848)) (node (node (lf 10000416900) (lf 94564442882092) (lf 10000416900) (lf 10000416900)) (node (lf 48933703852101) (lf 738665111048454152) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835801273) (lf 1044943972181082182) (lf 136904835801273) (lf 136904835801273)) (lf 139647037456436)) (node (node (lf 3422871587) (lf 125351037239348) (lf 3422871587) (lf 3422871587)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (lf 3326235) (lf 125351036780568))) (node (node (node (lf 1597587) (lf 835638) (lf 1597587) (lf 1597587)) (node (lf 1417361) (lf 105559962157120) (lf 1417361) (lf 1417361)) (node (lf 57731139018789) (lf 7969876227838769135638) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 385055) (lf 3624304680) (lf 385055) (lf 385055)) (node (lf 12953575609) (lf 1144050653250650214) (lf 12953575609) (lf 12953575609)) (node (lf 110621361574202983892762670) (lf 7305793449980110340134) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1138740)) (node (node (lf 18143619768329) (lf 94564443177004) (lf 18143619768329) (lf 18143619768329)) (node (lf 128106595147913) (lf 891813890416492552) (lf 128106595147913) (lf 128106595147913)) (lf 140204310388959) (lf 1053944576715079738)) (node (node (lf 125905692565667) (lf 102261024309302) (lf 125905692565667) (lf 125905692565667)) (node (lf 12618104422856315781190) (lf 6125039689778361270292) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3391797) (lf 105559156588568))) (node (node (node (lf 11074084997) (lf 12885737536) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 1117002666804510792) (lf 34638307581975) (lf 34638307581975)) (node (lf 56631493189671) (lf 828753601639006240) (lf 56631493189671) (lf 56631493189671)) (lf 3506547)) (node (node (lf 1695919) (lf 102260621656104) (lf 1695919) (lf 1695919)) (node (lf 15235375299) (lf 6124985639985762959368) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 1044939579503476798) (lf 811059) (lf 811059)) (lf 16644104312)) (node (node (lf 4228128799) (lf 128649974431796) (lf 4228128799) (lf 4228128799)) (node (lf 15772246211) (lf 7969885227341442498568) (lf 15772246211) (lf 15772246211)) (lf 3514795) (lf 139647037456474)) (node (node (lf 95668720124038) (lf 125351037141046) (lf 95668720124038) (lf 95668720124038)) (node (lf 66526426865737) (lf 8191102047635353419796) (lf 66526426865737) (lf 66526426865737)) (lf 3522881) (lf 125351171489816))) (node (node (node (lf 1630343) (lf 15704342612) (lf 1630343) (lf 1630343)) (node (lf 105015911276715) (lf 139646433280084) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139051561) (lf 972865486348484640) (lf 57731139051561) (lf 57731139051561)) (lf 3473789)) (node (node (lf 1812111379) (lf 1117018059967332392) (lf 1812111379) (lf 1812111379)) (node (lf 98531217785703672605851654) (lf 7453160220494521352200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991351) (lf 1071975470918910040) (lf 991351) (lf 991351)) (lf 136348502523944)) (node (node (lf 14966579351) (lf 109957605818420) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (lf 3211535) (lf 426008)) (node (node (lf 6862972516324592599178) (lf 1144039658134208566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1826911) (lf 8560181044298291658772) (lf 1826911) (lf 1826911)) (lf 3211601) (lf 17046683688)))) (node (node (node (node (lf 1138821) (lf 15301640244) (lf 1138821) (lf 1138821)) (node (lf 1564847) (lf 9371846814931498893376) (lf 1564847) (lf 1564847)) (node (lf 7181475939) (lf 828753600967917590) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 1400971) (lf 17046683750) (lf 1400971) (lf 1400971)) (node (lf 140200686117023) (lf 1144039658134208608) (lf 140200686117023) (lf 140200686117023)) (node (lf 130857655943338) (lf 8560262117887677497380) (lf 130857655943338) (lf 130857655943338)) (lf 9060384792)) (node (node (lf 1677910035) (lf 837764094731173932) (lf 1677910035) (lf 1677910035)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904768684216) (lf 999917870841004112) (lf 136904768684216) (lf 136904768684216)) (lf 9060384822)) (node (node (lf 12013838499) (lf 139646433230900) (lf 12013838499) (lf 12013838499)) (node (lf 48933972369429) (lf 7969876222341210996748) (lf 48933972369429) (lf 48933972369429)) (lf 3277089) (lf 3624304664))) (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 1144019866924924992) (lf 3691421747) (lf 3691421747)) (node (lf 107598678058756990325784612) (lf 8560181045397803286550) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391851)) (node (node (lf 1187979) (lf 125351036878888) (lf 1187979) (lf 1187979)) (node (lf 106115624272032) (lf 101166076616740) (lf 106115624272032) (lf 106115624272032)) (node (lf 140203773485263) (lf 891803991053746214) (lf 140203773485263) (lf 140203773485263)) (lf 12886007872)) (node (node (lf 48930482233365) (lf 1026915279752134700) (lf 48930482233365) (lf 48930482233365)) (node (lf 128107668906121) (lf 1044936277747367944) (lf 128107668906121) (lf 128107668906121)) (lf 140204243271902) (lf 105562176651328)) (node (node (lf 1026915284114751620) (lf 900825483422728246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973385289) (lf 720657309608706068) (lf 5973385289) (lf 5973385289)) (lf 3522869) (lf 6443139096))) (node (node (node (lf 13221601413) (lf 13422461000) (lf 13221601413) (lf 13221601413)) (node (lf 11437512780695877238806) (lf 6845841492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 108203214755541699262988326) (lf 8191102054232423186464) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408249)) (node (node (lf 2214731789) (lf 6443139112) (lf 2214731789) (lf 2214731789)) (node (lf 11953868501719538221060) (lf 7305577260705321746440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023603) (lf 1071964475802632260) (lf 2023603) (lf 2023603)) (lf 9060139048)) (node (node (lf 6375596059) (lf 1053944574500094004) (lf 6375596059) (lf 6375596059)) (node (lf 1663117) (lf 972852292208951304) (lf 1663117) (lf 1663117)) (lf 3211529) (lf 139647037456480)) (node (node (lf 22542605918217) (lf 139646433132598) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526426767385) (lf 891813891221798932) (lf 66526426767385) (lf 66526426767385)) (lf 3260741) (lf 426024))) (node (node (node (lf 79790579942186610048679940) (lf 15301640282) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 104466155454618) (lf 125351037239386) (lf 104466155454618) (lf 104466155454618)) (node (lf 16712016101) (lf 828753601907441700) (lf 16712016101) (lf 16712016101)) (lf 3383707)) (node (node (lf 12013707411) (lf 1144050653250650152) (lf 12013707411) (lf 12013707411)) (node (lf 113263053914246) (lf 8559964864919107715080) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523800631) (lf 8191246185913173721150) (lf 8523800631) (lf 8523800631)) (lf 94563637493767)) (node (node (lf 53330676293657) (lf 6040485940) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 688152)) (node (node (lf 1417261) (lf 7379562422871689527354) (lf 1417261) (lf 1417261)) (node (lf 69825498701855) (lf 1044916484390387732) (lf 69825498701855) (lf 69825498701855)) (lf 3375445) (lf 109962706092076))))) (node (node (node (node (node (lf 286725) (lf 11543560236) (lf 286725) (lf 286725)) (node (lf 11611185293) (lf 1116994970223018042) (lf 11611185293) (lf 11611185293)) (node (lf 17047478430) (lf 828750302432985110) (lf 17047478430) (lf 17047478430)) (lf 3539285)) (node (node (lf 900799099506311300) (lf 15301640288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35738356244535) (lf 1053967664244621402) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925227) (lf 891813892295540772) (lf 1925227) (lf 1925227)) (lf 3539327)) (node (node (lf 1220629) (lf 1026915279751774252) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 7305631303900850290696) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 999906875724660804) (lf 2039929) (lf 2039929)) (lf 6040223755)) (node (node (lf 12886220958) (lf 136347495596084) (lf 12886220958) (lf 12886220958)) (node (lf 53331750363153) (lf 8781316788803793485836) (lf 53331750363153) (lf 53331750363153)) (lf 3277079) (lf 15704342552))) (node (node (node (lf 1204359) (lf 12482723894) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 1116998268757901376) (lf 12819226791) (lf 12819226791)) (node (lf 15369789603) (lf 8560036930209727168534) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 11611021453) (lf 94561624227880) (lf 11611021453) (lf 11611021453)) (node (lf 1144019871287689374) (lf 1144042956669141088) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693613) (lf 909828290939273254) (lf 7315693613) (lf 7315693613)) (lf 9328967704)) (node (node (lf 86871553228934) (lf 9150485875051465343020) (lf 86871553228934) (lf 86871553228934)) (node (lf 57730333745161) (lf 8191102041038283653128) (lf 57730333745161) (lf 57730333745161)) (lf 1007725) (lf 128652189450294)) (node (node (lf 15235113123) (lf 128649974825012) (lf 15235113123) (lf 15235113123)) (node (lf 12544308434414017740820) (lf 828744804740546580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3309863) (lf 102258474139672))) (node (node (node (lf 2483134469) (lf 128655343566906) (lf 2483134469) (lf 2483134469)) (node (lf 12550824083) (lf 1117002666804412488) (lf 12550824083) (lf 12550824083)) (node (lf 1044961022799544484) (lf 8191327228716233981974) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3309935)) (node (node (lf 1302667) (lf 5637586984) (lf 1302667) (lf 1302667)) (node (lf 13624713411) (lf 5534653800828964536328) (lf 13624713411) (lf 13624713411)) (node (lf 974947) (lf 999890383050244134) (lf 974947) (lf 974947)) (lf 1138778)) (node (node (lf 10404368998033136959498) (lf 9150638997438796218412) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1663051) (lf 8781505937789120135176) (lf 1663051) (lf 1663051)) (lf 3187075) (lf 109960223309896)) (node (node (lf 56628540153895) (lf 105559961894966) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510288921) (lf 828752501322055700) (lf 6510288921) (lf 6510288921)) (lf 3359035) (lf 125351037190168))) (node (node (node (lf 73735) (lf 128656283091016) (lf 73735) (lf 73735)) (node (lf 2031801) (lf 128649974775892) (lf 2031801) (lf 2031801)) (node (lf 57731273498697) (lf 882793493264105504) (lf 57731273498697) (lf 57731273498697)) (lf 3539321)) (node (node (lf 9731940489) (lf 128649974726696) (lf 9731940489) (lf 9731940489)) (node (lf 125907571875973) (lf 5903633718300100444168) (lf 125907571875973) (lf 125907571875973)) (node (lf 991349) (lf 1071965575314260038) (lf 991349) (lf 991349)) (lf 109960223064104)) (node (node (lf 10805829783) (lf 105559559241780) (lf 10805829783) (lf 10805829783)) (node (lf 5436465223) (lf 8560289124092278980616) (lf 5436465223) (lf 5436465223)) (lf 3178765) (lf 136348770959462)) (node (node (lf 10920940888539839889416) (lf 125351037239350) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16644776136) (lf 1071957876316946452) (lf 16644776136) (lf 16644776136)) (lf 3342663) (lf 688168)))) (node (node (node (node (lf 286731) (lf 442420) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 1144016568389943354) (lf 4228243499) (lf 4228243499)) (node (lf 53332690018337) (lf 7969714098252183502870) (lf 53332690018337) (lf 53332690018337)) (lf 3490135)) (node (node (lf 109960827576452) (lf 17046683744) (lf 109960827576452) (lf 109960827576452)) (node (lf 69823216705591) (lf 139646433280090) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133265261609002) (lf 1044936279626416164) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 196619)) (node (node (lf 10182981044251920580612) (lf 1144008871808237612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 57730333745223) (lf 8560009900915381501960) (lf 57730333745223) (lf 57730333745223)) (node (lf 1693419988130267224) (lf 8781560015069509140550) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 9060532276)) (node (node (lf 1335331) (lf 6845841460) (lf 1335331) (lf 1335331)) (node (lf 12396644407632502259728) (lf 7305604284502109274124) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244315) (lf 3489988632))) (node (node (node (lf 1335435) (lf 737334) (lf 1335435) (lf 1335435)) (node (lf 1581231) (lf 1053947873035239488) (lf 1581231) (lf 1581231)) (node (lf 59930162520133) (lf 999900282413105174) (lf 59930162520133) (lf 59930162520133)) (lf 3506533)) (node (node (lf 385035) (lf 94564845453352) (lf 385035) (lf 385035)) (node (lf 21475369022) (lf 9150639028225121796196) (lf 21475369022) (lf 21475369022)) (node (lf 13503516619794991923246) (lf 1044936279760633894) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1138728)) (node (node (lf 18143619768341) (lf 94564845781036) (lf 18143619768341) (lf 18143619768341)) (node (lf 110514274869385) (lf 7305676339897124077576) (lf 110514274869385) (lf 110514274869385)) (lf 14093884496544902529118) (lf 864793392365174842)) (node (node (lf 55528894308389) (lf 1144042956669141044) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270551) (lf 7969669061156398088212) (lf 5973270551) (lf 5973270551)) (lf 3326251) (lf 864793387331960856))) (node (node (node (lf 4630814725) (lf 12885639232) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703188) (lf 1117002666804461640) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 61029942616135) (lf 7305649331493499338784) (lf 61029942616135) (lf 61029942616135)) (lf 3391859)) (node (node (lf 1695879) (lf 136347495350312) (lf 1695879) (lf 1695879)) (node (lf 14161600707) (lf 5534689829625983565832) (lf 14161600707) (lf 14161600707)) (node (lf 1007699) (lf 891817192172601406) (lf 1007699) (lf 1007699)) (lf 15301959780)) (node (node (lf 1302559) (lf 6442893364) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 8560172030501967134728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 9060532308)) (node (node (lf 88859811120685952419553286) (lf 1144024264971190326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53332287332425) (lf 828753600833699860) (lf 53332287332425) (lf 53332287332425)) (lf 3375425) (lf 125351037239320))) (node (node (node (lf 1122439) (lf 786516) (lf 1122439) (lf 1122439)) (node (lf 34638576050203) (lf 1117018059967332436) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273269289) (lf 7969885240535582031904) (lf 57731273269289) (lf 57731273269289)) (lf 3391869)) (node (node (lf 1319057) (lf 6845890600) (lf 1319057) (lf 1319057)) (node (lf 4899528771) (lf 828744803935240200) (lf 4899528771) (lf 4899528771)) (node (lf 2023543) (lf 127555697705040) (lf 2023543) (lf 2023543)) (lf 9060483112)) (node (node (lf 12819095707) (lf 1144019866924613684) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 3293453) (lf 1144050653854679160)) (node (node (lf 102816082665643) (lf 139646433230902) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696389844703002650) (lf 891794095449096212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293515) (lf 835624)))) (node (node (node (node (lf 548899) (lf 688180) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 9150639005135377612858) (lf 7449600047) (lf 7449600047)) (node (lf 1585320401457315872) (lf 6125057705276382412822) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473755)) (node (node (lf 614411) (lf 139653278580836) (lf 614411) (lf 614411)) (node (lf 106115691405487) (lf 125351171489888) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407411765419) (lf 972867685371740196) (lf 131407411765419) (lf 131407411765419)) (lf 9060122648)) (node (node (lf 10000416900) (lf 1026915279751790636) (lf 10000416900) (lf 10000416900)) (node (lf 57729796874309) (lf 7969732104954111623176) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905708339416) (lf 8191327255104513048646) (lf 136905708339416) (lf 136905708339416)) (lf 139646432870411)) (node (node (lf 6644097059) (lf 6845890612) (lf 6644097059) (lf 6644097059)) (node (lf 745555) (lf 828753600296828940) (lf 745555) (lf 745555)) (lf 3178785) (lf 6845431832))) (node (node (node (lf 1597603) (lf 15704342582) (lf 1597603) (lf 1597603)) (node (lf 1581201) (lf 1116998268757999680) (lf 1581201) (lf 1581201)) (node (lf 59930162274341) (lf 891795194960723990) (lf 59930162274341) (lf 59930162274341)) (lf 3309929)) (node (node (lf 647199) (lf 105557411659816) (lf 647199) (lf 647199)) (node (lf 106115691389089) (lf 9372063010803357253738) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114718443) (lf 882796791798988838) (lf 17114718443) (lf 17114718443)) (lf 1105974)) (node (node (lf 48930482233367) (lf 1026915279752085548) (lf 48930482233367) (lf 48930482233367)) (node (lf 128107668906181) (lf 101164197216264) (lf 128107668906181) (lf 128107668906181)) (lf 140204310388927) (lf 1116994971498381370)) (node (node (lf 125905692565637) (lf 1026922976333217846) (lf 125905692565637) (lf 125905692565637)) (node (lf 12618104422856315781142) (lf 828750302298767380) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3424565) (lf 1144019866924613656))) (node (node (node (lf 13221568645) (lf 128655746220096) (lf 13221568645) (lf 13221568645)) (node (lf 11437260579116744491030) (lf 9372062992111659581512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3539315)) (node (node (lf 7600842271574581133446) (lf 1116994970222805032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8338874188302428700867) (lf 828743704423596040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987)) (lf 16644137080)) (node (node (lf 6375612447) (lf 136347495350324) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576127045770) (lf 8191246156226359771144) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3547567) (lf 125353386082400)) (node (node (lf 11208507526) (lf 6845792310) (lf 11208507526) (lf 11208507526)) (node (lf 66526426865689) (lf 8560036929110215540756) (lf 66526426865689) (lf 66526426865689)) (lf 3547567) (lf 1144039658134208536))) (node (node (node (lf 1122313) (lf 16643981396) (lf 1122313) (lf 1122313)) (node (lf 105015911211163) (lf 1117021358502264916) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500509225) (lf 1044923081460154400) (lf 66527500509225) (lf 66527500509225)) (lf 3506557)) (node (node (lf 1812127763) (lf 1144039658134208552) (lf 1812127763) (lf 1812127763)) (node (lf 927851487757353094) (lf 675614716265152520) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121147447) (lf 1044957171689521246) (lf 8121147447) (lf 8121147447)) (lf 136348770959400)) (node (node (lf 14966841503) (lf 1026930672914726964) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 3244303) (lf 442392)) (node (node (lf 8633859947400709554314) (lf 136347495743542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510338139) (lf 8781541973183208931348) (lf 6510338139) (lf 6510338139)) (lf 3244369) (lf 11543150636)))) (node (node (node (node (lf 1204357) (lf 835636) (lf 1204357) (lf 1204357)) (node (lf 1958063) (lf 105559156752448) (lf 1958063) (lf 1958063)) (node (lf 6778806307) (lf 7305658333195195957270) (lf 6778806307) (lf 6778806307)) (lf 3408225)) (node (node (lf 1663115) (lf 136355146301546) (lf 1663115) (lf 1663115)) (node (lf 140200551866543) (lf 128649974825056) (lf 140200551866543) (lf 140200551866543)) (node (lf 129207784521898) (lf 828755801064947750) (lf 129207784521898) (lf 129207784521898)) (lf 9328820248)) (node (node (lf 2080579607) (lf 864785692092792876) (lf 2080579607) (lf 2080579607)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (node (lf 1040507) (lf 1044953867785797712) (lf 1040507) (lf 1040507)) (lf 9060483126)) (node (node (lf 15235063971) (lf 125351171489844) (lf 15235063971) (lf 15235063971)) (node (lf 48933972254741) (lf 5682272796012252938260) (lf 48933972254741) (lf 48933972254741)) (lf 3309861) (lf 125351036878872))) (node (node (node (lf 1409359877) (lf 109963645616186) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 109957605916744) (lf 3959857203) (lf 3959857203)) (node (lf 107598678076771388835266596) (lf 909809593470238742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 1187975) (lf 6845530152) (lf 1187975) (lf 1187975)) (node (lf 4765294659) (lf 1044925281758674980) (lf 4765294659) (lf 4765294659)) (node (lf 1144045712696787118) (lf 7969885243834116915238) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1106004)) (node (node (lf 48929945329673) (lf 94564845879340) (lf 48929945329673) (lf 48929945329673)) (node (lf 1044953874296258756) (lf 1071957875511640072) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 140204243271870) (lf 105562176749632)) (node (node (lf 125355399856260) (lf 105558753935414) (lf 125355399856260) (lf 125355399856260)) (node (lf 8120901717) (lf 7969714097152671875092) (lf 8120901717) (lf 8120901717)) (lf 3359031) (lf 125351037141016))) (node (node (node (lf 11074183301) (lf 13422510152) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503480342) (lf 128649974726740) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 108203214782563847118569510) (lf 101165807829024) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424633)) (node (node (lf 5435957261) (lf 125351037141032) (lf 5435957261) (lf 5435957261)) (node (lf 11953940559313576148996) (lf 666607517010395144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859795) (lf 108863999836230) (lf 1859795) (lf 1859795)) (lf 9328574504)) (node (node (lf 4228112407) (lf 1116994970222805044) (lf 4228112407) (lf 4228112407)) (node (lf 1613965) (lf 1044909887320621064) (lf 1613965) (lf 1613965)) (lf 3227913) (lf 139646433230859)) (node (node (lf 57727112241189) (lf 6443188278) (lf 57727112241189) (lf 57727112241189)) (node (lf 16644776136) (lf 101165002522644) (lf 16644776136) (lf 16644776136)) (lf 3342661) (lf 442408))) (node (node (node (lf 79791760533807327459983364) (lf 835674) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 104466155389082) (lf 6845890650) (lf 104466155389082) (lf 104466155389082)) (node (lf 15638241481) (lf 7305658340891777351716) (lf 15638241481) (lf 15638241481)) (lf 3408255)) (node (node (lf 14161191059) (lf 94561624293420) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 8781325793804024987656) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 8781650082664010203198) (lf 974951) (lf 974951)) (lf 9060139060)) (node (node (lf 10625612834976808763408) (lf 6443139124) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14966972615) (lf 666609716033650700) (lf 14966972615) (lf 14966972615)) (lf 3195157) (lf 737304)) (node (node (lf 1351139264859291684) (lf 864793389479493690) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8523604059) (lf 8191327227616722354196) (lf 8523604059) (lf 8523604059)) (lf 3391829) (lf 11543412780))))) (node (node (node (node (node (lf 548869) (lf 128654404042796) (lf 548869) (lf 548869)) (node (lf 95119165653132) (lf 102261427224634) (lf 95119165653132) (lf 95119165653132)) (node (lf 139652943691934) (lf 7010483406417541988374) (lf 139652943691934) (lf 139652943691934)) (lf 3359063)) (node (node (lf 900799099506311300) (lf 835680) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 69823350956091) (lf 1117018059967332442) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030211084363) (lf 101166076264484) (lf 61030211084363) (lf 61030211084363)) (lf 9060139019)) (node (node (lf 46732801122323) (lf 94564845518892) (lf 46732801122323) (lf 46732801122323)) (node (lf 48933703852103) (lf 720650712538939400) (lf 48933703852103) (lf 48933703852103)) (node (lf 13872496543863466164312) (lf 1044942872669454404) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 9060483124)) (node (node (lf 105563922088080) (lf 139646433132596) (lf 105563922088080) (lf 105563922088080)) (node (lf 12396644407632502259728) (lf 675616915288408076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293463) (lf 16643981336))) (node (node (node (lf 1335431) (lf 12885426230) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 105559559454784) (lf 16040452263) (lf 16040452263)) (node (lf 15772442819) (lf 891813891356016662) (lf 15772442819) (lf 15772442819)) (lf 3391845)) (node (node (lf 11610988677) (lf 94563637493800) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287591070) (lf 1144050653250650208) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1957999) (lf 101166210482214) (lf 1957999) (lf 1957999)) (lf 136348502523928)) (node (node (lf 86871553228934) (lf 94564040474668) (lf 86871553228934) (lf 86871553228934)) (node (lf 99135754527523827993837576) (lf 8560036922513145774088) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 208915397509228) (lf 136348502523958)) (node (node (lf 1351717) (lf 136347495743540) (lf 1351717) (lf 1351717)) (node (lf 12544308436063486509076) (lf 7231799298206673846292) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326247) (lf 105557411676184))) (node (node (node (lf 4630618117) (lf 139650460008506) (lf 4630618117) (lf 4630618117)) (node (lf 102266595197074) (lf 1144024264971288648) (lf 102266595197074) (lf 102266595197074)) (node (lf 125909249589412) (lf 828753601236353050) (lf 125909249589412) (lf 125909249589412)) (lf 3342703)) (node (node (lf 1433739) (lf 125351036895272) (lf 1433739) (lf 1433739)) (node (lf 14161584323) (lf 6124949611188743929864) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 1044926379995037734) (lf 974931) (lf 974931)) (lf 1106016)) (node (node (lf 85232590957989897410068490) (lf 9371999926323713490988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12175256455500754599946) (lf 7305793433487435923464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3195139) (lf 9060483156)) (node (node (lf 56628540203047) (lf 109956800512054) (lf 56628540203047) (lf 56628540203047)) (node (lf 8120901705) (lf 7305649324896429572116) (lf 8120901705) (lf 8120901705)) (lf 3391803) (lf 6845841432))) (node (node (node (lf 188423) (lf 136352864600136) (lf 188423) (lf 188423)) (node (lf 16644571321) (lf 136347495694420) (lf 16644571321) (lf 16644571321)) (node (lf 57731273498665) (lf 7969876233336327274528) (lf 57731273498665) (lf 57731273498665)) (lf 3187075)) (node (node (lf 1187981) (lf 136347495645224) (lf 1187981) (lf 1187981)) (node (lf 15369543813) (lf 6051207670890045292552) (lf 15369543813) (lf 15369543813)) (node (lf 958565) (lf 111063023091786) (lf 958565) (lf 958565)) (lf 5637472263)) (node (node (lf 12819112095) (lf 1026926274868150324) (lf 12819112095) (lf 12819112095)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (lf 3195149) (lf 139647037456486)) (node (node (lf 1400875) (lf 6845890614) (lf 1400875) (lf 1400875)) (node (lf 52232909840411) (lf 7305793440084505690132) (lf 52232909840411) (lf 52232909840411)) (lf 3457353) (lf 737320)))) (node (node (node (node (lf 548875) (lf 12482723892) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1116994970223116346) (lf 7449468971) (lf 7449468971)) (node (lf 53332689952801) (lf 8191075027137100775446) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 106507) (lf 15301656676) (lf 106507) (lf 106507)) (node (lf 69823216672815) (lf 1117021358502264922) (lf 69823216672815) (lf 69823216672815)) (node (lf 109412288167125515646877738) (lf 882795692287361060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1138712)) (node (node (lf 10000416900) (lf 94563637575724) (lf 10000416900) (lf 10000416900)) (node (lf 48933166964745) (lf 828752500516749320) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905775456473) (lf 972886377069412422) (lf 136905775456473) (lf 136905775456473)) (lf 136348502523956)) (node (node (lf 2617548835) (lf 128649974726708) (lf 2617548835) (lf 2617548835)) (node (lf 1513262256791027728) (lf 693631313797922828) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3277083) (lf 105557411561496))) (node (node (node (lf 1597579) (lf 786486) (lf 1597579) (lf 1597579)) (node (lf 12953428113) (lf 1144019866924826688) (lf 12953428113) (lf 12953428113)) (node (lf 59930162520101) (lf 1044936278686892054) (lf 59930162520101) (lf 59930162520101)) (lf 3359079)) (node (node (lf 647179) (lf 1116987273641295912) (lf 647179) (lf 647179)) (node (lf 175926223028256) (lf 9371999957110039068772) (lf 175926223028256) (lf 175926223028256)) (node (lf 13503584176538449985582) (lf 1071957877524906022) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1105972)) (node (node (lf 13745439023113) (lf 1116987273641623596) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107668906183) (lf 855785093397463048) (lf 128107668906183) (lf 128107668906183)) (lf 14093884496544902529086) (lf 102263910203450)) (node (node (lf 55528894341157) (lf 900822184887795766) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570617367) (lf 8191029990041315360788) (lf 5570617367) (lf 5570617367)) (lf 3440941) (lf 1144016568389681176))) (node (node (node (lf 9463472261) (lf 12885688384) (lf 9463472261) (lf 9463472261)) (node (lf 11363716796102272647188) (lf 1026930672914923592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029942616103) (lf 7969732118148251156512) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 1433759) (lf 139646432886824) (lf 1433759) (lf 1433759)) (node (lf 15235342531) (lf 5903624711100845686792) (lf 15235342531) (lf 15235342531)) (node (lf 1007667) (lf 104465953325118) (lf 1007667) (lf 1007667)) (lf 835595)) (node (node (lf 2214846491) (lf 125351036895284) (lf 2214846491) (lf 2214846491)) (node (lf 13893198019) (lf 7453376393276635529224) (lf 13893198019) (lf 13893198019)) (lf 3416479) (lf 136348502523988)) (node (node (lf 88859811120685952352403462) (lf 6040485942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526963769429) (lf 7305658332095684329492) (lf 66526963769429) (lf 66526963769429)) (lf 3408193) (lf 6845890584))) (node (node (node (lf 1237127) (lf 15301640276) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957909034) (lf 1144039658134208596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66527500738633) (lf 8191246169420499304480) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)) (node (node (lf 1204243) (lf 136347495694376) (lf 1204243) (lf 1204243)) (node (lf 6912811079) (lf 7231799291609604079624) (lf 6912811079) (lf 6912811079)) (node (lf 8523817079) (lf 999917876880851032) (lf 8523817079) (lf 8523817079)) (lf 9060532264)) (node (node (lf 14966579355) (lf 109956800512052) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 3326221) (lf 327704)) (node (node (lf 102815948431523) (lf 125351171489846) (lf 102815948431523) (lf 102815948431523)) (node (lf 12765696389844702937114) (lf 7969885233938512265236) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3342667) (lf 15704342568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433771) (lf 900825485033406528) (lf 1433771) (lf 1433771)) (node (lf 1859683) (lf 738672807629848598) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 1155211) (lf 15704342630) (lf 1155211) (lf 1155211)) (node (lf 140200686117051) (lf 1053967664244621408) (lf 140200686117051) (lf 140200686117051)) (node (lf 130857656139978) (lf 1044925280483409956) (lf 130857656139978) (lf 130857656139978)) (lf 9060139032)) (node (node (lf 1220740) (lf 94564845535276) (lf 1220740) (lf 1220740)) (node (lf 44535120437257) (lf 6272640657369000624136) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905708339384) (lf 8560262136579375169606) (lf 136905708339384) (lf 136905708339384)) (lf 102263909990454)) (node (node (lf 11208532131) (lf 128649974775860) (lf 11208532131) (lf 11208532131)) (node (lf 6107586627) (lf 101164465651724) (lf 6107586627) (lf 6107586627)) (lf 3211553) (lf 94561490010136))) (node (node (node (lf 7158066364012550996100) (lf 16643981366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564794618000) (lf 1144019866924875840) (lf 105564794618000) (lf 105564794618000)) (node (lf 107598678076773038304280644) (lf 7969885235038023893014) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342697)) (node (node (lf 647215) (lf 5637570600) (lf 647215) (lf 647215)) (node (lf 12953575585) (lf 675621316220600340) (lf 12953575585) (lf 12953575585)) (node (lf 17114718415) (lf 7969876236634862157862) (lf 17114718415) (lf 17114718415)) (lf 1138742)) (node (node (lf 48929945346057) (lf 1053936877918961708) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502109321) (lf 972878683709308936) (lf 119310502109321) (lf 119310502109321)) (lf 140204310257855) (lf 1144016569262653498)) (node (node (lf 94569074278532) (lf 102261426962486) (lf 94569074278532) (lf 94569074278532)) (node (lf 1777753) (lf 7010483405318030360596) (lf 1777753) (lf 1777753)) (lf 3473717) (lf 109956800512024))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578662) (lf 6443188308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 108203214782563847118798918) (lf 747685504442744864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3252619)) (node (node (lf 1187857) (lf 1117002666804314152) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 7010429355525432049672) (lf 1613893) (lf 1613893)) (node (lf 111830139851395718072385586) (lf 107764488208452) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 17046757502)) (node (node (lf 2080595991) (lf 139646432886836) (lf 2080595991) (lf 2080595991)) (node (lf 1663173) (lf 8560181037701221892104) (lf 1663173) (lf 1663173)) (lf 3383707) (lf 9060532320)) (node (node (lf 11678310534) (lf 128649974677558) (lf 11678310534) (lf 11678310534)) (node (lf 66526963769417) (lf 855785094202769428) (lf 66526963769417) (lf 66526963769417)) (lf 3195205) (lf 139646433280024))) (node (node (node (lf 22541666164741) (lf 17046683732) (lf 22541666164741) (lf 22541666164741)) (node (lf 102816351084699) (lf 1144042956669141076) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196222757368004680) (lf 8560262115688654241824) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539325)) (node (node (lf 10134659219) (lf 1117021358502264872) (lf 10134659219) (lf 10134659219)) (node (lf 109964519030918) (lf 7969669054559328321544) (lf 109964519030918) (lf 109964519030918)) (node (lf 8523800679) (lf 1071984267011932264) (lf 8523800679) (lf 8523800679)) (lf 139647037456424)) (node (node (lf 8191210140627843104918) (lf 1117002666804314164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (lf 3260687) (lf 12885426200)) (node (node (lf 8633913991695816810634) (lf 139646433280054) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 69825498701915) (lf 972858889278717972) (lf 69825498701915) (lf 69825498701915)) (lf 3293521) (lf 11543167020)))) (node (node (node (node (lf 1335429) (lf 15704342580) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 1026926274868314176) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 747680006884605974) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 1155085) (lf 139653681234026) (lf 1155085) (lf 1155085)) (node (lf 140200551866527) (lf 136347495743584) (lf 140200551866527) (lf 140200551866527)) (node (lf 1071985919098699946) (lf 855785095410728998) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060483096)) (node (node (lf 3691192343) (lf 900814489111822380) (lf 3691192343) (lf 3691192343)) (node (lf 57730333810761) (lf 7453232278088559411208) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007723) (lf 1044957166320730192) (lf 1007723) (lf 1007723)) (lf 125353386082358)) (node (node (lf 11476983971) (lf 1053967664244621364) (lf 11476983971) (lf 11476983971)) (node (lf 12544308436063486623812) (lf 5903633724897170210836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162407) (lf 128649974415384))) (node (node (node (lf 2483101701) (lf 12482986042) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 1026930672914825288) (lf 3557187619) (lf 3557187619)) (node (lf 128108474179749) (lf 972859988790345750) (lf 128108474179749) (lf 128108474179749)) (lf 3457387)) (node (node (lf 1302673) (lf 128649974415400) (lf 1302673) (lf 1302673)) (node (lf 5033730115) (lf 101166210785318) (lf 5033730115) (lf 5033730115)) (node (lf 1958121) (lf 8560181054193896308774) (lf 1958121) (lf 1958121)) (lf 688139)) (node (node (lf 48930482233353) (lf 1053936877919010860) (lf 48930482233353) (lf 48930482233353)) (node (lf 1044945627757707400) (lf 7453340364479616499720) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204243140798) (lf 105562176798784)) (node (node (lf 125355869642884) (lf 105559156588598) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973385241) (lf 8191075026037589147668) (lf 5973385241) (lf 5973385241)) (lf 3408183) (lf 128649974677528))) (node (node (node (lf 13221666949) (lf 13422559304) (lf 13221666949) (lf 13221666949)) (node (lf 1573049) (lf 136347495645268) (lf 1573049) (lf 1573049)) (node (lf 108203214782563297027211302) (lf 972878685319921696) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3449251)) (node (node (lf 2214731785) (lf 6845792296) (lf 2214731785) (lf 2214731785)) (node (lf 125907571876035) (lf 7969660047360073564168) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859763) (lf 972886383511928902) (lf 1859763) (lf 1859763)) (lf 102263909990440)) (node (node (lf 6375596055) (lf 900825483422728244) (lf 6375596055) (lf 6375596055)) (node (lf 13557596300) (lf 8191327221019652587528) (lf 13557596300) (lf 13557596300)) (lf 3260681) (lf 125353654534244)) (node (node (lf 57727112241161) (lf 125351037190198) (lf 57727112241161) (lf 57727112241161)) (node (lf 1777864) (lf 972878684514615316) (lf 1777864) (lf 1777864)) (lf 3162439) (lf 12482723880))) (node (node (node (lf 79791760605864921497911300) (lf 15704342618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816283967642) (lf 128649974775898) (lf 102816283967642) (lf 102816283967642)) (node (lf 136904835899593) (lf 747687703466000420) (lf 136904835899593) (lf 136904835899593)) (lf 3441023)) (node (node (lf 10403111059) (lf 900814488306352172) (lf 10403111059) (lf 10403111059)) (node (lf 44535120453701) (lf 6125012661583527231496) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798647) (lf 891820483728162884) (lf 7986798647) (lf 7986798647)) (lf 102263641554996)) (node (node (lf 10625756950164884619280) (lf 125351037141044) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16040714439) (lf 7969660049559096819724) (lf 16040714439) (lf 16040714439)) (lf 3227925) (lf 786456)) (node (node (lf 11611234469) (lf 864793389882146874) (lf 11611234469) (lf 11611234469)) (node (lf 105785658228184424664121374) (lf 8560289130689348747284) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424597) (lf 11543461932))))))
set_option maxRecDepth 524288 in
private def p21287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c0fb408b80da022a054c0970151049e0378126810f01b40434d2f813234ba0a4c09902910bde03982f685f301cc17c4d558596355271ec0531a81021602a808483b301c40ec4e3b812203cc0a14e3982ca04aa152c06f02ca0a9271bc5f107150bee03982fa9c6b05a42034d5f9abe101a2d5c4b50a81163e2d5858e8bdf172c2f74e3381e204b40914e3188220e1a717c22703a115de0368053010d02e62bb80b89b73013c0368db89acb014c6b2454d81b61532716c333010d020e0758027003e020a41dc825051620ea152c127003a0a92046c0550119160632185809c5737042ac454b80ca02542a58e169c530ae40c44dcd9b9a02e22f5c6690bd5389e04d821701a915c603280b90ae2199c2ac807f000a3832712c23301a90d5604e83549c4701c410c80d49c430c5c1c3458784a6161a70fc2230979387610c81d780e2075a2bcc0b90af2386e30c86450961385e1b180650582385a70cc0651c2f0c2c1794d9d817236742b845758aea02e270ac37b097915d62ba855d00fd15ee2bd80b89c27033c06581d69a77103c69d45df9b3a177a708c55d0be9383e2b880b89c1b06fc0e5464d8cde193426b4e0b80ca076c01f807a9bab00ec0504db7881e0e322d2c52b0961161e03285870c3216940e48011000a36da2c3c0650ac2161c6ea4dcd9b9a07322e4c6430b9136f600b80b91b7a151a704c21d097904a603781289c0f01bc0b981269c0701bc07b8e028bb3195c2ec4e0580de380e0b281268bcb172c2f2420380b2080c700c199036d15ce2b980b89b7f09b405c8dbf028537fe15c82689a7702e41c68d3b0ae137f610e84c09bf714141324df9872a0fd41f641d380e2074a6fbcde303c616a43304de389ca378a2e3c66f0b8d16ae32185aa9beb08c40db4df38bf2172c2b745a380ba043a102c09701ce08142d14df18cba17426f7c81f0f0b1e1408488729bdb14246f5c5270cb619bc3364de98b6e16a632485a89bcf02fc0658dd29bcb01bc07b81288aa7154c30141d38432074a6b6cd6d0829378e27785088c2319bc308465d8cbe19726f0c5790171377e30686230d0517f633785fc9b2f13ac11e824c8b8b0ab46cb85c48a6313e41fc85309bbb08f4125454f8a9e149a6edc4631a6919e633d86791b3d049603781710249022602980888b43195c2d04dd782e204aa2ccc5990abb195c2ae412b80de04aa6e8c67b0b89159e33485669a6f135c2938d370c9536ce26b8db30c4937366e885a08b3f01a46eb454d829e02e405185710cce15922a5c5e5017215342bd45458b3e16942a2854b0ab2178c6e64dd98aea02e26e6cdcd00fd178632b85e09baf06440e54dd580f6000c0914dd380a2020a6e7cdcf0171374632b85749b9f15dc6ad81229b9b001c17949078952241a2c1c6670b05372e03d8dab817236ac2ac4dc9844a074603881d09b8f190c2c745978b2e167a6e2c1570245370e333859e8b1719a42c54dc18cce177a6dfc58b1b7b19a42b94dbb817e08da6dcc0e50105168e02c80a88b0b161432185a29b6f048c03d8db58b06165e33385588afb165c334857c9b6719ec3254d53813a354a6d8c54b0b4936be33e863b8cde18ea0dfc5a50172152c2bc41b98372007c0df414b8132052a6d6c3371a8136ae333857083a7065c0e94da989de14bc6d3cd330a0d369603982c305ed19ae0108035036d155e27b852f0cf2155c2e1c66b0a4d0a96074808285470a9406782a28aab15542e14da38342068c2714da1838a30822a9c5530cc5367e2778d8e9b0b36142e245b38cde16ca2a8c65d0aa217441564d9d8a8a17c41c44d9b89fa0bbc1d94d99833a00da6cbc5570b99365627d85309b2705ec15745bd8cf616f26c8c4810981363e28e85309aaf09342dac5271aae16d2285c4e50a1534661e082ef1a31363608f82589b1708ec0e282568c9f193c26b45ff8cbe17fa6c4c5030a79183e33d860e9b0f183c6c2c67b0cb117062a885c104b1360e26b86130cbe193a6c0c3b31aff17ec303c67b0c0d35f613d827d048607d26bdc65f0b6935e611a822d01a935de0188033085135d60d2822303e935ce28083c5023e0ed26b8c22103e535be2098d6d8cba197c30f4d6b89d20eec1c8839e9ad3066c0cc827e9acf09ec13f809b033208840fa4d6580da03ac041408980da0cec0444d63813a0ddc1658354861b0c345ad830916a50c366ae8b5d061a2d426b0c0bf0186100a6afc0c301a2060a6aec31f060e2d5a17ac07305e9356e32185849ab3149c3148d578cbe19c20cec19b033a138a6aac07306ee0bd26a9c37906a9354628184009a9f144c1f24d4d898208746a5c38101a92fc65fe8baf075a2fc26a4c3630715351e0748d4580da020a042c0e900da0cdc042418b817a032c0c34185831602fc0c24d438a0614626a0c06d01d6021a69fc06d0672021a69ec3870bbe34ee33385f0880b05a40c14401880a03442004cfb8a4e0ab4336866f0b9d153e33885510b6a19b42a7865b19f534e6293860f1a6f19ec3354d3589ca142421c865b0c4f19bc3134d338cb234c633d86789a5f040c0a44cfd89ca13d42854cfb8a1613241254cb18a460904142826e843f33f467d8455196107660cf821f03b134b629083f5072a0faa50bc3c3078e285a695c3c31a530f1c4e44d27946a0f0450c4d25838a078a283c4e50a0d) (ReplayFast.packedGroup 6 0x3c0e20185409e030b8c2204eff894e0a0c29e4efd894e14f277dc0970036026c01681bd040d3be621c8ef78c5616da77ac23b04993bce30c8de09de335ec6ee4bb7835e34d25d1c65b0b6637725cec41b08711cbe1e8870387260e8234ec6b90d3a1ada35cc68f0d660424360469d8d7200ac00d810f1dce026c04c869d0e5e1c0c120824d0b6216f4280811f173a096235cc02b0036043c063802d03a202ec6a28ee70136026435c868f0d66090412685b10b7216f43018ba3176e3bc408f8acc9de30904099813f173a096426383a0976f2ecc5cf825305662eda5d1c0bb018a060a5cecba304da2e726c6c5011b193bbe1c883bf07413bb61d08eeb849a3ba62dd86049dcf031401581269c570dac7154e939d261232772c09d0136398a137c52304dd3b8e27a8ee28b83170433f4edf8b763b7a771c2590a1615562aa86649d333a643294ee189ca141c32d86270c46132c21c4edf8cca14222abc51d094612a42ab426f894607a42e18dd104dd3b7669683c307ea184476dc61d0829150e034818f0a8539161618e449db308440b08dd898d33b64205841118d13b66684840f18cd3b5e076816901a93b5666c831719d13b4e1bf82f89da3085c0ff8ecf833207ca33cc6790cb110f620d843c9d9b2dfc09b8b6684bb097c28c425584aa132412e4c3386420c5c6194ecb84360a82764c21b046d3b1e70883889d8b18843384e438096390a761c489095d3b0604d822101a93afe07880f516d13af61b9844d05e53aee0b580ff024d187e0b6827504420a82181c4130c3a187c2fe865d074e0e8418184c70a0d3ae61468cfd1a66363a75bc41908713ad61c883b9074118be31786249d6711c42834111822e00740884eb18c5218f2757c23b0b76092a756c3f708293aae23e84409d53195431f848e9d4f07c413f4ea58842125a751c28304f53a862968e9f894e13021f7c3f707dd3a76331850a9d37024404a83f10726184c74cc5ff07413a5e277850a9d2b109421180369c4b08ac7124df189720352157cdf1055d3a4e31f86549d230a0c1574e8f83e21262746c42108853a2e6f585069d1307c413c4e87896a14f2742c65d0c793a0e6f5850a9d0337e473fc6131cfb197428543f187260fc273dc01d036d39e6161832905e9192e22c86330c95017602e81bc9c570b04188866985e638ac03f40a18086019c06d80a10cd2160c2b24e7780820c141798e2b00f939d601281489a7f03ac02a8d3e9ce7057412981229ce300cc17d418181da0602166c2cf059a138a6dfc093041a36fa2cbc597039539be25b853a9cdb063c7058597039139ae037817101a9398601d83171cc139a6190807d0ac617e41c64e67803a3512732c4210881398e25a849a9cc3357403e4e5f82ea0a826a5c1751a95397616382e89cb70df417d4d4b8452352a72cc37d05f1395e210849c9cab15fc2b44e53858639461be82f49c9f15a40514e4d847a09ba1c7c5f9071d392e01a81bc9c93092c2d985cf0559391e208817e9c8b0cac17a45858b0a073a721c39d0219390616182fa9c7f009c0db4e338aba01fa716c37f1c430b0c17a4e1980a63512707c4511c1b0af41794de786fe03526eac539080d374e29c8229054d373621f82e88593183432842c785920b1c2714dc586d20e226dbc5bd0b6136a60288d4481ef03dc6f381269b2b03dc0934d5d8ab6159c0514d27865e0be250bc1331b8919ee17e83e28b4b0dd42d2467780d2383233ac0691b99152e1b5854a8a8b01ac2a2467381c23882337c3671b6d0c36230830c8cdb285c693466982a238ca333c0731c59197e1b28e188caf023c6ea464f8a3a36a2324c51d1b29191e1908d5c80ff019403f407b80ca01ea03ec06500f9020603280808923147c248448f8a3e123a246c51f0919122e28f848a87df14841f743eb8a420faa21dc4e7087510f6273843c828702440a141c980d207220f5c09303d505160488144828f02440a342f380d60bca050c08f01410d2604a8348839f01a40e741cb80d2072a0e6c0690399048e0338122868f02541a3434b812a0d2a051c08f0145093e275824e849b13ac126425189d609421d1c4e907450e9e27483a6874b13a41d243a189d20e82125c4eb04950d3604a834c8a131394284452d8a3a14b2137c52304dd0fc629083f087db14841f642718a4609c2286c4e50a190e7e274839e8a5f1474297443789ce10da21cc4e7087119160378dd28c87197c32746318cbe18c2305c65f0c1518a632f86288c4719bc33640178cae005a2bfc6570afd17a63338e0e8a87199c2a145d58cce17a22e9c5d50ba516ee2ea85ba8c43188c31046178c46185a306c6230c19180e31186028c7f192431f46338c9218ca2f3c6490bcd18ae324862a8a9319ec2a446398cf618e2317c67b0c5d172e2e586468c6f172c31b461b8b96186a2fcc5cb0bf117762e585dc8c33186432246358c3218d22cec6190b39166e321859a8a8f19a42a345d78cd2175a293c6770a4d19c633a85268cdb19b429346558ce6149a329c6710a4d135e32a84d68ca3194c26b464b8ca2135a2a4c64b09ad005e2a480168a8f151c00b45438a86005a6e2c0f500ce371271dc14f1c7537762758ddc9bf314846fc45318a3a14c26bac09b1ae935c604d8d7083ab01c40ea41f9813607e20f9c09b03e507d604d81f483ef)) (q (ReplayFast.packedGroup 6 0x2b6c159845115ae2d961298720964f009400c811300de01b438dc6bd1599046e037806d02362bea36dc0250032044c03781df02362ec415c81391821047637686db198a1ba208dc0250032044c039806d023a046c5f9812f16ad0476038806d17aa04bc593411b86ca3ce40128019022601b40318c7d023e047408d86870e361c8408481c303820bc457180e100ee36f23a2c71f076e145c2768d1116262f4c3a28b4388a233d23a2c7210e9a0e4408f8cc68dcb1aac372874516ca0c2418582ef00de01b457d8071164e1c8412982b316852d96039807100da2d9458e8b57182a077463f8b10982b01b4039806f1e6e2bc25b2c07300de0c8c03c8f3918751d16355806d0a2e3444589830b06122d92372c71900de01b408f80710dca1d1460d8c2515d2078463f8c148e8b1d14372471f80e601bc0368f4519261c7c1a085150d321c64688811f18891c7e6498c190d3211ec38f4c199e8a11fc38f86bb19011c7e7a08f350e3e3d1400c80271e6606f460c82b9184130660ed82b918313d066498f429e7f04241d34f359e8a097c7a0471f99263d1406580bd00da2d7c79f8d110a2a1c7c0c48b0909021ce238fc06f00da2bdc79c807100da2c8c0378af70032009c79a81bd162a0acc5a082530dfa06b438f4c939e8a1aac7a68f3f1a22310428a8c93056612fc6c44c93819602f403980710032009c0c48f5106163d2c65e8c930d213d4617e807300da2d4c79e80cb017a06240368b0900e62d4c1778c349e9f1aec65e4f4d80e601b45af830b1a293d2e039806f061630dc0998c6c9e930e441cf4c9388f6076c0de8c929e8701cc0368f430dc9392611d8e489e8f11ec1744e77857a39da7a2c07300da3cec7a1c48106813cd623f8f3498fb1bf40e2870c98e73bdc1254c5980e601b45b1845516a5310606680cb080d1aae355825f1e853066037806d18322c540998c4e984301c4037806d164630840998c588d5731046888f430d5601c4037806d0a2a31cc63e8b23184211ec640813305723162640c6950d2201c400c8027037a1a840d68c8098fb01cc038806f0032009c79d847f037a3d1434886950d4206b460a83ad18f93d1600c8027037a01c403783c50e3a1bb43838755023e06b460a4c739e8a31ca79dcf3b078a0f243a14f3b8d3e0f0434c4d11819a032c79d4c738d5601b45ad8f430d5601bc61f82b918e604cc35d4c418d56346c0378d1118813d1635d83c50e3a1d5c0e286ec8d771a4435d86969a2301cc1d68d1095f301cc037806d16be2be41d68b549e871aac79f806f00e633bc67083ad18593cfe06680cb1e7d3cce06680cb00de3ccc7a081371e7e30b27a0c0cd019633bc79fc5191e77140c2034f33819a032c03685190a06101c59c4df598ae37d456a806f00da38a60968aec9beb01bc62b806d1605315e62b813302722e9262bcbb5025e301261ac73f02f61d5a5ffc0250032044a585c12f18512b86037806d15f22b8458546ab8d161aac06680cb017a101c61a8c5717fe38a46fa4bff8196033420380250032044c037806d17fe2be4570c12d15c12ffe0378bff02722eba6fac06f00da2c2c5ff8c0e99d71bb40bd86e098af1a2c06586ab019a101c61a8c5719d535fe06580bd030533ae06580cd080e01bc7848720998b3cbc36c4bff97a604bc01280191e72044c0ef8bfe97a701c4037806d004a00645928c23025e044c5e94c5780e601c468f8d1108a2331261ac51319d52c4e0398ce0960f0a2c3248685855a174c34247398e861a640bd87388d573ccc289807300de315c35586e5160e3ce461a831118852c1e037806d1e722bd2355cf330a261aac00c80271bea2c4a35dc1c50d451aae3558b070d761a2c0bd86c6960f032c05e8189160d315e7998513076e315a64bc1ff046d2f0635e868a976701c40368bc11766077c5674c5780e601b464b833e8e771a6c3a3817b0e752c1e038806d160e315c0ef8c74992f0b5c64b86e90db63ce42808391198f0ed46bf839e992f2c4c63fc019004e37d412f4b1380e201b464b8cc718fe077c5894cc780e201b40ee81e11641325e038806d16ba331c0ed8c969e67140c28b84810a06145c23d80cb017a01cc66e8f3b03123ccc79ec6a305de1a6279dc06d166a01c4653806f185200640138f3903b6321c11881ba9e731a4479bc11f0db53cd638c8745838a1d12799c06f00da30a459a813318b93cc600c802703790b2627e82c91b353cbe1c88f2d1afe35ca796c1091d693cae19d808a9e53351400f81d09e4f15140e54f25831e084c0e54e33870e039671985f4809f013c0724dad80aa36b2791c37f05e917b606880c3031112b61a484ad0c3217b20a3c3e7028d3c86033815f1bc13c7e16984e29e3b082c0e740e581ca021a2d6c1eb0b5a172c2564ef39de612b2157c2af0a193c6e32a863f0915185631f86149e3318e42d84f1790361e04084886e8d7b1abc08486bc9e2b074401680d49e2713c4283405180a23502788c4d3049d3c3e16c841b086d131e26384c91dd93c360b38ec09e1713bc28342e587ee0faa16fc2df05ca00da66dccdb167a0c1467246c5838a32b22cbc59700fd1ade2fd86070769192e0e2864a8d3b032406284030d6e1a747738f0b0d920fd43624f0b8d1e3c2608f8c2c9e0f120428b4ec59d8a1052782c48107bd19463288603073d) (q (ReplayFast.packedGroup 6 0x3c403d8cdd01c20abc670815f06ce018c06580bd056e061a031c06f00e6309c0388ca300c6333410882530d0e373a157cb6300e601ec0378c271602337423083b700e2328c1f985450dc21d6415782530e390abe0398179199a0adc157873c96031b940398b0116c7062c03d471b8e360c8418d8cfe8e37340418b8d0e83170ae40c5407b8dca009c5b1807b00e60d745b2407b80e600f45c980d91c9e01cc5c980d900e23154082871b007a0bf42ae807b1c16077c6268c710dd22d96631831718d52d8e372802702721a2a5abc4f30766183474e46c7960a1b1a5a1c0191c7d2c1620786e095e3036c0514aef8a520a9a56dc10d0afe1632348c04301b61a42372c02700da01cc0378af105fa3cec5a983e30a8a2d443728d7f16091b96096840f0d3d009e0138adb17fe1b9256ec06f00da2bbc17f8af48dcb01b43728adc804f2d0c18b802700e62ffc5f64b43804e2b6c0398bff17cd009e0138adb060a0ec40378bff174d2b6e01280190226009c56d8b43076201bc5d54b4395b60c2c036802700de0ec45664b418cca143256dc02700e62ffc5f68adb081e35fc5dc4adb80e601b456d832317e62d0c0378ba902be0d9c070806316821cfa5a1c07100e62f3c10984bf17e92d06039808f012a2de41ac8bea964f16ec1284b2389e6142a580cb01061e2c361858ce89603337c57dc32119b92b66187830b062234722cfc20b0b3d2b5e0ed8e6c95a719e46f147638a06145239fc5e91c6d009e5ff80268de706b438346998cb616cc77a4195832a0c841918d16832b343c1928d12804f0654039806d15b6009c3794195832a0c2c1888bfb032a009c182830b0d322fa2379c69f00f21bb234cc6990e3e2f2234cc07117a2076c376419580da0bf42a28f3b07c62b7a0c9c19503261522013c06d004e15141e08bff0cf62b7a2a6c41b094210e221bc0910a99009e34c873f08c21b843b1830f004e35bc2864303883210da02ec2110b0d009e3b1830f060a1cfc18186e10a8a01c40138d030de610fc02e46f38de632540ed8cc28ec70f043708ad28e7f1b8439f876305fa15141f2832515a701cc687476385fa0f04039854507c6345a39fc30f0a8a0bf41f283110dc23472181c6e106061cfc1888bfa8e8b16cc128473f860615140398071179e2fcc0ef86ef08d21bca181c6e100e62fb4370830f05fa0c145f4807117a215143748bc903b60c0a39dccdd0e730c1466b46e9805200646e643038de60c0c374471f887e3cc2370c6e106420bf42a280cd01960f8c2018f4c8e3701cc0378c09025e2ee238cc4ef0a591b861e08073070601b434c8b52856b0ad40c443838a8a0e0c036830906160c1c33d8b608d1314e42604579894637aa1c1c2fd0a8a0f741c14537819639d21c1c30b06120c1c1c183850a8a3d34620806d00e22c8c0378af70a5214dc370853918b21a243b185790a1a05446b646e1897e14f22bcc07100da2c8c0318b6318b2084c2bc453780e201b4591806f15ee14cc29b8c5916ca2d0235bc65b0d5716cc12546a3835a377234cc2fd0a8a0f8a348c0a31caa04322a2c6ab0e3e1514289869105fa01cc036802900321a6456b8b328d330bf4036802900320c2c17f87448d2f047459946918a8a120434c85450902032c34880bd03121c7c2a2851300de1ce438c811f180915162a2868b0d4604bc09980cb0d2202f40c4871f076e01cc036802500320f7c19f82d70d2e1adc0898bb30dd11ade1c883a30bfa3b6a34bc0250032044c5d986ec8a8b1a8c34b80cb0d2202f434581890e3e0edc355807300da1b842a2873902720cfc39d82d70a020e4435b83a28a8b038406680cb00e601c40378c0f18223024601840703be0d9422885450cd21c6c0e54669802a001433446e18d561a8c070869701961a4405e868b03120334039807100de1b846078c111812300c20381df06ca11442a281cd0e37084c1088c130a72301a370c07100de009400c813902262ec45d081df19d51a8e345806f00da009400c86a302261c6a351c0cb0d2202f434581890d4601b45868073160a01c45808451004a0064377874d02261c340848bb28d471a44345807300e201b40128019025a044c5718ad315b6114461a46978d221a2c34b86aa8d4301cc037806d15f60c245784697819602f40c480730d461a843778ceb05de1a5c35d46a1819602f40c480790d7605ec35087568d7701cc0368b0d06122c12350c07300da1a82351c07300da1b8439f80790d4311b41778b568d2f0c8c63846938a06145a348c71f076e01cc036811b0d46144c34886950d2e08ec3498699067e1a6c16b8391073e18142dd869505c61a840d6824a8d271a8c08d86950d221c7c28986ab00da009400c8c7f04621a4c0d4811317822b441918bca8d47046c35d85171a221a8c5898071168632aa35dc6bb02361aac24080730052006434c8ad786160c5c23d82e919a91aee08d807100da1aec58c47459e8e2cc2372c0730dca0c2c18b8be68dcb01cc0368adb05fe2b6236dc06f00da37d208dc11b1e0a1c7a08ec30b062e335208dc07300da009400c86e5067e0b5c3a28113023a046c36d807100de2b5c5d081390572300a56bc133025e0ae45d946db80e201b4012801902261af4569411b8dca01cc03686ab067e0b5c3a2811d0db6046c0128019022601cc0368b270d7a) (ReplayFast.packedGroup 6 0x215c42c8851072613bc20d8d8305c92f9e1fe8cd092d3206440b8edd1041259e2758bfb10a122d661a8969182e22d44b38bbb1031259e5fd89a313422fdc4a748b597ce259c4b28bbb116925a64c18969132e26ac4a989ad17762fde1458ee297eb0d5401982c505a60b441188345028209dc13a8149017e05ac0b181ff088e264c362cbf709d6111c0f384e318fe2fd463f84ed09d600cc010811503ce1b145fd88851a0a344e70f84c09a230fdc58388309a0b2eec230887b11260fc46c385068d8b13ac0f3854103b212fc1308bfb11261fac44786c5106133ae362885298ff21cc276889d11221fbc2388c7c97ef00cc0108115058a0b4c168834509c613b440b88151032208440d87db07e22eec6c38eb293270d540198021022a0b1416982d11ac6079c1a28c0b09c6387c26084810a1e1444043899309d6290e38f8a2317f6296453789d318fe1ef2511c4eb0f0a29945218bf68e7b288c5fd8a1e8e3f13ac6738889061a2fec39e871e99cf300c66287830ef21e145fe87889327305c3cfc4e90f3e2fec4c94cc79daa2cda662cbbb17ed330e1f1866d0e7a1dda64ac3f710fd324e40a881918061dca640c0210379264e4c98c030f3931fe1fe8f0898fb21fc44e83f118e3361c2844c6b986a3136626881e98d32fec4c9448f9d62123a632cc3b18b1318e23d844298b3107c254849098ab06642234c4d97f6206a621c2e3088d1a6634c8cfc8c0b18142dd8ef48d031a0429747a39336300c3d1479f932e300c3cf42e785ce06d42234c4188fa0b8c19f4bd797ae2f942958be0987b19746f14c3b8c8618f261ac4e509d22612618c6230cb6378a613c4eb17f62212186c30d07761ee2610c1090efd307e22886e498331474311865b1e150e9e1d38ee904a1305e4bf8983182b139c5fd4bf58a3e2fd44374a439486147c5fa83c1147d290e1e08a42980b301439e877a982705ec3b94c11838a37da605c5030a7d301e07c8114980b0c341e187c098070f4439e4c0182c6061a5fec4a91a31256e4bf898312b6139c5fa4bfb8a3e2fd62508bf497ef2ef45fb840f17f92fe61d084d504992fd620d8ea897e713bc7414bed9bd614325ddc3b71776102c2088c69073a2efa5ddcbbb1a0a10346324be792d212844b3495b8a46147c4ad48b592d62f9c23888b497d70f341e7897697d3147428f89ac97cf25ac4b4896712da3c2c20d8e85091d2eee1ce8bf9081a2eea3d0c3cf07a21e825e9c0e11c6512b61b784ac97a313ec75c4bcf82b236fa5dcc0e901151b1623586c4976701a476c454b81c2152a5d5c4df04f52e9e10c8f28828f056c0a34b9789423c3a5c9c0dd01452e1e06e8e608cdf038c33741bb80c206ea370c3630dc12d960b7814880b7039c02d4af180862bc221ec4a108792d8e1458648967b05d46e9466781d6199a32bc0d90cad2ce60b78d2e8927124c6ba4b2f88aa19a2585c38104460352582c4550d9d2c061be8e7895df136c13c4aed82123bba56ec4670356129475b4ad9806200740de4acb826601723eacdb500f919a63348f268e9b064478e40a196122b2c57b80a115bd1cf662b8b368e7713f427984f915651c7e3ea8f170f8a0ff45fe430d98ae2bb462b8135160506560ca830c8dd309fc0ff8d668c8f06545ae864716c1065656c8194887f063c10881c8837707fc21f819903751b962778da70a591b8615f83468d8f09fc154404d809a0c5421982dc8d431a8436387f5035a200a363c1a90356206a350c7d90fd606bc3ed467b89b213746d181d480b7080402d80a88a870efc1e283cb14cd14de0758f2a8317022c6a080c3020b008417a407b877a0f0c3a34063847634da013c06f00c60414013807b061e0c2c61f407b80de01b457b830715e9009e037806d020a01ec03182fd004e062c57a8d4f0d41062e18580cb017a01bc0c18c0a804f041403180270cf600f418583110d8e14dc17e807100de062c60f8c43170e30041ab86e9011e2bc40798c3d0a86305a363c35d031519ee082806f00da1b1c57a418b80de2b74182830b18610416082807b0316144c33d46bb87260e7a0c5c18b00c6009c35d812f00e201b437086e508a22c82372c74d02121c32370c06d16b91aee03182fd1e7915962968d330a15062e0138565025a062a2b2c06306160bf4082807b1afe353c35d45438aca0b042a146878aa214321ccc1b7088d0e0e25882b315dd0abe1cc84e2820b009c082812f0d15046e2a286a6820b04141d68062820b041408d806d16122d6c0c5cb050d3d046e0c5807a820b01b4013812d1afe2c2203dc02700da01ec082811b025e04c459b411b820a018c037806d15da0c3c6154105804e01ec036806300de0414576830b16150416013810500f61b6c03182fd019602f41d8818902360f8a03dc06d00f601bc5768063076201ec0368063166a0c241c1871d0a8a1d640368b3900de2bb40388b1904a62cbc569875b0a722cf422a875680f701ec06c8063061601cc39d835d172d01ee0318311061601cc038807b0e76329c6768e0b0e3e321a03dc06306220c2c676855b00f60abc01380630616159c01e835901462e5a157c02700c60c2c0378c2901e201c46538559007a0bf467380950582150c3748c8680f7018c182830b19ad018e372807316c6018c671832319b9018e5b186e5004e01bc0398c27025e)))) (q (q (ReplayFast.packedGroup 6 0x270e23a846911e11c6e38d850a8f9b293c1ed87cc934f0344153499782c6061c4cac149018600cc1aa496b803a00840a480d106a9093e2778e7c844308ec12740298052088227dc4fb051614ba4adc0330042044a110c0cd06a90286050822112b5225e28f841f09e219343cf422189d6079c1a2896d112e2fec437896d0442225c1a281e709d62fec43d8393112a210c11e888f0a3e107c27b8c64912f21cc4b6822110fe079c4b58891113a227c422899508c6225a4cac23110aa0a1c6f18d851c9925ae1c9852109d625ac23084810fde2194448889f108a225c0d682d9047a106427b8db3087525ae4b584c09307180c316422192d6150411081f9006a0d540688231054125ae1bd822312d5256e050895b12db085c0fc81a503320d5c223495b83ce0d144ad84e9189925ae0fc803506a91d1627783cf1cfe232a340cc3d0cfd190627b84a918b2190431f82830d0119061c9851f083e13dc62c863d0c82190c30b82390e8a0fc24b4c50b0cb616cc2fe8bf892cf0edc77649658d6e14324b0c51d18611e7e32d85088eef2ad4547851d0c7507b644e83cf0a16196c30881ec8e8b050413d464b8b86183c1fe83ea8c7734e446546158c2a232a158c4a919b5087e2d8824a83db34b443f40f982121e22050cd6303ce0d141188177018603441b0837b06b60d5c26081ff08c207b410f80a10c8e111c23e841709be0f7407c82b10c9622342488a6714ae28f453184a907fa0f1c372449191ca13bc6f1865b0cb219942fe863b0c0e174c62c8491055a2944295839107760ecc6b582ff1a35192e325874507720f0c4b447458e8a3c2c32d86110c763164696887c8e8b22645fe88668c9721dc1dc8776856319b41588a35146e289c3258a3285631e7c1588f0b0cb6184431d8c591a5a28aa158ca1917fa28e207cc2b1050609ec0a480f904d21e145eb889e8c8f13ac3238bfb10de13ac5fd8885112a21ec2e888928c8f21cc32388888e371d1432d4647913e21fc1c982e50c2619746f1889c814311840c38647116a2584223847d09be19ec1ee80a1130e25f44c08bfd12dd02860508989133626644b989950776192e1fe864a814307ec4118beb0c9e0a0c14589a704f6052400e80f901fe021c0508949060a1c6a4b0cc35182e31a45fd898b134617444d048cb87260b9245ac96312c225944b585d112d9191e4c1898f132e26ac4d685d187260b942778c70843f079c737854109b213b40ec8283088e098432384eb0ba22fec442887b0fd6223c10f88308ba3215415685d10cba142444e464784c2206440b87db103a203410fc3f5038a32aa0f6c46101a2030c0c3837b06c207b46b181e7068a120423d81d90c8e123c27588b512ce2fec43781e709d62fec46583b7054e270c53d8a95153627941fe821e938721844eb889507260fdc17286130c2213e42ff860b0c3a25d61cf83b305fe104a465c975149e29ec54a88cb153525d643083cd112a0fe468a8d1b05fe342245ac87307be222415383b9134e219416c8a85155e2aa41fb88b4891f305c274881f12ea123c40d49a799f2342465b8b9b18ce340c0b0821100d2036c207873e8c8f140c737448f8942106c2478b96832b0654323497597f625d24b4ca4517fa29c2472ca5315022a7c465c3bb07fa12a469147778eee143432d86111a5a220a3bbca9315661ddc52a48b585de34523cfca2f1476286c3bbc2ef07ea345239ec24504f6301c07f826119851cee122873d04f61cec439473d85060ac239dc1410e7631f2327cbeb1046193c4bb8bfd134d193e27785070c9e196c25486111a5a2632325c4a90dc90ac644f82b114fe2a8c1fe8ad28b9b04243bb42b1913a325456941778462079c04e834506aa00a4019802105a20b4c162811517ea08cc0ff8e25088e0ac40bb84eb0c960a0c139829f1e1a138c27685cd0e7a2fec5328895110a21ec4498bbb1061173642a889f055a17442e6865d1a6214bc6c784a70982118428489c31545192e0f3834504f6136c130853f0c9613ac472873c8c97215444f888911961e7c0d6887f07ee322a0bbc3550066008408a82c50052079c1a28c3502ee0a7c7868bf7103d05de1aa80330042045416281e7068a09ec11c84db0a7e05dc0bc896882ef05dc08c88b485630d5416282d303fe111c014809d046600cc010811505a207b46b181e7068a309c32584eb056209cc7868e6b09c6387c26084810a22143c0438a4291f31e145118cc511110ac61aa8021058a358c13d823918fe23e41584a6594c229645378c4b13a523e60f3834511f1275e54489df07f22c1a47cc4eb12ce23965fd88850f3f21ec6888894856321541588a6514ee275c6258a5c856322243cf817911960ac42e88d7b049606b444848cb91f2232c62588e48f3f21943f7879f150a2abc4f88c4b87ee2c1a3cfc2d9035a3244625840f191d192e1aa82d105a6309c16281ff088e08cc0198021022a00a40f681e7013a0d1460b881f0c9609cc73584e31c3e130424085110a1e021c786879e8c972fa40f3827b0472344c274846117f613a445d898b134626744a78393083e13dc254864a98ff12046a2833e984f140c27182730a7d270e1fb8a8e843f0a2c10f473d89d61cf411d8bfb13852fde63488171042208c406881517772eec1c98cfd1b0e0b9239ec4eb184e1cf428f84eb109a) (q (ReplayFast.packedGroup 6 0x13a444881ed156227e45478945083213fc2908393094a018a0f6c579001e13cc0f688908ba3129431141ed868a07b443f8a9d127e17444f445ff931e267c48489ab134a254c2e8c521094a193a2bcc0a10af2153c2c8c00f1169153e007854e8af30284007854f091e13a41a28029094e023c3a4402986aa00d4014809d0a8214ec14e829f09b607d406a899504fd153e14b854103de0dec25c896506a913de50c8506820f18642f140a18142041c00784c6820f041c1a2800f113e1474274888910fe201c44888cb094a34e21d0c109074102860838345001e0284162835506f61304444887f113e227423085d087e3109462a40a1868a13dc050854f128a2ab455184a507e1153e1c9851d09d21d1454b893f094a192a050c51d09d224dc5428a8f14fe129405044f7955e13a454889ad128e2ad45528521094a06bc1e7854e87e313a43a28776820f041c00783f1098f0b141aa837b09210fc61a284f7094215e41f884c7117e1302263c41b094213a423086a10d9610e43128951098d0fc627483f108c23a7c04745799032208c40b86150d9d13de28f84e9110a225443d88f91005131e3ff88e510f50fc644a88e510150e6e20d81ad0871041e2748345020e003c162835506f61304230839b07e2202444583b9098d0fc623e84e907e21d14400885f07a6131a1f8c4e910f21ffc1e784c68737147c274880b114215e432342b1895213dc2964143835634d2083c00f068a041c0a182b10a3e13a41cd89050942170c30788cb11150e6e1c9851f09d213bc3a2839b0942106c2ff86530da234dc1ce862907e10e6e49d84a3077a1b42158c8810a3e13a427782b10942106c2ff86530da20e6c3148643073a0fc6124843c856324d453d84a3079e1b420a1c1430e2a147c27482b10c762662158c7451031050e38a851f09d226240508990820f0d14411893911420e4c28f84e904d62254250808f182a17fc32985c3041e041c32e860f07d60fc41ba815b0286164430c82b1096124e628f84e915062a4c5448939079e12840d7854e92d3042420b4965806a07d24a8c60f1195241e240851a920b147c2748a9912822a1c47cc4a30c7523960d781028bff147c27485fe917f37f470a48b5858a123c1aa48b1835223723d1c0eb174d1e6e0d688b08ebb0fe4296474b93b2243c4e989d508c6128c20d81af09e234d23a4c51f09d2200c44784a3083e3c6a39ec41909e2376a39dc23b09fe152238fc9a512a624244cf81b9117e38740d58467038a320a38ac4a109462412385c4f112a11c260d688a686b724ac1ad892c8e0b0f0c530470188e2236a368c51d09de06d2263c51d09461954263846118322262306c6210c1a180c27c839107f225d2302c6051d691b3e245881c8d97106c25084610872221c3128639091502ae0558cfc8d8b3bac57645ff8942194c6bd865d0bfe094412684d509920e9421985088d6f241c48646878a0614ea320c51f09d6023c32984a71af614ec28189d90c8224ba327c4ff09ce118c6f642b189e20ac2323c89b111a0f3c7894641835e18fe11d824a85a30b4478f4511964e149a287c655098f18fc245449188f61302162c03500420b12247c0d3018608da245c41f0952122a1ccceaf0a4d0b4e2078a96858b0b4c1628398882f131c4b4435b8952023a1a7c28305590c360d68eb68563118c28441b589d63a0a0bbc3b9153103fe19e80550681003e00783451ac608c420b835b06ae081c0d381b505620a0c07f80d102ee0a7c0b6817106aa09fc01982d304720454220846108f611f425f82611c7a143c661830d1c92123c4ec40ff801e08c420b835706b6081c0da82b10366069c1198029013a38942488187069e130401b846108f611f41228e3d04fe301c07f828304c20f746498cc31c9220dc247cd2b0d0d0ac60d38d63068a09e413e81ef0472137c1228997180e11040a4846108f611f425f816b04c20f7471e850f061a21cc60282b111190c361ee848f19ce2234186896511c9143e1ee8815103e22d43d188190c9e300c145879a892302741bd8e24891f227444f86b71bc50ac651e82b114c5105e0078231005202741ad820704562b6420b848f054e03440b683551ad23202247c27904fa090c4b581bc882f07bc14f8e25029239bc26d827e83df2bbc29f417782c6059c13e41038a3e106c25080af9ab210e2055c23b0d6d02861dc8bf2811f147c20d84a11e35003e007896d01420d140f386d1011e02ac2758bfb0e9502ae2748bfb0d95023e60a870a801f08c4007896b180e265413a808f1ac602840f383450462265c1ab817701a20dec0a48541098203fc0ff846108f611f422380870d9e105c13083dd01561cf439d80af180a1d22057c3dd19ce12443ae40ab8e0a30d440f87010c821c52047c1030462003e6b180a10156003c00080af0122023c1ad8357171a2e3c5c88b8b05fe0e242fa85d905b604440c28b691712103c6108708820726544b58c070462265c13a82770142079c1a2835703de00cc08180ff06aa0dec2a084c108c2123c3238c6a891f1184019835506f6358c1a284811aee021c271848f0a1e144438f88f9182a1d2a0f7c231132e25ac13a8277005207bc0508091013a052401b80d102d607fc4c982d305a20d5c1a286c4932b02fc4ca4a198cb627963088d2c93af365c126823b1369) (ReplayFast.packedGroup 6 0x326c5b081db199527e6103822b03f107f60f481fc93d3315c5818e2915a925960f489651e3212324f2c5210a4628324e8c099013609fa4e4c17504f5271e05d80c7046d26f610b81f6935f085c0f949ad80aa35024d5c061088126960678dba933f12fc7524997808e2e4a4cac0311cf5264e2728c18931f263c5de8adf02662eb24c7c98915ee04e46064989825a04bc584495392a6242a4c1c3fd07f22a024b6cd2907ae25b216ac4e109be0b524bac4eb186925ce1ca839114bd25b64e389c9079e272a4b5c287135d25a601e807c83c706a40f1496583523772474c8e30d7623a24a9c95d03d226aa48fc923079e247a44bc4e5112d159627785648eb732a464481db166d1d4e3ad83f50ea525461ca83fd1b350f361e689d88f5f0a143d7494787f20ff43e147b787721eda3e5c3f50f9503f602f811281f703ec07e84e2928b1bb42358756927f2e8c6f1493985de33823dfc8ef038a2a7a340c6810e3114d629a84e2874b0ef41e587be849309241d240ff868203fc6a24557835e155a16ac2d5048524de10d82a6926b0a2c156492f84be145a384c079162914b60d78708887b10f435d43b589f20ed429644c98bd617ca14ec29d097214f220dc4c90871050e27a8142876b377c1da40638726196c32c86111a62018c1f64143883612840a1424f8a62093c33f4855878621520a1c4710285249e6f9838691db118c23888ec887b260c21e4591849a16441da491d87be1d8a484c25f0d251e6e0d7879b1219241620c864c91f3042428848e588361232465c1ad11951e360d5878c919718fc77b8b9c917f06bc6398b9c916b071422c48a99b120e0460548a186f2100a448c0731bcd22261f98e91181521fe6b2833e8207139c081487382123baa38ac23b0e291ede1e083c50f6d1ee61dd83bf0f7121562798e808447034c1118f028f830e042014777825a10523a5c6230e5f19f4397474987be146a397c4f907f23a8238fc39507ea35ca38ac1091dd61cba362c1090d891c2e06184068c1f0a5c3074701896e1302372c3d512d11b461f9853e8d9f35bc28546cb896e100a1e6c9eb079a272a355c6ab12ee26641e689848d571aac5f583d712dd1aae4b983d312f919c668e8c77081e34821e3c24304f105061e383b90282150c3e043c7878e0ef4338468587f23cba1e3ca67078e28f2338c3bb14a5193e1bc837b0d0d192e27a870a8c8f13945f6464184f609f404d82428c77026404d827c8487090c12280368c1f09f413d809b09b6183a31cc4eb1aad189610b81f48c1f0a5c6be827d044614f2249c2790926138a305c2970a7d14be342852e8c1306a412545ff87f20f0c372419d833a06da2e1c1a90c7d16462d986088af30ecc30586128aaf378c2a8cd350cb6134c35544c9899231ca014c4a50051153e44884a5100d143e1458530898f382426043f1835e06b445443d99af63c421cdc3f716c500a60d78028873306bc0d688ae86b7139474542c589be09e2158cd6d0a150a5623887f283db13bc278889a82830f5c1ec8778814306a4475408f8942128c40140639b3e0504751400f80c6003c439402989d60e62007c0a1001e131c007806303da00a42a78345052a130423084eb05620b14251835a805307b400780a100c613ac1a28029094e0e6c605828309d6147c0478a1f1256128c67d439b811e29bc50f8a6b13a624ac14585568053123c0148d9110ee13ac1a2835b09460b141cd8a6b11be11cc520439b89d6147c28742c589d6147c158850f09d629ac472892c856313ac53788e5126102860318d63068a0ac42a780a104620d5c162835501a60dec260846108fa15441f885910af2297c53c892f14ce0e6c538459189d6069c22384df04f20a0c1ee85910352237c2ab88e28b2324c4494891f17fa24b22bcc4eb0a3e164425186530af235ec31f45919262229c4878c1112590fc61f881f48aa325ec4c3890112fa26041cdc4a30aa10286158851f00c60d1405084eb0736297c5368a670942183a1cdc54f07360a561bd8355006612f406782950446052413e439b8462018c260846109d6147c2c884f50a12196c313839b0946188a1cdc92b114e12841cd40a18562153c031834512f6261c4bf84a112fa0fdc05089808b2313ac4e988e5121d15e64ed89d5139e27442a8c3f701410ac603181ed056228942c88063137a288420f84f5143e1284231800f176e2472158c59103da0ac4031800f068a154453684a10c8115463a5834509ea154425384eb011e21ba2a8c54100520a0c1bd84c108c2122e2a885088563018c0f68579068a0ac452f8a7914ce29c41fb800f0142128c49742b189d617fc275851f00c60d1400782b109461b442e18639091618561e18a62856324a4496892707ee0ac44f2867c8bff147c0318d6314d2003c49884a30c46196c53984f10bfe14241718469148d15e603181ed0af21284275851f068a185452f860f14cd185643583450c29185e1458e488c2b1284275851f0ca6197430a8a690e02378a30ac4eb0c1f19c430b8d2c8bff194c32e8e830a120edc1eb8461067a291a2bcc06303da147c5378a6d14c215e4251800f125515e627783c3036907b603188148143122c6d782b080c702842a785910af202842a780630a06302c29d8283001e07b442a88350d4239220f6c4bf0e3d018e2bc800f0bfe))) (q (ReplayFast.packedGroup 6 0x12f431b87270e5611443918769051a1cc2395cb1709122ca2393cb2b09122d1231bc0c7005a074404e8b3f15e62c7c31b82530e451b3631d869c8d5b006c01681bd16221acc36681ad0d591c865ac844f16391c76389809b165a02745a78b5909121d82123c0350066091a38cc4a111951c4e04d809d1cad19ee0ec867b09311c3e1b283888e1b13d476f863e87e3018472582e881430fc4050893a89a7134c12542b5894a0ad2383c56715e11bfe0708a248dfb0f3c1ea87ce8def21d408488208de700c40e840cb8096032a36dc9470f961f4236cc4ff11691b5e25a84c083c737a40f1427784ee2ce424942b5835e0ad2369c381143d1b460b789c88d7b07143ab455789de12942ab46b587ee1c62357cf4907223602354c1f104fa09e40808b648d4f33342288c9e8d3728ec4ff828d13891a561b98b2e8d17054c071857a8b8b32c414285c48c6f18dc65c844d198118de228844f1a19188e47988c1035e22ba2eec1a9035626822e0c5c1129e06a448a45c1835a06ac47e419d80a606722b6c59d0ad916fe01f807c82fb0544099817c8b3300ec03e4271848209c22c2c173025515d62ee856e8aa3221c3c1817b10a51526434885f07ee21722a2c0e31c8d11e641787e9038a221a22fc1d7019e04aa22ec37705960bea20dc44f1e4a169c31b847888272164446817b0f11101e1838e3086eb0dd41b48412875f089c0eb42b5856a131420d42b58aa21422131c3f5082909561b18388849f36dc31f41f78786093a0f9c4e71dc2131426180ae834b1d8c1db86231d8a173c444419388aa113c671411380ca15d2066c1f703e6069424b40cb857a0c0405ec39d05b501ee210849880df117c0c9825a804f12d424c401980f60064013807300de1ad412a81130a8a350c1f9853f017a117405e8545004e01cc03880cd081e032c08f83b11e9d032e0378c3e817b032c05e82b48227009c08982630d6a047c34541138786044a131c25500de099461542558d6a01ec1f086af04aa047c00c854507e614fc1418501047609642df85b30d7a3bd212ac0270d361a545e0860482373ba475a40f185061b42066c07300de30341d88c6c80f701ec078811b0199064e1d78548823737ec07840cd876e009c59186591a62033406584070326046c36b4193876e009c06680cb080e1b5c039807107f2338465587270e41046e03883f904c614c2078c02701e21c3c38983f90a8903c65ff80f1004e01cc038806f09d6046c280823b023e064c2a283f90ea20e440848f2d156e2ea45d085fb0a92114c3b3419381e2046c08f80cd0196101c013806f0e0e0994616411b97fe03c406680cb080e009c05e811b0e0e060c0378ae103262efc0998bae832704bc09c8c0e8237009c3798544821f13e42e0853081e3009c353872b0a8901ee5ff80cd0196101c013807300e201bc087851d02361394277807b1d2e196469883f90a622be468a8cc9188a2fc412a8211075e1c9c078815d025e048c0c9858480f701ec08dc027021e16641fc83c5023516660878bff019a032c203802700e601bc1fc854515f231145f8812f0d4d043e38980270d520f14087876d1646196c2fe8f2d0ea1043e0138545021e1bca22ec3ab0752103460442638b3232aa00cc7430031044e1e286a680330064369410f87f21d9c038806f0e3a1bda00cc113017a032c0c4868b0a0a098c0128019021e1b6a22cc345092d0956038806f1992094c622411384aa009c08983c309da142c32d85b30d6a2f0477a4255804e1d543a3811307e60f0c276850b0cc2196431985bd08ba1d4c37e870d09da096c12a84d30506150425386d908b11176276870d0dfa0fcc1d8874f0786142c32c85bd0cc218cc22e8283052e1bfc3abc24104ad11762a084a708ba1b6623586d88eab1bf4039807100de1d4c3aa8c1d023e1a523aac02702261d4c37e83c309da142c32c85bd0eaa13541d7825a8eab13b4089802707861bf428586590c0e35cc34a47538dfa1c343a7c1c50db11d1e01380cd019601cc037806d080e1c4c1fc874718722d5434a8b1302660ae46374747804e1c4c1fc811307861d1c013871307f201c403780cd0196101c611806d164a1a540998d7f18b51d1e386872788aa307a2ccc06f04a630b2089c02702261c3c2a2850307f21c4a089c7430e4e28d43a7806f004a0064353811307c2047c0848bac82fb037c0be859900f91d0e2a28503004e0fe43a9472b87f21aa237bcda10ded1c76039807107f20ec41d587670dee071465e470787f21db2379c3f90e550ac61e782b08ddb0ec4655469f8a4608f42a440278dda1bcc3ac80270e861c7434f811f090201c4037806d004a00643a38707022604245d88ba103be2b32379c75709e2251401387430f3e11f43aa85090cc216a438e86f31a4928e6120828504ad1e7e3ab84f1128a28e43cf4a43896a3a9251cc505148628d451c4a43804e1d0c039806d067d290608f8c24947317f416b8f490e8d0b1674781f1058928d603d874f07721d62472c4a111c9279628e89e48b4b08542d24a2f80ce373a512c317008201f2511c0531b31174627385d090e72bb411e8872944312dc6f84a1f843a3b5a14dc29b0532035233cc6791e1519261fb864892db12a467947a5850e1e921e6c96d0799286621281b3088508ae10384470456109421081f8941b) (q (ReplayFast.packedGroup 6 0x2dac071817116ea08440b98b8105fa1cda3b0cb7d06ca384c5b78069029a0eb45bf876116d6038c1d88b8102ea05bc5ba8b691d7e084412980911bb228bc2f0813315861d643b2c2fd06760cdc5c18e0f16ed1d860b4875f87622e023acc0bf01151d5e6da80808eab059c0b88b6b02662d9a3a9ce7916ed1d467098b6f03be16945c08325010215745d98b7502e21d4a2c3c1cd1c262dbc034814d1b9602445b4816b02da161a2d2ce1316de05340b9817502d22d9c2d28b748b0f161c5ba45a595962daa15ec323057911de5b580e915850e360b3817102da2dac23b8b66857b0d9c08942a581a202fc1988105820a021a006c00d039b2dfc766813f02ca2daa006c00d071a2daa006c0cf02662d9c00682a516dd00360688539001a2e0c0998b6716e6144c2d28b7901be0534032817116ea08540b58b69012237642f081cd07c60bf419a82bd05e5169619783e2839b11540e6438d801a2e0c0b2816916ce2e0406883b1039b349c5bc400d8a7200347098b6e801b113c0ef8213029a07345b3816516d6037c1c6800c839b084c0998b6b02d2059c5c08b7504a607342d385cb0b4911de50b8b6887f7074c5b6438d86462df2175c21303be0d841be837709622e045be8b7b0646038438883fb071904960188124854b0744018812881d311dc15287511706077407482eb170205a4011837d1c450bae5b382eb08370eac5bf41dd96de1d445c180e90eaa2e146b2808b1a8a2db417e805503ba09b420d42eb8ea22e0c07482ea8eab1d445c180e90eaa0bae0458b7d06620bac5bc475596fe01b43a88b8300461b4c5c082a50ea70eac5b347518ea211de23b8b788ea30ccc5dc474f85fa0c7417a82c316ed1d1e5c2874385662cf23a0c1330e391cde1b38d3a8e6b05d46ea4537866614dc5bc473380da03ac06a4731812608346ec472d86ca0d8c5bc872b88ba2dea394c4bf170914de3948b8101d614dc6a28b7f003a0eb47038b668e530ea429b8b7e8e4f3aec5b4472585fe2ddc02a82fd1a811c8e179845117051c861598b728e3b049c5b3463585722dca15ec2bd16ed11de23b82a516cd11de07483b1080a2e0219ec0e100fd0bae5b982eb00da008c3698b81057206040b283b116cd0bae1758b7f010a2ddc15e871d170a113475e85e31aca18d413684770a0a37fc5b942eb88c203a417583b70e420cf4045472180aa351a38ec30b060e0bfc5618b7f010a2dda2d6c20f0b591c5e196808c8c3f2dc430f8b688b2f0c2c34a453986d22df2006c44f0a72000400685968e2302541b185708b0f2d9c76685868df30d945be46f5829a04aa375c32b1e451b8e3718b4b0616340a371c2ff060a2d6a356c51f0d591b7e1ed83d70f751b763bd877f079e1e1a34dc69b14260a144fb46d58d360a2c14389b68d9b06f43d787b4837b06f43d546c799fa27ca360c9c1051a27f209bc137027a04fc5cf46b38ee21ff408487f48d5b14842918a0881cb03840728254880f0d9420346a5857e1a7612a84890d1f17cc2f583488c6f0d8c76345398426077c2b844bd81c239a2259c37f05f5105e6f98388881307640e9820687ab083c76142818502323465681db16750a0614081df03ba2c3a140cc7b03c22c6212bc27f02da09e2127c78310e2042440e41bd8f4a1e9a0dbc0f9104503d607a876e820f0a1c14589b281eb1fa40bd87e081930a2c4b540c781d6022a011c6b300461ae434786c107aa105a04cc09d012e0b8c1af40238046032401782fa804703d436a8023020e097a011c023018a032405d80c71e2a041c015809b0132118434982a70a2e136c1408127081206dc0ef8cab18360ec465141b7818a032420480c7054e1b8c36e86f90dbe1bac1428be6820f1a7406280c708c2026c04c863b052e1b1c26d82b30a2d03d607a8461020e031c05d801b013600b404c82370d3a09fc0db84df0885041e0de809b01321184127869d0c760a5c13f82b3020e136c28b8764849f03d40de87130192031c12782570a0618dc25e81070e39095e230892e849f025c04d87290eca1bd4130871109fe0714259823b0c760a0c1038257034e093a259c0c7018a0a8401681d10e521d0439a8765050a1a9a083c0c701ea1c4c06484bd005a07443908451020d09b65b6843316ed03d607a81bd8176006c6a240f58d5a0314015801b005a03d408384510e461a9409386f1037a047c0ee8ae6820f031c01681d10192031404d8099162e2bfc08384bd0e62137c3638b1b0d9a0a04136872d0e2e0a2c39b4107818e00b40e8809d163e026c3958b29089a126c3b040f5818e00b40e8809d013603d40838b1f0e562ca42268e630ec1041e29480c5013a00ac04d84510ebe1c8c09385390d4a047c5758af315fa082c1b582c1091212cc0838ebc81eb03d4228875f08a21c8c062809d012e00ac09385390d4a047c5628af306d60b0417985e10bea2bd406e83888a7311cc37840f580560314063802d03a203d40938ae881eb031c01681d1013a2c7c1b58097158e026457f809b162e01ac07a83b1164a14e458d8b2101ba2f3a31bc0c7005a0744062802b0c6e140c3b2812708a211345748b29076214cc592463789b2136c063802d03a2031404d80990d8e0a0431b87310e4e1c92398c09d01361272393c7610ed61ccc228828d163518de77380c7005a0744064809b090a) (ReplayFast.packedGroup 6 0x1dc21f800501122db203bc19716de057c5bc80b116ce019c077801d0382151c03b81c9158500560588b67015a03bc51780671bb216842f0819716de057c5bc802b0cea073c0898015031e2e0c1798b6d00f202260448ac28413065c5b7815f16f202c45b38067015a11540fc8dd90bc216840e78015031e0bcc5b68b7d0616359456141f982be2de40cb8b0516dd06fe0cb8b6f02be2de40588b6700ce02b410e8217170a2dc422a8093037e1d320eec0b116ce057c1d88b78833f00cc049809516e2067c5bd41c98eca35020cfc37b092a0d520abc19f170a065c5b780b116ce055c048815f16f202b407780250056000410e80b30392035439980ed15862dac5be813306ca2dcc1d88a2f1702094c3a18b748393067c5c280b116ce057c5bc83810ebd067e0e4819716de02c45b3821b16ea094c059819e839302cc0588b67032e2dbc0cf8b7304a62dd40af8b7906e6055c056809100ce378430c845500020e0a0cfc15f16f20dcc0588b6702ae02b404880670af617946f08db1032e2dbc22a80ef145e19d40e78015031e0bcc5b682fd00f238f4561419784321bca0afc0b116ce019c05680331ce20d841be837717022dec5be815f012a070c2bd85f905ee0bf412a400580fe00140e4418983122daa0a3c37916f5044e00081df0e662b0a05bc72d16f902ce0e18b7c8163000409540ad84121bcc1048025005600c40008b6f04162dc405680b11c4a07d2058cb6f04222dd40568213170a02c439a8b8081632dbc1058b7104262e1424a8b7b090a08445ba80b104ea2da413580b701de0f9c0a385930bde0d2a058cb6f000200ac10480ad04222dd401280d504162dc40188d71045e0a82056cb6f04222dd4104800101660aa41098b8506f62dec1bf8b7905820e045c0802516fa082c5b8821116ea02dc05880ad01de00cc00e802b04d6090c13a8b6907ce051c2c685930bc217bc1a686e1090a2ddc3748b6d031e005c01f8ac31a7e1c9439140b384262e141bd8b7b06fe2de4160838117022df41058b7104222dd405b80b3016202b410480ef006214a425d81f503f207fc135827516da2da40c783e7028e16342c980170c3600fc1ff8ac3081e044a0c6c06508160d9c0e185e90be219ca0b1c36916f6058c24482bf0d1d049601a82fb08ba12cc17b836106fa2dec5c28b81012a06345b7819f03462dc424f8489024a0cbc199832b16fe2b0c5bb840b057e1a3c3394125833e2dc4107819716da068c5c081c31706077456181e1007e0af40af816116ce04945ba41dd97062e04074832d16d6111413682d2831b02541be8b8105fa0d840e1818d00d2084c0ee8b8303962b0c0748b6b02aa1cda0e5c44f0426077c0e585a70bf2172c17541dd85fa0cbc199832b16fe2b0c5bb840b057e01043398bd30be6076c2f58b6d069206642448b70839b0a9c29484b0838f0da410a8dd882db01a45b880930ab217a40accb7502ba2d9c0ac872682d70bcc2f085f50cdd059e1b281c31cee04cc2c28b6682c7070c5bd814d86c60e1a00dc37f00020874399801b0046199c5c1410581be04fc03e404d82c205545ba8b6b0e4200040c040119c3a2dba006c001076204ac5b34001801a2b0c00082fd0eb22de406880bf020900360008b7d0eb22de40688321062e1d4c5bf400196fa070c3ac8b791c262dbc000836906ce0d8c5c28b8116f605cc0ba816f02d20b2c5b38b7516d22dac129800d158616940998a1703be356c5c1855f0dd628945bb400d96fa00041b18b7b0eb22de40068b7f06623552006ce1316de2df40008367170205d45ba817316ce05a45b5816f1d7e070c20881351ce60e3c2c44001801a2dd40b8817516ce2e0420d800115861d641528b78801b2df40e1804d00022b0c006816316d6384c5b78069029a08440088b6702e61cdc5c040119c262dbc0348b7d038600340a682111bb216843ac8b7904a6073c00882a5145e04d45bf400d8eb22de4068809501222dec5b482cb02d605bc5b38b8107560bd41988b7e8003058c5b58b7d0386384c5b7800d012200040058b6902d605b45b38b7502661f54739400d82c62dac5be81c3009a384c5b7814d001a2e0c0ef85a50ae22e041088b750eaa02042b185f90cdd00363948b7d03861d645bc8e1316de01a40a680d1001a084c6ec855d144a39145bb416396fa070c0268e1316de05340ee816502c6059c5618b6716d23afc5ba80910422094c2b88a2f03be00343948b82838703840718476822703a45b5404d8eb22de45be8113158603a45b581c306660cb41988b8316ee2dfc208872b0eb22de422e8b7d1c262dbc034814d019e2dec15f83870bea17cc2f885d90bd617a4026834904162db42428b71033207fc0fa41c38eb22de406882f882271d645bc8b7d1c262dbc034814d0386044c6aa8b7b012a36720e1ce1316de08440e381c316ea1d543ab838c82271d645bc8e1316de03440898b7f039a1d845bb8e451706077c3a880010b0d1d860e68b7d1c262dbc034814d008228942c38559038a160c2f4809100162da4091816b16cd044e3ac8b791c262dbc0a6832f06522e0c5bb81df0082044c395c0950e551d665be8e1316de01a40a6876116ce05c40b5817302ca2dd45b48b8116d6084404880e30eb22b0c18587368eb31d645be876116ce05ac5b48091029a384c5b7806902ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa9a005c0ed0009000e05b8011000a02c45b3801b1586000c09980ed16d5000e001800b16e60acc02e80b116ce00140768b6b02a22df406b80c300362b0c03285e91b9615640208081002a00fc5bb4003801602c45b3800501ae030c06080bb00362b0c032811317062dcc07682b316fa2dac099815100ba17a46ec85590bc228940268b77000e000c51781c50cbe00ba02ec0930122187a026c00501ae030c00d8ac3144a01f45bb8321007f0c2c5bf8e7916f1002e0588b67000a035c061801b158601945ba815d01da2df45b581331c3a2dbc129805d03be2b5c5c18b6d001617a451785590006289403e8b77061600be7228b78801700145be80b116ce035c00d8ac30126002c5b881230376356c5bb855f14490056190813f0101003617e8d54800b00345be800516de0864033400596fa00340398001009a00141b48363170a2dec10e809d01a900160388b830e5200540178b7104162df40e1801b1586019404180931bb216843a6804d001a01cc002800100fe2dec04e80d5043600fc5ba407f802a00bc5b8820b16fa070c00d8ac300ca01fc041c04d005e2dc40c88b73001a01cc00a80711706000405a815904360acc06a84bf046e02745c281fb16f612242d6404d805e2dc4105801b15862df40e1800d002a01941b0837d06ee0dfc5c08b7b170a013403fc48901263bca017c01b158600bc5b981db16da2df40e1800d00e601c45c180650002389c03f81bb06fa0ddc1bf82b905662ddc5c08b7b170a2dac5ba8317012a084c0a98736805f2df40e1800d00e6005400080831c4e00bc1b0837d06ee0dfc5b68b8116f62e140c780951e4a084c6d880ad0ced020e5be81c3001a01cc00a801b158601940008b710126082c2cf85a11b62020c37880d506c20df46f08b81015b1bd47908b6681072dc404981c300362b0c032821d04362e145ba8159038d00be5be800d00e601c45c1801b1586000471381bb06ee2ddc5bd8041005d00365bc801500362b0c5be81c306160d9400680ad16f500fe129871c801b00fc000809d1c462dbc5be8b7900e22e0c00d8ac3097e2e14109808303b62db40068231168635e2006cb7d00362b0c0068b81002a00041ab8b7702ce062203fc217192d00fe5bc801500e22e0c03f84bf170a2df401f840916dd02b62ef8e16807f07ec1b0801b1586084c04181db16da07fc5b8800d032200fa041c01b1586070c2cb407f80e200545c184bf170a006c5618b7d0616070c247836100ca0014000807f16de074c5b68b7305720acc5b58b7502a607643a08b710b7e1574398407f80362b0c185836104262dcc15c82b316d62dd40a9854b16f60de45c0866f0a56386c2fb403f8b5a2e042448146805f0c5c072401596fa01c45c18015097e2e1470e8b6f08aa2de40178d5516f60dbc04a80730426006c5618065000a00040e1807f042e389c11b837d03fe2e045b681db007e020c6e581810e822daa041c1550bda2daa03fc1c300e22e0c25f8b851c3a2dbc22a8b79005e35545bd801b15862dc403f8da516ed01fe1b783170d4900be17e8e1d16de01c45c18015097e2e14109832f06562df45bb807f000201cc7138b7116fe11745be800102c610440c440159c3a2dbc0388b8300362b0c00084bf045a08c45c28b7d042611545bc8073005e0bf4197832b16fe2ddc020807f1c4e03545b88015013a058c15b841116d501fe1be837717022dec04a807e805f070c00085390556006c5618065005e35541be8b7b170202543908b750a56058405c857b0b92172c14984af07aa09ac24289bd16e100560388b8300362b0c17e832f16fa2dfc0e1836902da041400a407f86562ddc1978b7f00362b0c026818c80ef076c0c7803f067a06c42ce8560805f01cc06a802f05e901c60088071004600042278451170a2de410e889080e3006c561807700e22dbc0ef86ee80ef006c56180ad0022020c5c2801b1586000410980771c4e2dc4059859f1b86156403f8b7906e603a203fc01b15861d3c00d8ac3010201fc02080b116ee39e476640778426006c5618361016603a45bc837d06ee2df45c08b7b06461c440e5815b02c206445b4807716e903a618886688107008c00d8ac3000208745be80d503860c8c1b0837f06f60e045bc8b7b1702385c04a85e30bc217946d8856301d238ac01f8b6d03a62dbc5d9859f01062dd45b884bb1da209d413986e881d3006c56180ad83be07841fd8b6e8107006c56180050002077c5d9808116ea1d0415382b716d5006e075801b16f204945c1808316de11440ab8b85004603a45b5806d000208740568b7d01aa2dec1b2830907020b040b58b8080ab01546a2408382ae2e140418e2e8037055c00d8b8482af129c26081258a6e031a056c37b043a1cca044c36505fe3832033c12503a100962108446802b18d45b5400582be2de437c80b301622d9c0ee8b8102ae2da4012802b000a05440ae8b6b16ea005476b82b70bd9005606080d31c6a0a646004005800a2dd410d8015033e07e45c2401581622d9c0cb8b6f16e600145ba815f16f207745c08067015a00042bd85cb002a1d0c15981cd170901de5b8818f04ea3b445b6401588aa1d1a002c15f16f202c45b383ad16fe065c5b781dd1702019c05680ef04a606fc1048b85033e0e046ec8573145e17842ae85a1002a114417782f11706) (ReplayFast.packedGroup 6 0x2212244cc1310310d0648f834107ae24a215dc4f302d904ae0958dd702ca0aea0b8c17302e214fa122c24506f5102627a84f113dd0dee21d81ff04ad0ade36a869a85430dec23082a1056e03a6380812505c603a40dd403f87fa00fa1bdc48908120a8423084c709820a541bd852688130a8423084c709820dec253852708121592293c12505c608141af44d789ae2454250891889af128c25289f0811f023c2a744d38a3a147c44f44cb8a3e128c32942a1854211a423a87ec837b05bc0de44b1919e02ac46144af930e02ac4ed449f815623fa24dccfd0cca174c49a43db87b60f4c3de449585c21102074c423040a03a216fc0350066008416f43a3877a0e8a249c42103750b7e011846105be11dc220448f882a03fa244c3bd0786298c23588da882b12cc26040599882016422e835e881310541fc8408882b0fe447643438a0a0d0a204c48911d50ade20a82b7091e11ac3c988bb11d6102446e42b788c611c446f88bd056e1e52247ca95133a1f4c2048a6a891311ac54a40cd819a126a219c0bf0e1510b6011843a882b0ef41d184710e090e8e1e188da826730a40998b34871f13bc1fb86ce856f0e4408484f31646196c2fe83a308661c6a0b5c3cb077a1ef2087c39302d5032608f810e816f03244dd80c9016e27ea064c2b7050a03244e6427b852e3a1c305848902de08c4307413f896a3a1c2d584db09b20fec13d409b8a020e3a039c09b027e0a5c31d8415181601cc2818e870462183c0b7842c89130a5c209860a88133cb42a98158837b2ce40a482450925026e20a813f037a218404d840907fe194c31488130fc606b443184671d6d026e28184b5005e3a1c343829f091e100a00cc0190135020e00c808288ef006474a43c780320f1a14dc019053511be00c8a2088cb006436942d580320b52121c0190485115e00c864085bf006416f444580323b5a21fc0191d8110ee00c8e24887300646a5442d803235e220dc0191a9900de00c8036882b04fc430814110ce13cc20a84a5094221943fd802f896a3a3c0f884df09b2398c13f802f0a7510561ff81b51025104e365853c881b119c38c44098942219210fc1ad083208ec39d821e827f216c0de883d10ba21841c983ff10261f8c11e86a310c616ec09f416b82d610b435d44078842009a1ffc52110b90fee0178496860b3ba4110428d860a32d2109c213051906061c8818087ab115467943b399322d7c0ed8cc8875714840b6438f823e08ec2c8438d84761b121c1c3e118bd0e061a28d2c86f316141bbcdd7181507ae20c847303d50dce26c844485530a1435e855505510dbe67a8ce3076230ba1b0c87907fa22321a6cc790822347a193c5430db9082e1ca8a1c81fb168c07e844683d718ac2f3863308760c9c0ed845a8323064410581ea8137026c585428d81b21a52108c28d0422211a1a5c4810dad0d1e14b827886870d0c3f884630fd90d0e233847111310d061e983cf12450cf619e8c75081619c219ec40d0ce10cce3cd8311918606ac0d6890c832733dc0c98cac85e30a8c66742eb83e201ea169c4bf00f50b3642b888b02f61e1a165c4b50a750af6290852312b1052e0b7814a856f032450142a989e211ac28440f18c3a173c0bd80f11b250a9644683cf10ed0a5614a88948543218c23587e281e303c420a4293883e1b6209ac135159906de0db8876851b20ec108c21110b20a3441342878dee1e1a138c28504e10846143828510710836108820d193909b6424817b10bd09ae1ca83fd0765096e146853084a7260c54942498c7635f211bc3bb0c1908be0718406845b13e43ae41fd894607f210bc0cf042d089606c859880db01b4511422389d2194210ec4a3117d085e14c8222826304c44c4420988de270a00dc01b0dc60c3c18383011691006e00d820906360c4c5a8420999fe0c845a3401b803634020fcc69719b902ce26c84df0165078611281d683970a140e541dd83a2074c2128442839f0d0c7208340839b05a46af41cb848236320e4c4e512c1071e20c86d8838716f42fd41c18832119422b41bf88da071465f401b8036343a0dec4e709d228fa0ddc2e31d55067e3db87b9147a0f243dd4197932a168a0c6c1c5023e096a0c4cc53183604cc58c418189d23a620bfc4f502db13946f6416b8a46090432641678bfa13ac124864c808f011c16d85750145058e27586550a4e18ac2dd84d30871058627588f882bf2e8c74b415d87ae3a5a0acc3c31645055e143853082a305440bf41478212212a09fc41909fa135a092c2e30891044e02f895b05d103a61aa835e81cb11040308e0081ab11f474640b7850a0a3450d40b5827615142be8e4281670b3417b40b18826061462f40ad893a0d64103409393062a9a033c1ad00ce0942048c3cf06b5020e74a844480ff07c41034073852e22a2038c4cb1a69019e77b843a80bb042440c404d8dfa185201fc3f914f900be0b788a080371b8c18b8b52802b15fc08640118b6a170a005c58f0289001e08889e8800b06f4366828b051a1eb2001c36701ba0f9c0a285931b8e17bc2b58347000e028a000c01116e602c45b3801b1586002c5b58133000a035c00a8b6d1c16158c2fc800304222dd41098b8516fa030c00084bf17060c8c3378dd517010056001821116ea0acc1058b7104262e1400280c1000207fc0cc81f5096a)) (q (ReplayFast.packedGroup 6 0x6bc0b0412182421e2c0d6879680ff0b6403f40af894a02ba03fc2ef09fa3d24357860107e618cc03f853a815f06bc0574191872213f4111416793321e844c240718a3a01c2090c1af0f1901c60d78070821f0d44066407189ce01c203fc4a7038101c632983d9015d018e01a8c80805312942c7400b868600a403b807100c63b9400581f10756398c14f83510875002e014807700e207ec24284f300fe142432d85b302ce043c11d8ef50e1a142432c85bd0cb6171c27382a5001605b421783950c99002e41f8cb104e228e4090819101e6002a087c4f30a121964412882d10660e540874167805213cc284865b0b66209c0da87e0821f106424a407f89e6142415e865a80c700a403880770856043c0f88efb064a07b428486590cca34c42e981ab00c620e43868859034e01fc1a780a70485018e01481ed0a12196469881f302ce1964698806310d60e6c41540638cb234c432d8611005201dc1e781c907ee0e4c03184df05c9072624d882c82cf072428e85090cb620bc43c888710da1c3420c8393086a059a0f9c077109a213c1fb86b5058a2b4a0d5c0291046174c40881ab101a0e6c40b41ab926a2532087c9e503da14240b6865b021e00a40d5821103ed06ae083836115a505fe0f882a680e301c40bf84f30a1105fe3fa87ff0a42196c308865903e61ffc3fb8805044e106429583e910a901c625282b50c9601c40d541438a0a120a014c23102860a8423086d7028610ac14a81430a3a11c4215802905a1050e118817f043a05fc40687f502861f6a10ec4a10a3e0f9427a823b043a200404887fc854b148415b410f854a139c42388771072043c441417f846205fa15ec2bd09ce203c4068817103a09042c341f3927a244c188893282ff155c0bf81f308b2155c2b682b5101507ce40f856d1336261c1e7850d0cb607cc48685250ba107ce4cd83cf03e505fe18f83e509ea139c15a85090aea1fe43fe87ff1002196c2c8817e863f1fd4407880d102a20642528523063d116615a880685cb1ad422c82e48aaf08c42cf842b0b3a1a842ab873d1039167e21584a50b3b1fdc3fa84278d421c321a7c34f1d110c4620c828883e7264c18881f2838f119c0e34325884e0c920eec2bf03b909160158244843f13ac10f433d87e60cf2231c6b3094a3c5a1d5c1f10d5207ba0d5c3ab117101c6038816d0356148448142c58506129c1624253894e134436c407180e2094c0b6402988c622f401488c885a322ac23188ac848f091c1684459894e116207dc0fb01f915b614b813e856f148c41f40ad83e202b20d8c1b10ada195a05bc0b705de0ada2ccc3d30d75165e2308e8d05410b4e4d782d28b27358429d426f84ae052210cca0f077228120f4c1e904de3bfc10c4591879e043a2c7c1ab015d05de0bb8a6c8b1307145204587872a24122bec50109fa27d22bdcaa3077229d20d1c3b913b1009e0ea81d90346009a1d1c3a311de0ee447041bf85de06fa074c47d01d115d62908523123513162308e650541089e4008d2d0ffd07460e88dc9044d0b1e291851f14290abe16382ae84a71314057410784a6041c36042a784f2095c15345719aaa38b424b45559da6130224ec3c919bd0a1606989a684a7284451b828513d900fe01f8252815f139c05743538a42148c505432586a6127201fc03f07ea2a32129c03f1541024e04983f504a50c7e27a8090863b128c1ad43198aaa0c741928319063e2d222b5c1c50f0515866aa8f231d49155618e855506360c4c5ae4555969a0c8468342e980660ba2191cc3f18662bda18ec323063a0c5418b8b60863b2d6c18e8d1c8a8f109422345378a6e151a2a9c1d9075e01ea2a1c543163114e620085388a9f153c227845119c9153e651844d195d153601082f68a9701ec241454799be2c3459b454399460c2c65345398a9233ba191cd0b1a060c8c5a5428d990a0c2c64341f983f20c5c1858cb283f30a3465d411d83f2047439c8b348a6f14dc59a8307166514de1878afa895339647698686823b047417f8b3087cb0ad43fb4227844e14f21e5c5c30fdd043e2fe810e877b013c58c4383883e12a436c4267883e099a144c3950a5509661de83c312f90486144812104b1082e1c8820a80ef0e0c28286dd00ed0e0e1e58076836706cc223407780ee20d403b82a109ea141c32d85b3103e1e1477a41b5835a18fa03bc0770eea01dc40680770dca20aa03bc0770369003e6a9800e828f17340a387b084cf0bbc22d41b5830a1414133811107ca2f7c62f824f01ea071470e8ca880ef06d423e82a109ea141c32d85b30a0a099c0c28c6101ea01dc1c184891dea170c3594383854206d423e850504ce061463080f5070614c623e812480ef11f42828267030a318407a8077034e0e0c38684888707141413381d319d501de0fd847d00ee28640ea407788560bf423e8cf1089232346568dad167601dc67641b589ea0a84283865b0b6606d478b8ef5103506d6298850504ce06d40c28489070514c642882a109ea141c32d85b30c4e153440881ad1dea051c3c744f9894602420dac4a10a3e13d40da44c38722225a24ac4eb0d3d0aa627882a884d713e41354071898601c213bc423092909d613a82768433147c74941dd86c61a720adc21903b901c629280708007056c001452b89d61cea1e3c63b078d149e428878102f6) (q (ReplayFast.packedGroup 6 0x4445e6804b00060b6c2ed8581021901060238ca5012a005c6548013193e054c10a8015163204445e6804101962e5406d87070ae5032e17e804e8083005c6548013193e010404fc0e3194d01060238ca5012a054c10a82bf02222f341ce804b1bb2176416d401580ca0c6c06f8dab0081004e00b8ca902222f340018ca70822004c1748b18802700345ca80171952329c0718cab02222f34044809f1946004c65080150195004e00b8ca9194e00ec655800d172a025c21c8caf0112038c04f8ca3008e32941608013195a0ce407640139d7a1784009409f8076025c21c8caf02ea011c652837d087e32740ee8ca105860cb417a408999520bf418983071942394c65140179956027c00b8089001a150c0278b94811332ac653809f1946000c0888bcd01122c6401e80df00fa158c2fc8047194a0dac1c440898112005c01d808c8113011c652809f19460b0400b8ca1011217cc65380e304a902262eb8111179a012c04440a38bae022616e842b00e6100200bc01705fa011c652809f19460b041b5806b02222f34001803b066e0cd46538b19195a038c01e807d004601542ac858d1b82160c179854f0872327c0a98731193a00640b78173188e306c0798e3b02fa171409140179942027c6518003194e038c00b833b16320ad437f40179942329c07182fd194632b400b8c4702de04d42fa85e101121f042a74017808e329465380e302222f340018abf158204d40a780f300960b0403580950bea17cc2f0857f0bb2005c2c5808902160b7411f841d028a0e5427e84311a6d027e0238ca500062c046508ca701c60f7c17e8331163218dc37f409d8366306a023cca7008e117465140478006011c650808516321bfc2b185f901c2011c09a8ca0810b00340bc404786b2010e0068b94803b03cc56d8e3a802b1764009c5f5045d003665380dd02222f340218003010a32a40068ca106260e744cb80470ad2004c00a400d810a32a465380dd02222f34021809f058600346528363014604ec2b782fd0bf200741c5400d813e003401d80d702222f3402180030139027e0428ca9194e04445e6804319460c1c19f408581ce329c06e8111179a010c04f80ef19460cc46aa8ca506c6028c2b785f90716045c0428b0118a6103c6554117866235541af40ef994e04445e6804306ca03bc65082ff027503be073803b066e0232073c111179a010c0018b19013a329c0018b19170e328417e8da50a850366001817302d2306c0a88c5281031bfc708813680830104082402b80060bf4196832b1632038402b85f50aba00ac04040d78e2e2c6202bc35900ad03061968e52817709640b3409d844a03646ae4057829a329202acb19000615741128081172a00ae1028280803b102c7288caa8007329c05d8c530076060c0018ca30176314c0b28c1b02d21bb2001c0031b72000c00e8bcd00ae045a00ecb19003a328418b80e10176314c0978c1b1c0a3aec0198c471cb611742598cab194a32bc1f386e10992371200ec35d000700740018c1b163204bc060401d813a328401d80548007007400185430176314c7018bcd00562e5200ec0bb18a60594093801d01cd00ae0b281270056035c021813a800702ec6298e03179a2e5475d8c4702ca049c077809d1942000c194832d027a32a2001ce531aaa32ac0018ca4827b04f458c433f86ca04ee06e84170145027601d809d05fa0c5c0458b18813b2e5416b809d0176314c06b80dd071217cc2b38996813b02741af40d786d20d9c6578465195502ee01d80d7163202ec60d812d1b522f32073c03b1a8902ee06b8b190076039c5e6813b017632a20d9c03b0177399c6d68ca11c0e32ac07682fd0662329c0d980e3081e02ec0bccdb9172903b601d808a81cf035c58c803b0c89035e09c80c182222f3205dc927132d00ee07580e701da030c06080bb00761114629403b972a2c6401d81790ad2035c05142b5856a158a0c4c255194903b665580e701da2e520bcc07502f20cfc05f818881db03ac58c80ed18a60cfc65380bf0cde17d40c4c55d03110cfe65380c305fa0cfc6548313060e32847108ca2867f0cfc06183431cf232821a1cca7062e03ac58c433f81d6150a0c4c225031204e46ca8bcc864b140c3438e5f0a7907f60fe8ef10b5d0c8e0d3859683b72f2c57181db17a90c7e78b800b050d0c4645386c50f150ba601e84bc85cf16cc39742e585fa062c6d282f7006604a419141ab89ce06aa030c06106bd0936311824d0bba0e64485424d91e617744a040ad884202b401241e383c6170a078c10907a203c42d985fd04990b462518964858b140c23d892e849b093426a83a0857b0f2438442b788fa38f469f8446856b17e409a42a5925622c44bf42579516278c0e288e6845b105419f4229878613da0f8c3b907f20e4411683b50cfa1a0c2fe86210eee3bba0bfc42105d607c41738325078e090c1148ea704ae05fc6978534852b13ac28842719a7a0222113c65b0cb2184469882e4826f0d8c339413585fe1c3a098c98f026e04d4098813b15c904d609b8135159d088e1df83c511b508762b587748423007417441f783c20ebc6c441f39cb23b4c29d41c985ee337a0d9cca306e232aa036c4250365016623e82e30a6206ec13b899509ba136423b806d00b107060598da5088106ae27484eb12fd01c6252807082c3) (ReplayFast.packedGroup 6 0xf042bc41098d861ac435f868d02120efc74d414787863c2c1fc86590c0e17fc33c821504d603bc4a882ed09590516244881082630a1c5da40298832119c014411f801605aa011c11100461ae45f140ff8a3a0042063c5010476063204ccd17197a077c5a94067833606641378d6880a30d841fc8098807f00fc2408d91046a03fc247837f004235140e7403f822208c40cf8067023e014470e80c7056612fc6c48401007d047e02880c70572047c28a876309b2387450681450262161401f41458ef211cc2368c630fa5019e02881b9132a38f409482b902621de423d8066807f047c02882b907661b6c01f854902620bbc03c811905ca2d4a09ec5210511047e3b78111020a088c3ee87db0fd21f9408f8f2f0d0a2eb41f983770fe502d608f805a80e31dd441581091019019e0ca8da50631014628d848100a201c405a813d11661f8c0338772827b146c240847b00a201c43b98231027a06e470e80471292170415e4067823e0bbc1e482e5186e37945f740518a3612040cf851b0902019c05a8d430a722f7c0288cc680cf146c23d8067090221846d28071046206e4177849d002a3212033c07108320b5c05a851b08c2019c28d84811a7e1f8c6d2853680e3146c23d8519103a02d428d8d43028a07ec0dc807113ee2aac02b823b094a2aec31c40718a3a01c44f38a950476129431c407183f606e4230807111e20fe40d48d51191505160a28231115905160a28231122d05160a282311279051640e8145035a02d411085b90c063ad4118892c828b146428d8d43152a2aac1fc81451aa233ba0a2ca9507821204430413d8a36120406340b5849e04f405a8e1d000607143f2413d816a04f43ed8773077e047c023845f185504f605a81090ede04ee0e280d6816b20ac28d847b0902146427687dd106620c441482ef07760b6405a86011e9104de0d38530826b01cc1eb87cc808711f4021412f8a0a0c9a04cc3f51105016604c8058824b119c2c44123897e362410d8324824309dc03140af883202ba08bc4f51af6197431f83230a11043620c81b5035a119c77c410b846201da083c23104d104163f281090fb501fe1dd807e81e702f41ef40ef89e608a2076c2df00c502f623f80bc81c713cc2be40db837a052a03dc07b1d190026118881901b6097c0044095883e0642004ca1903aa000c04a80df0a361a4c28b84db09b2318c22081a701c6039c004810703fe09e2073c2a3050a27441bd40098012279c55086171465038e19481c0812b01dc74681a71cca03844208ddd0b7619942dc860308420b5c0dd857110da1b5c0f682a3020e0254353850881c31c4c0bf40db846211ec13080da81bf1efc4f540db9c3a11e4001405d80ba21b205ec0bd024903661468b0e81af387400140cb88c21c0421640c182120c1479f40bd88f60b8c02140b585b207aa051c1471021027e0e3862f0605027603b8297097e150204ac8630b3221f2044c9ab088502164ea88df1302170c4964081883e0b4203ec423088d01ee768807a80d7153c0c9406591320bbc46b405b8b8222cc45281af118d015e19988f5128606a44d140158242005202ac32717bd01361c982268097380403d4047838a000a021cd651d5621fc167822c80830bbc433403d874a15ea01dc4d9125d00ae12f8002802313ac008401986ca09c200bc32b1b4900563cc879d03521e4a009c33d069a19c2006c899049e01345ef40098d4e334a001c003010a2c6400482fd02222f3401e8ca701c201f42b185f9008e0622004cca7008e32940048ca1057e04445e68085163200f400183170dfe02042ac855b0baa028c37083f5195500266d2800918a638e4651800918a600ec60d83b1080a32aa004c00d172a00540048065077900260048ca7081e038c0238ca506da055404a873f001a2e5400b8ca1002a00640098e2d195e083c02d8c9c802700540068b951946004c02785428027157465380e302222f34001801312d22c6200cc009194e103c0718047194a17d46a44017802a00345ca8009194e103c0238ca5000602041de40158012329c20780e3008e32941b68111179a000c17e80151946005c650804b057e02041c38b190bea0cc42ec80bd1951005e00a8ca3001a2e540048ca7081e00aa00ac009002e328400a83a91951005e0238ca50012329c20780030102004c58c401585fa00345ca8009194e103c0718337066a01542fa8056802700241d483b1013a32a2004c047194a00241b18ca68013005c6558089002a32bc0098c9f02a6005c6548cab008e329404a8111179a00ec0048b19007a037c08280410abe08342cd801901b21044653400982222f346558015195e00ec0098c9f013e0024021820d003205bc62380f302e6306c0a980171952329c05a83ad194203046514009802e32a46558111179a00240358ca3018232841ce80d68087004c64f80171952054c0238ca5012a17a42ca80030a8a329a00ac015008501060328040802b005c65580150113022465340158026327c10a8153002e32a40238ca5012a04445e680151632019401e80df008336ac0824015802a32840098c9f042a005c6548cab0182328c0358ca7008e329404a80e308221a2c2fc8056802b004c64f821502a6005c6548047194a02540888bcd00060e7400a8b19008200243488b950196035e0238ca5057e)))) (q (q (ReplayFast.packedGroup 6 0xa84052852900e60bf4040800b0812002c282811f063e141c32d85b30bfa275c381897e814b08c42b6812f054214a403982fd010214840564073846201cc0058143014a253c4ce80d303ae22ec2aa81be814b002c09a840900e6142c32d85b30cba0824213800b09ca277c06a84d70ada016c05240b1848e0d52056c00b0812023c1ad4097812e14f2052cddd015626d204bc2350535025609784f30a0e196c2d98097012a211425187f8812f207c25187f4812b08f404a860909461fba04ac8070ffa130c402403b817a00ea049c51d0e9500ee01d806b87be00fa01dc47b00d600ec220406b88f60b8c063404f801228640ea804e8037006c009840080ab07fc153401b80360024221805502420024044844303fe0f1a02ac2310012006c04484430026048449b80c50486039a00dc4df003609e40ff85310846136400980090462042c497823111320bdc04982611272219a00dc01304620a140098009098d004e004801309be13644e88701003614fc14f843a802708c403b800900aa0a7c00987010805004e0048441046201dc22180550e02390414f80cb0466091421d8127030e0dbc364826101e6004a02ac0090882110c11880550a8214fc25b8e4100d5015631d80090112110c6b0800d0242115a006c16f0835002604a8055103a08c4004800c80ab08c4006809500aa11ec0d3846109e2142432d81d304c2000c04b85b3104a377440640978e1a07143ed4055846211ec00681d300a9025611880e1001a074c23d804f8462098403b804e80db25540e288c080371b44201400d846211ec00680ad00ee006c03681d500ab0984027c003008b04543f8401b801a34fc16b847b046202b423e814b04c201dc70e81410eb60252006c47d003611ec0a083e3008a151c0278231097e109401880fd04d202c402a800d12da37ba00dc01b0456006c4fc804f86ae267a00dc47d06ba111c059835d00da11f4022804f08f607541ee801b0fc615240a084010765011602280970149011623e81fb085611ec11882610296050470e8b99024a3224001818f008a2cdc3ad81b0814b11ec0a5847d028208c413080a5009e053406780d103ae0be43ad85370fc505361308b37030e11bc62f814f02220154006813900ee054c038414b88fa11ec1f141259a7e013c11541159132071441b40e591f60f5c25840df82962202004c1a7001227144db8ddd0b6216ec698866513ce055c0ac80df13ed00260d3800913fe37742d885bb1a621994519825b02b228ec06fc2c5113100260d3863f0b6234c42de8dd101be072c65881e7001210842038499094e13ec44d400980ee22640048157058a1f5a06fc1a70c7e16c469880df113211ec004850f1212284a06fc63f0b7619940ac884081ab148432940c784be1d2204cc1af018d01be484826080cb0edc3b18261074601bc001405980ca016448e406580b2019204ac899119a238447b88c10476147c04a406f9132037c0e281a280cb25d403280d502b6017c0e087e302820f7404c806f04ca33c2037c3ff054222644bb892513961144225844d035201ba032c05f05fa070448e814107ba0bf41328cf119be0a8403282a108da2262037c4fd047618fc2db85b10c6616f403740d581aa110426c8449088213740ce40d580b226b2046c577011a111a035c503113209840e9806b000614cc0b2815480bf108402f814d088d017e08a84b50922290c203845d024a03940ec805f1c02108406a8e8d04c20d640a082b700062cdc5cc875b19e6337c29b8212822b15b40bc82d3003e00c408a80e4829b065c072c125080e1084072856d029a111c10b8ece829b0d5c5214125896a12441ee847d0dad039625a849104c2101c0ec800314861174072889900d611f40a0814c81cb12d42488407084204940a08c4308fa0392092c40703b2290c22e84b50a0a09840018cdf19e6115400640d3819e034c14c84b91e050426084868a8173042405c40f193d21e1a063c4a502c501fe29480810a0621ac03f887c8103220c0bf808100e6031c1a58a87024a0d2c44c89910ada278c1a9897301e104960138182818f220c0bf808100e6031c2408124818f220c0bf8081018e04965438a8f14be2264250899111ce0544316860315da1e1a078c21f11cd031e28180f104f60de435681f70312031c4c58773129622e4092898c818f031c52c8a5b139e103446c40c78722031c3e387c50f52087c3c840c790e62bb40e180c68313207c52e87c910e62822078c503031a06242508a29131629ec3e280f114b106262818189031b063440f41898a3e06244b18a2714561ecc50e820b083e3cb42fd852b137d06260d58189103221b43e1838d13b906260d2817b0ef90206040818910b90646251823d03d1063653f8a2d14ba03c43e4418988fa387448481839132239c130804713c50206040823100b105ae0b58816810329344b88503092229243f184a7096a08c452589210102280414b860f01b6182a0bfc85d01d205f6005887a82f312d403d417388c21b5c15040e9892603a2063c9b111a6031c503416b80e221ac1c6877c82cf0b8c262405587c201520b2c25707ea037a08dc11b04a1055667a845119c1054e3b782650cf6011a0a8c4670619053e1348131822206141668130808714c41718042829b0f5466f414b87ea34b41ca84fd05de) (q (ReplayFast.packedGroup 6 0x15842828047034e00ac024846109e6141c33085a90cb616cc2a980530072039402689a912ae07140fc81e4809b18fc41c40398062014401580490096118427985070842013401c4053903218fc417403980fe00c40258081004a19ac2b0850500a200ac024846109e6141c33186210cb234c433086330cb618442d9842110da021435a8375071e089c75684ab094e0bfc18b84d10a963a9422d8e0104060d14034803900a62b2421b83ee80ff00c402580510056012423084f30a0e1964698865b0c2217f403f86bb094e21b41c08ea4810300ac024804b008e118427985070cc6188432c8d310cb618442fe85b30cba139416b80510d7621b406a80890102025404d89870c7e276a04dc03100560124210804b08c213cc28386630c420b5c32d85fd00a21aec43684e50cba035430886591a6202240408095044e135405288148103011c48789010df60204498409583522052044c0510d76011c47486e7116e2314040c0810d3101fe02380510d7621b435a807f11d224c40d48986809700c401580490096129c02381ed1d1a069c73282d70a16014432d86590bfa34c403f404b884202240258e8c80ff011c35d886d0d6a12ba018c00b0062031c41840318056025400583db006201fc32d85b301233c5c77a883081030fdc5e883f70c921ad41c78ead05220a3c1ba8385021202e42f78dc71c760fbc1f68487072e0d2203fce970d8d01de015807708d211b43f8407788c23a340d3802b113211d446480ab1179014640b80770076014403f887a80a301444418879105a1df411d828b01910146028884c80ef21e4440817d00ee02b44418421037600ac0ae8663046e21aa03bc07700a30144440817d00a22204018888309de14740408231008600ac04882a101360a844ee891113c20f5c18e40918462010c028809108c220b404dc70d0ffe06a43f34091818a20b2040c0511322002c4c582311206252c4bd88190062220c28e84f50086020404884a3103e10841e785070cc218cc32d85fd117226340e2809b004a069c6fb409b85ae0d5c1cf8253092d020601584751171014601f83df046200fc40b82fd01020edc3f3886b02d60144065839113ba026c3e140cb82d621ac302811b03522442028c52900a100f601e80c780162144023800b112a0a2c27a848b08c21304253828b09ea14ba05ec86d18422062057c313005700ac431407b894a0582015c0af046201ec015884880f702bc03d8231109101ee3f180bd102601ec01d8861035a0aac3bc818504da313c1e2885e817b01ec01d886108ce204c0d6807b05561de40c2826d18a2144c624402b8fc60aac41481c503a600aa057c7e3017a218405788ff07fe00a2057c7e300f600ec1ff886108ce02bc3fd40bd807601ee05e886700f60a841ff882909ea05b4284865b0b661fec251881f0b861f8a05ec0bd10c2013c03dc07b10c202f6005886680f7031c414807b017a069c74680090ff502f643380bd0462257c33680aa80f7031c056882910ce204c08b88690cfe13ec3fd84a70176002403d40c78196219c056882909ea108423087e30a12196c2d985c3103225bc06389788197219c056882908420314355881912de25e467e80c7809a25c2062c4210886069c0a080aa817b0d0424f40bb846203840274047804e02b4018800b017614141308831111e21443f582a9038a11ac0f180471086200c0f081d503423a2205dc031003a206425a8e87098214ec141846107e6207427885090cca174c156884b028a0ac2052c50504961c342dd83cd16810256005881a80bf12ec087404987a61b7a01ec00b1061009e0188076803b13b4013803d0062002c04a886d1096142c32d86590cc616cc30885bd0c0e188402f80a513a629ac77a863f009229641fa871f04c637e409e839516ae00742298a3880bf00f40188095001601dc02f897e812b00f4005803100ee009c27684d9012a0e4c052850b0cb6199430885d3096a125c1a283eb07e616ac1418d2d055a28c2052c03d0062017c03b4095806201dc43d805f80be029404a40b38832107c556403d8a0625d401e80b30a0622640368e1d020e000a059c5031216226403688c109da136405986290c622b744d0805f00b206ec40f846104ce25da059c5031216206430980b30996207a059c50309b212d424b8381132102b625a805f05d6025602f800902f100f62818837012a00f2052c503005e013a04ac5031132009c4ba80e912e6222c11d888110ce14841fa82c901be107c1a28a43113900f62818893007a025428187f0812b140c44c897300cb087c292810c807b140c41b4027825e140c1d180650346226405d80a5007a009c0238261012a15b40bb82190a4625cc10f40a58a06050424280a508fa013c02c40a58a3e140c1d18899017605dc0d684670942058a032c5030282029454c847d1c3a01641188064814b21b41c8850313d622640a082fd017614a4052821f0a420202052c50311dd0256118805e806308c40184073903e128c45182a1103e207414988fc806301cc09780310d5a0a8404a8646806301cc01882970c16183c04ec0db0a7901ce02f8072806301cc02f80d309b601cc052860f068e01640fa803102921b4404e40a585421ab404a82ba80e7002c05680a50a5201cc17e808102e612d40698231019a0d140778884815b) (ReplayFast.packedGroup 6 0xc003c24f009204ec03840038222001c3b780131c3a000c00d802304622f8c3f68451089e2f6c5f284b306fe00cc0768129178a010c05a8ba4803700242408013800e0444022801b15aa013c5ed80130fd9001e02f8009022201645ed803f00a6007c006811907622f8421981cd000e0cec19b8e190462009c01e405f822204ac5d24059801200fc0888053003e0cc41978ad517c6077c06b40539c3a0874001404f802e2f640178bdc803f007c022c9ad011635045ec8bdd0186008401582f517b5010645384a511b900f63508bc4803f007c56a402780120dcc28b4025801201ac004800d1b2220643b984a7102a07c4411401d89020022005c03b00130444040800907c20c9c55c818100790026004800b094a0072004c009004e128c00ec0ad00f9002624983dd02820034004802505ee014400e80410135007602284011a2900260048493038205041ee809b00fe00740208d168097005459940258cd60092021c2fb1c8200cc010808280372f8c00d8bd91b4a2f6c0218bdc8037006c5ee4047985204b462e404587fa0fd4029402b85fe00aa021c309005500de183802a806b0c2c0154031861e00aa017c317005500b618d802a803f01e4015401d88da00aa00dc31500550066180802a802b0c84015401385de00aa007c2ff01ba0062006c00d002a140c009801f001e12fc2c98ec8802b004c00f81e1006d004e009801d0a7d004e009801f001a0054281851304b9005600f82608027006c09f801d005a006c0068bab082602fc0b88169002a004c23e80fb011a02aa00ac00d001e120425480151a85004e007800d08c2004c013402d803e05bc017802d003a011401d80a4805f12d474384d907f500b6017816f008a14cc016402f803e00ec130402d803e3624130401f803615b4007860f052e007404e860a8027012c005400f801e00bc00d400f801e140c056400f8036011c0068009003e14f429d829f015a0114240800f053e07cc201864f002609fc100835f0422397401882ae802709cc0098207014e0b5200fc4bf0019004e1ae83f1040d003600d801f008e130425b843b053e08cc25386d7002608c400e81ab00c200b412f8239001a145c13e802703ce017a00fc01d053a1c0402789c7134a1ccc00f84e10086013c02c806f0069013e36b82970c1e182c11a863b0019007e36b801f0c4a01640274061805a1b44237402d8a7614fc14f846e803f00b414e81d700b2007c3058e6f0a7e0a7c399825f006b06e428b828100fd007e344853d006a007c13c827508ad013e027804504fd017e02885210136002c05980e3011230ec472404f853e033c124816f03dd01160a48d2f02020112025c0950205011e77280131df50056015803b0a263cac00a811c8037006c281804b0a2e011c091801a8097011c12f4015837200ac0898d3f13d2005406c40478036011c240806a808f006c01f85030a2e1b5c02580b1008e130425381f7007608c411a83df009e0d7405480210459013e08883b706be0b5c027804d011e01c478b824f08ce027a027c0510d421fbc3f2843d0fd501360dc81db0d422b440ef8bc2808f36e46d6835e808b35dc27140439b46074200dce1d003608c401bc261008a000a00dc01b003a3b9425a82cb1d0e05d410d8ecb00be025a00dc09b004e021420f801b00da01cc03b8047012213fc12084a30006098400e897500d200dc253848d0c7a0e44321401b804e13ac04d841f003a006c02681910085006e00e801b00f900de159853c8037026c20f81a90946006c0fe804e8037026c27f85c3021a16dc2d8800b0c6616f402c8d8b08c20a0c77e86d8801f006c77d8ad900c6019c0078037014e0182056c2310159002e00588928167002c059404580160112036c00b00d902b6005814e8157002c07840a5801604c2020c00b0081026e0058898812b002c12640918016254a044c00b12e5021600582c68103002c143407f80161fc203ec00b101101de005895c80e7002c4aa406980162612029c00b154d013e00589b8809b002c46a40478016242a021c00b115d00f60058874804f002c44e402585c201f2005c047004a002c118803c8017002c027881b009e2064021802b008e009c056848500a2051c4114027809e009c005846b009a2672027c027009a06e402781a9001614140888f1704ca2f12027c04d0016200a023c04d054204bc00584090a0e196c2d980911035009e0278027008d013e02780ad008f011c3f9402589260092023c04f00d2011c3f4801b00a20fdc17584a70d02159423083d700a501a602887e50fd20fdc02784ef0a3a0f3c3a28565068a129c75282a10fde13e43ec405388423c04015404780161fac01280530fb6011c3ef80690b2e069c0af84b080d3143432d85b3026e3772029c7e907ae00ac1e787db11a2059c02387e9079e238c1eb802b026e24fa027c00b0fd50136021802480970acc4544049820a1dba01cc52d054900c600f80210851009601885050056011c02480250542013c28686610c66012c40f8be90c8e128c01c404b8542012428686610c66196c2d982a1008e134c323804b106a0f2c403404b89461f64405880507061fda01cc505009e207c35b8072804b00ac0188049008e141421080250462002405d844104c20a8c03b857119a602dc67140258062012c04080250cd6))) (q (ReplayFast.packedGroup 4 0x3c59a40138022004c023811117b9004e000801118ba03dc5ee805d02f6028a008c0010309003e000800f030a3172007c075027204cc6f28bdc8007241c0044001801200ec0098001007221bc28e823110e200a43fe40018012003c01d802500060004009803f076e03043c0839100ca1e0a001c003001f002401d82310d41000e00480710002009401f83b7074e20aa000c009004a00ec118800f003e0004128863f00e100060048001001e00e401f80030a260b9a007c01100030024118803b004e1e8c6b28023007e0cc46dc8111004a02f4050800117922f0c5e3801b08a2003a008c009046200ec0068013004a00cc28e803d00e2118c00886b2807b0024118803b004a046c302805a8073003443b40279c3a009a019c025036e015c08d40278012000c0888013007e144c01284eb004e21b4006803b046201342318093036d009e00480030222004c01f8513004a003401d8231009a118c359807101fe03e2011c06b0011006e00480030372044401f8513004a2af45e58f1701321aca009c00900761dbc012801311ba23ac00d88c68027012411880130045006e38a805080271dbc0128049003601ec0094023801200ec006802511c614b4020851d0529007e01c80248037002426784cd004a259c01f4013804a0c4411d88a48007) (q (ReplayFast.packedGroup 3 0x440888005000e2ed4000801308ce00745f1400582220044024800f1769000e1ef8003002e001400480af006e005407589ad010e153466a40178012000c002801501d626b40438cd9004200ac0e44015802a006400b804b19bd005600d80af002a2cc200dccd9005e2cda00cc037006a2cda000c0010aa1004e0008526801f000407a40098a360022006c00104bd00160048005190e003c01d87730ede06b43c0400580120004009800d00763c1c24081b909b600146fe8054800b0004007800505e1004e1ef8ce90032004c66e40198032062c59a401987be33a40168da519ad004e0188019166a26b466b400f8026) (ReplayFast.packedGroup 0 0x6800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21287 : (runProg 6 (evenMask 217) (s21287,get4 s21287 0) p21287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h43 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have good : Claims4 f s21287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4930 u14 14) u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1105 88),(R Z5524 u109 109),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z7183 u104 104),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3712⟩,⟨⟨Z166,(R (R (R Z5034 u14 14) u78 78) u109 109),Z166,Z166⟩,⟨(R Z1499 u125 125),(R (R Z5821 u109 109) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u120 Z2709 120),Z7497,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3884⟩,⟨⟨(R u65 Z430 65),(R (R Z5198 u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1820,Z6780,Z1820,Z1820⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7799,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z5377 u90 90) u106 106) u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u71 Z2023 71),Z6898,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3417,(R (R (R Z4745 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R (R Z5612 u106 106) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2538 121),Z7223,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762⟩,⟨⟨(R Z268 u14 14),(R (R Z5056 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1600 u91 91),(R (R Z5846 u112 112) u115 115),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2777 62),(R Z7589 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u43 Z512 43),(R Z5250 u109 109),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1836,(R Z6813 u104 104),Z1836,Z1836⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7849,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R u65 Z851 65),(R Z5406 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2159 u46 46),Z7040,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3501,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4972 u14 14) u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R (R Z5667 u106 106) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7284 u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3808⟩,⟨⟨(R u71 Z321 71),(R (R Z5086 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1672 1),(R Z6411 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7622,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R (R (R Z4084 u14 14) u78 78) u106 106)⟩,⟨⟨Z599,Z5301,Z599,Z599⟩,⟨(R Z1869 u104 104),Z6852,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z3261 u125 125) u128 128),Z4464⟩,⟨⟨Z921,(R (R Z5436 u91 91) u112 112),Z921,Z921⟩,⟨(R u43 Z2247 43),Z7080,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3575,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4996 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5768 u106 106) u112 112),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2666,(R Z7451 u28 28),Z2666,Z2666⟩,Z3862⟩,⟨⟨(R u7 Z341 7),(R (R Z5155 u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1744 102),Z6745,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2963 121),(R Z7751 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5342 u90 90) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1977,Z6879,Z1977,Z1977⟩,Z3357,(R Z4696 u115 115)⟩,⟨⟨Z986,(R (R Z5484 u91 91) u109 109),Z986,Z986⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),(R Z7134 u28 28),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112)⟩,Z3645,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4935 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5562 u109 109),Z1129,Z1129⟩,⟨(R (R Z2453 u107 107) u109 109),Z7195,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3718⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5038 u14 14) u78 78) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1559,(R Z5827 u109 109),Z1559,Z1559⟩,⟨Z2735,(R Z7527 u28 28),Z2735,Z2735⟩,(R Z3955 u115 115)⟩,⟨⟨Z456,(R Z5204 u90 90),Z456,Z456⟩,⟨Z1824,Z6789,Z1824,Z1824⟩,⟨(R (R Z3093 u28 28) u64 64),Z7812,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5390 u90 90) u109 109) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6917,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3430,(R (R (R Z4750 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),(R Z5626 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2556 u115 115),(R (R Z7252 u28 28) u104 104),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3778⟩,⟨⟨(R Z294 u78 78),(R (R Z5066 u84 84) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1605 u91 91),(R Z5853 u115 115),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2836,(R Z7593 u28 28),Z2836,Z2836⟩,(R Z4046 u76 76)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5270 u106 106) u112 112),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1846,Z6817,Z1846,Z1846⟩,Z3211,(R Z4364 u91 91)⟩,⟨⟨Z875,(R (R Z5411 u90 90) u115 115),Z875,Z875⟩,⟨(R u43 Z2194 43),Z7046,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3512,(R (R (R Z4805 u76 76) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4979 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R (R Z5682 u109 109) u115 115),Z1296,Z1296⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7401 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3830⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5097 u84 84) u91 91) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1695 65),Z6724,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2941 57),Z7627,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4096 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5315 u90 90) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1894 u38 38),(R Z6858 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3321,(R (R Z4563 u106 106) u112 112)⟩,⟨⟨Z938,(R (R Z5447 u91 91) u112 112),Z938,Z938⟩,⟨(R u43 Z2251 43),(R Z7090 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3610,(R (R Z4879 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5001 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5773 u106 106) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2674,Z7465,Z2674,Z2674⟩,Z3868⟩,⟨⟨(R u71 Z365 71),(R (R Z5171 u84 84) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1762 u106 106),Z6751,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7759 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u71 Z740 71),(R Z5348 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1987 7),Z6885,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375,(R Z4708 u115 115)⟩,⟨⟨Z1032,(R (R Z5490 u91 91) u112 112),Z1032,Z1032⟩,⟨Z2313,(R Z7147 u104 104),Z2313,Z2313⟩,Z3661,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R Z5571 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2472,Z7200,Z2472,Z2472⟩,Z3735⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5043 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1572,(R Z5834 u109 109),Z1572,Z1572⟩,⟨Z2745,Z7543,Z2745,Z2745⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R Z5214 u91 91) u109 109),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1828,Z6799,Z1828,Z1828⟩,⟨Z3106,(R Z7824 u104 104),Z3106,Z3106⟩,(R Z4308 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5395 u90 90) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6929,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3447,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5632 u112 112),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2572,(R Z7267 u104 104),Z2572,Z2572⟩,Z3787⟩,⟨⟨(R u7 Z312 7),(R Z5072 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5864 u115 115),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2850 u56 56),Z7602,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z550,(R Z5276 u106 106),Z550,Z550⟩,⟨Z1853,(R Z6840 u28 28),Z1853,Z1853⟩,(R Z3234 u64 64),(R Z4404 u115 115)⟩,⟨⟨Z887,(R (R Z5423 u91 91) u109 109),Z887,Z887⟩,⟨(R u43 Z2207 43),Z7051,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3563,(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4985 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5688 u112 112) u115 115),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2623,Z7409,Z2623,Z2623⟩,Z3839⟩,⟨⟨(R u71 Z331 71),(R (R Z5105 u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1703 65),Z6734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2945 57),(R Z7738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5322 u90 90) u91 91) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1900 102),(R Z6864 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3333,(R Z4586 u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5466 u91 91) u106 106) u112 112),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2255,(R Z7102 u104 104),Z2255,Z2255⟩,Z3616,(R (R Z4888 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5016 u14 14) u78 78) u106 106) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1470 u30 30),(R (R Z5781 u106 106) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2681,Z7472,Z2681,Z2681⟩,Z3876⟩,⟨⟨(R u1 Z389 1),(R (R Z5178 u84 84) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u43 Z1779 43),Z6757,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u57 Z3020 57),(R Z7764 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R u71 Z748 71),(R (R Z5355 u90 90) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3382,(R (R (R Z4734 u14 14) u76 76) u78 78)⟩,⟨⟨Z1058,(R Z5495 u91 91),Z1058,Z1058⟩,⟨(R Z2320 u46 46),Z7155,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3689,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5596,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u57 Z2509 57),Z7211,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1588,(R Z5841 u112 112),Z1588,Z1588⟩,⟨(R (R Z2767 u118 118) u125 125),Z7561,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4002 u76 76)⟩,⟨⟨Z493,(R Z5218 u91 91),Z493,Z493⟩,⟨Z1832,(R Z6808 u28 28),Z1832,Z1832⟩,⟨(R (R Z3120 u122 122) u128 128),Z7829,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5401 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z6997 u28 28),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3471,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4965 u14 14) u78 78) u91 91),Z35,Z35⟩,⟨Z1235,(R Z5645 u115 115),Z1235,Z1235⟩,⟨Z2582,Z7275,Z2582,Z2582⟩,Z3801⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1649 88),Z6155,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u120 Z2860 120),Z7612,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z557,(R Z5291 u109 109),Z557,Z557⟩,⟨Z1860,(R Z6845 u28 28),Z1860,Z1860⟩,Z3257,Z4422⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5429 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u43 Z2243 43),Z7075,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3569,(R (R Z4842 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4990 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1364 u28 28),(R (R Z5762 u106 106) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2635,Z7419,Z2635,Z2635⟩,Z3858⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5149 u84 84) u106 106) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1726,Z6740,Z1726,Z1726⟩,⟨(R u121 Z2955 121),(R Z7744 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z5332 u90 90) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1957 102),Z6868,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3351,(R Z4666 u112 112)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5471 u91 91) u106 106),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2261,(R Z7129 u28 28),Z2261,Z2261⟩,Z3635,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5029 u14 14) u78 78) u109 109) u112 112),Z161,Z161⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5788 u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2689 u56 56),Z7486,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3880⟩,⟨⟨(R u65 Z418 65),(R Z5189 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6761,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7772,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4188 u84 84)⟩,⟨⟨Z758,(R Z5362 u90 90),Z758,Z758⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,(R (R (R Z4739 u14 14) u76 76) u78 78)⟩,⟨⟨Z1075,(R Z5504 u91 91),Z1075,Z1075⟩,⟨(R u43 Z2407 43),(R Z7164 u104 104),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3696,(R (R Z4923 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4931 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5531,Z1108,Z1108⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7189,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3713⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5035 u14 14) u78 78) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1553,(R (R Z5822 u109 109) u112 112),Z1553,Z1553⟩,⟨(R (R Z2716 u84 84) u115 115),Z7499,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3885⟩,⟨⟨(R u65 Z431 65),(R (R Z5200 u90 90) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1821,(R Z6783 u28 28),Z1821,Z1821⟩,⟨(R u121 Z3045 121),(R Z7808 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5378 u90 90) u106 106),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z2035,Z6899,Z2035,Z2035⟩,Z3422,(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1171 71),(R Z5613 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2541 121),Z7224,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5057 u84 84) u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1601 u91 91),(R Z5848 u112 112),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u62 Z2781 62),(R Z7590 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z514,(R Z5251 u112 112),Z514,Z514⟩,⟨Z1837,Z6814,Z1837,Z1837⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7850,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4352 u91 91) u115 115)⟩,⟨⟨(R u65 Z853 65),(R Z5407 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2160,Z7041,Z2160,Z2160⟩,Z3503,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4973 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),(R Z5668 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7285 u104 104),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3823⟩,⟨⟨(R u71 Z322 71),(R (R Z5087 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2938 57),(R Z7623 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4091 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z620 u14 14),Z5302,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1870 u104 104),Z6854,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3317,(R Z4486 u112 112)⟩,⟨⟨Z924,(R Z5437 u91 91),Z924,Z924⟩,⟨(R u43 Z2248 43),Z7082,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3579,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4997 u14 14) u78 78) u115 115),Z88,Z88⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5769 u106 106) u112 112) u115 115),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2668,Z7461,Z2668,Z2668⟩,Z3863⟩,⟨⟨(R u7 Z343 7),(R (R Z5156 u84 84) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u102 Z1750 102),Z6746,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7752 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4140 u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R Z5344 u90 90) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1981 7),Z6880,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3359,(R Z4702 u115 115)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z5486 u91 91) u109 109),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7135 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3649,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4936 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),(R Z5564 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2459,(R Z7197 u104 104),Z2459,Z2459⟩,Z3719⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5040 u14 14) u78 78) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1560,(R (R Z5830 u109 109) u115 115),Z1560,Z1560⟩,⟨Z2740,(R Z7528 u28 28),Z2740,Z2740⟩,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z461 u14 14),(R Z5206 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1825,Z6790,Z1825,Z1825⟩,⟨(R (R Z3094 u28 28) u64 64),Z7813,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5391 u90 90) u109 109),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6924,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3443,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4956 u14 14) u78 78) u91 91) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5627 u109 109) u115 115),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3780⟩,⟨⟨(R u7 Z302 7),(R Z5067 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1606,(R Z5856 u115 115),Z1606,Z1606⟩,⟨Z2843,(R Z7594 u28 28),Z2843,Z2843⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5271 u106 106),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1847,Z6820,Z1847,Z1847⟩,Z3231,(R Z4366 u91 91)⟩,⟨⟨Z877,(R Z5413 u90 90),Z877,Z877⟩,⟨(R u43 Z2196 43),(R Z7048 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3522,(R (R Z4812 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4981 u14 14) u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5683 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2616,Z7403,Z2616,Z2616⟩,Z3833⟩,⟨⟨(R u71 Z327 71),(R (R Z5098 u84 84) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1698 65),Z6727,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2942 57),Z7628,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5319 u90 90) u91 91) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1895 u38 38),Z6859,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3326,(R Z4567 u106 106)⟩,⟨⟨Z940,(R Z5452 u91 91),Z940,Z940⟩,⟨(R u43 Z2252 43),Z7093,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3613,(R (R Z4882 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1447,(R (R Z5774 u106 106) u115 115),Z1447,Z1447⟩,⟨Z2675,(R Z7469 u104 104),Z2675,Z2675⟩,Z3873⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5172 u84 84) u112 112),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7760 u28 28) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u71 Z742 71),(R Z5350 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),Z6886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3376,Z4720⟩,⟨⟨Z1046,(R (R Z5492 u91 91) u112 112),Z1046,Z1046⟩,⟨(R Z2316 u46 46),Z7152,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3663,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),(R Z5580 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7201,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5045 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1577,(R Z5837 u109 109),Z1577,Z1577⟩,⟨Z2758,Z7548,Z2758,Z2758⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5215 u91 91) u112 112),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1829,(R Z6801 u104 104),Z1829,Z1829⟩,⟨Z3117,(R Z7825 u104 104),Z3117,Z3117⟩,(R Z4310 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5397 u90 90) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3449,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4961 u14 14) u78 78) u91 91) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5633 u112 112) u115 115),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2576,Z7268,Z2576,Z2576⟩,Z3789⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 Z1637 88),(R Z5868 u115 115),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2851,Z7605,Z2851,Z2851⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z551,(R (R Z5285 u109 109) u112 112),Z551,Z551⟩,⟨Z1854,(R Z6841 u28 28),Z1854,Z1854⟩,Z3254,Z4408⟩,⟨⟨Z897,(R (R Z5424 u91 91) u112 112),Z897,Z897⟩,⟨(R u43 Z2210 43),Z7069,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3564,(R (R Z4830 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R Z5691 u112 112),Z1358,Z1358⟩,⟨Z2629,(R Z7413 u28 28),Z2629,Z2629⟩,Z3840⟩,⟨⟨(R u71 Z332 71),(R (R Z5107 u84 84) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1704 65),Z6735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),(R Z7739 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z5323 u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1903 102),Z6865,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3337,(R Z4646 u109 109)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R Z5467 u91 91) u106 106),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2256,Z7104,Z2256,Z2256⟩,Z3619,(R (R Z4889 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5017 u14 14) u78 78) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1484,(R (R Z5782 u106 106) u115 115),Z1484,Z1484⟩,⟨Z2682,(R Z7479 u104 104),Z2682,Z2682⟩,Z3877⟩,⟨⟨(R u1 Z392 1),(R Z5181 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1788,Z6758,Z1788,Z1788⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7765 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5356 u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3384,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90)⟩,⟨⟨Z1070,(R Z5498 u91 91),Z1070,Z1070⟩,⟨Z2401,Z7156,Z2401,Z2401⟩,Z3690,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5597,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u57 Z2512 57),(R Z7217 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5050 u14 14) u78 78) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1589,(R Z5842 u112 112),Z1589,Z1589⟩,⟨(R (R Z2769 u118 118) u125 125),Z7562,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u43 Z497 43),(R Z5227 u109 109),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7843 u104 104),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u65 Z845 65),(R (R Z5402 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2140,Z7012,Z2140,Z2140⟩,Z3472,(R (R (R Z4784 u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4966 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),(R Z5646 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2584,Z7276,Z2584,Z2584⟩,Z3803⟩,⟨⟨(R u71 Z318 71),(R (R Z5082 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6363 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2865,(R Z7613 u104 104),Z2865,Z2865⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨Z559,(R Z5292 u112 112),Z559,Z559⟩,⟨Z1864,(R Z6846 u28 28),Z1864,Z1864⟩,(R (R Z3258 u125 125) u128 128),(R Z4430 u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z5431 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u43 Z2244 43),(R Z7077 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3570,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4992 u14 14) u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5763 u106 106) u109 109) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2637,Z7420,Z2637,Z2637⟩,Z3859⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1734 u38 38),Z6741,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7747 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z5336 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6874 u104 104),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3352,(R Z4670 u112 112)⟩,⟨⟨Z973,(R (R Z5472 u91 91) u106 106),Z973,Z973⟩,⟨Z2262,(R Z7130 u28 28),Z2262,Z2262⟩,Z3637,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5030 u14 14) u78 78) u109 109),Z162,Z162⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5817 u109 109) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u120 Z2703 120),(R Z7491 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3881⟩,⟨⟨(R u65 Z421 65),(R Z5192 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6762,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u57 Z3031 57),Z7779,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4213 u106 106)⟩,⟨⟨Z777,(R (R (R Z5374 u90 90) u106 106) u109 109),Z777,Z777⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106)⟩,⟨⟨Z1076,Z5509,Z1076,Z1076⟩,⟨Z2411,(R Z7165 u104 104),Z2411,Z2411⟩,Z3707,(R (R Z4925 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4932 u14 14) u78 78) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1114 88),(R Z5549 u106 106),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z7192 u28 28),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3715⟩,⟨⟨(R Z189 u76 76),(R (R (R Z5036 u14 14) u78 78) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1554,(R Z5824 u109 109),Z1554,Z1554⟩,⟨Z2719,(R Z7524 u28 28),Z2719,Z2719⟩,Z3886⟩,⟨⟨Z440,(R Z5202 u90 90),Z440,Z440⟩,⟨Z1822,Z6786,Z1822,Z1822⟩,⟨Z3071,(R Z7809 u104 104),Z3071,Z3071⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5380 u90 90) u106 106),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z2048,Z6900,Z2048,Z2048⟩,Z3427,(R (R (R Z4747 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R Z5615 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2542 121),Z7225,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u102 Z289 102),(R (R Z5058 u84 84) u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1602 u91 91),(R Z5849 u112 112),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u62 Z2790 62),(R Z7591 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4032 u76 76) u115 115)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5256,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1838,Z6815,Z1838,Z1838⟩,(R u62 Z3181 62),(R Z4356 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z5408 u90 90) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2161 u46 46),(R Z7043 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3505,(R (R Z4799 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4975 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1280 121),(R Z5670 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2610 u122 122),Z7287,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3824⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5092 u84 84) u91 91) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1692 65),Z6714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2939 57),(R Z7624 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4092 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z621 u14 14),Z5308,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1871,Z6855,Z1871,Z1871⟩,Z3318,(R Z4494 u115 115)⟩,⟨⟨Z926,(R (R Z5438 u91 91) u115 115),Z926,Z926⟩,⟨(R u43 Z2249 43),(R Z7085 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3589,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4998 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5770 u106 106) u112 112),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2669,(R Z7463 u104 104),Z2669,Z2669⟩,Z3864⟩,⟨⟨(R u71 Z361 71),(R (R Z5168 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1754,Z6749,Z1754,Z1754⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R Z5345 u90 90) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1984 7),Z6881,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372,(R Z4704 u115 115)⟩,⟨⟨(R Z994 u28 28),(R (R Z5488 u91 91) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7136 u28 28),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3651,(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R Z5565 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2461,Z7198,Z2461,Z2461⟩,Z3722⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5041 u14 14) u78 78) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1566,(R (R Z5831 u109 109) u115 115),Z1566,Z1566⟩,⟨Z2741,(R Z7529 u28 28),Z2741,Z2741⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z462 u14 14),(R Z5207 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1826,Z6791,Z1826,Z1826⟩,⟨(R (R Z3097 u28 28) u64 64),Z7822,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4294 u90 90) u115 115)⟩,⟨⟨Z811,(R (R (R Z5392 u90 90) u109 109) u115 115),Z811,Z811⟩,⟨(R Z2055 u56 56),Z6925,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3445,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4958 u14 14) u78 78) u91 91) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5628 u109 109),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2566,(R Z7254 u28 28),Z2566,Z2566⟩,Z3782⟩,⟨⟨(R u7 Z309 7),(R (R Z5068 u84 84) u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5858,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2848 u56 56),(R Z7595 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z547,(R (R Z5272 u106 106) u115 115),Z547,Z547⟩,⟨Z1848,Z6822,Z1848,Z1848⟩,(R Z3232 u64 64),Z4372⟩,⟨⟨Z879,(R Z5414 u90 90),Z879,Z879⟩,⟨(R u43 Z2198 43),Z7049,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3525,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4983 u14 14) u78 78) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5685 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2619,Z7404,Z2619,Z2619⟩,Z3835⟩,⟨⟨(R u71 Z329 71),(R (R Z5100 u84 84) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1700 65),Z6731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2943 57),(R Z7734 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4100 u14 14) u78 78)⟩,⟨⟨Z705,(R (R (R Z5320 u90 90) u91 91) u112 112),Z705,Z705⟩,⟨Z1897,Z6861,Z1897,Z1897⟩,Z3328,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨Z942,(R Z5453 u91 91),Z942,Z942⟩,⟨Z2253,(R Z7097 u28 28),Z2253,Z2253⟩,Z3614,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1461,(R Z5777 u106 106),Z1461,Z1461⟩,⟨Z2676,Z7470,Z2676,Z2676⟩,Z3874⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z5173 u84 84) u112 112) u115 115),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u43 Z1767 43),(R Z6754 u28 28),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z3018,(R (R Z7761 u28 28) u104 104),Z3018,Z3018⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5351 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3378,Z4730⟩,⟨⟨Z1051,(R (R Z5493 u91 91) u112 112),Z1051,Z1051⟩,⟨(R Z2318 u46 46),(R Z7153 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3668,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z5582,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7202,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5046 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1581,(R (R Z5838 u112 112) u115 115),Z1581,Z1581⟩,⟨Z2761,(R Z7557 u104 104),Z2761,Z2761⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5216 u91 91),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1830,Z6802,Z1830,Z1830⟩,⟨(R (R Z3118 u122 122) u128 128),Z7827,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5398 u90 90) u112 112) u115 115),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6961 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3469,(R (R (R Z4763 u76 76) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4962 u14 14) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5636 u112 112),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2579,(R Z7273 u104 104),Z2579,Z2579⟩,Z3799⟩,⟨⟨(R u7 Z315 7),(R (R Z5075 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1638,Z5871,Z1638,Z1638⟩,⟨(R u120 Z2853 120),(R Z7607 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R (R Z4062 u14 14) u78 78) u91 91)⟩,⟨⟨Z553,(R Z5286 u109 109),Z553,Z553⟩,⟨Z1858,(R (R Z6843 u28 28) u104 104),Z1858,Z1858⟩,Z3255,Z4416⟩,⟨⟨Z909,(R Z5425 u91 91),Z909,Z909⟩,⟨(R u43 Z2212 43),(R Z7072 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3566,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4987 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1362 u28 28),Z5707,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3841⟩,⟨⟨(R u71 Z333 71),(R Z5113 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1706,(R Z6738 u28 28),Z1706,Z1706⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u7 Z714 7),(R (R Z5325 u90 90) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1923 u109 109),Z6866,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3339,(R Z4650 u112 112)⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z5468 u91 91) u106 106) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z2258,Z7105,Z2258,Z2258⟩,Z3620,(R Z4893 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5019 u14 14) u78 78) u106 106),Z141,Z141⟩,⟨Z1487,(R Z5784 u106 106),Z1487,Z1487⟩,⟨Z2686,(R Z7481 u104 104),Z2686,Z2686⟩,Z3878⟩,⟨⟨(R u1 Z398 1),(R Z5182 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1813 u107 107),(R Z6759 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3022 57),(R Z7766 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5357 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385,(R (R (R (R Z4736 u14 14) u76 76) u78 78) u91 91)⟩,⟨⟨Z1072,(R (R Z5501 u91 91) u115 115),Z1072,Z1072⟩,⟨(R u43 Z2402 43),Z7157,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3691,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5609 u106 106) u109 109),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u57 Z2516 57),Z7220,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3759⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5052 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1594,(R (R Z5843 u112 112) u115 115),Z1594,Z1594⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7568 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u43 Z500 43),(R Z5237 u106 106),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1834,Z6811,Z1834,Z1834⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7844 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u65 Z847 65),(R (R Z5403 u90 90) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2151,Z7037,Z2151,Z2151⟩,Z3495,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4967 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),(R (R Z5665 u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2585,(R Z7278 u104 104),Z2585,Z2585⟩,Z3805⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5083 u84 84) u90 90) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1663 1),Z6395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2877 u115 115),Z7614,(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R (R (R Z4082 u14 14) u78 78) u106 106)⟩,⟨⟨Z561,(R (R Z5293 u112 112) u115 115),Z561,Z561⟩,⟨(R Z1865 u104 104),(R Z6847 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z3259 u125 125) u128 128),(R Z4442 u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5433 u91 91) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u43 Z2245 43),Z7078,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3572,(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4994 u14 14) u78 78) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1366 u28 28),(R (R Z5764 u106 106) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2638,(R (R Z7448 u28 28) u104 104),Z2638,Z2638⟩,Z3860⟩,⟨⟨(R u7 Z338 7),(R (R Z5151 u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1735 u38 38),(R Z6743 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2961 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z5338 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z6876 u104 104),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z3353,(R Z4671 u112 112)⟩,⟨⟨Z974,(R (R (R Z5481 u91 91) u109 109) u112 112),Z974,Z974⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R Z7132 u28 28) u104 104),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,Z3641,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5031 u14 14) u78 78) u109 109) u115 115),Z163,Z163⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5818 u109 109) u112 112) u115 115),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u120 Z2704 120),Z7494,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3882⟩,⟨⟨(R u65 Z422 65),(R (R Z5193 u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1818,Z6763,Z1818,Z1818⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7795,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u71 Z2021 71),(R Z6896 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3413,(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z5514 u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u43 Z2413 43),Z7167,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3708,(R (R (R Z4927 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4933 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5561 u109 109) u115 115),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7193,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3716⟩,⟨⟨(R Z190 u84 84),(R (R (R (R Z5037 u14 14) u78 78) u112 112) u115 115),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1557,(R Z5826 u109 109),Z1557,Z1557⟩,⟨Z2722,(R (R Z7526 u28 28) u104 104),Z2722,Z2722⟩,(R Z3915 u91 91)⟩,⟨⟨Z450,(R (R Z5203 u90 90) u115 115),Z450,Z450⟩,⟨Z1823,(R Z6788 u104 104),Z1823,Z1823⟩,⟨(R Z3092 u64 64),(R Z7810 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5381 u90 90) u106 106),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z2052 u38 38),(R Z6912 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3428,(R (R (R Z4749 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1174 71),(R (R Z5625 u109 109) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2550 121),(R Z7250 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩,⟨⟨(R u102 Z292 102),(R (R Z5063 u84 84) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1604 u91 91),(R Z5852 u112 112),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2825,(R (R Z7592 u28 28) u104 104),Z2825,Z2825⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5269 u106 106) u109 109),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1842,Z6816,Z1842,Z1842⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4362 u91 91)⟩,⟨⟨Z864,(R (R Z5410 u90 90) u115 115),Z864,Z864⟩,⟨(R Z2162 u46 46),Z7045,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3506,(R (R Z4800 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4978 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5671 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7322 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3825⟩,⟨⟨(R u71 Z325 71),(R (R Z5096 u84 84) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1694 65),Z6718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),(R Z7625 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4094 u14 14) u78 78) u112 112)⟩,⟨⟨Z625,Z5309,Z625,Z625⟩,⟨(R Z1893 u38 38),Z6856,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3319,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z935,(R (R Z5444 u91 91) u106 106),Z935,Z935⟩,⟨(R u43 Z2250 43),Z7088,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3591,(R (R (R Z4878 u76 76) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5000 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5772 u106 106) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2670,Z7464,Z2670,Z2670⟩,Z3866⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z5170 u84 84) u109 109),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u102 Z1757 102),Z6750,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7754 u28 28) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4149 u84 84) u106 106)⟩,⟨⟨(R u71 Z739 71),(R Z5346 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373,(R Z4706 u115 115)⟩,⟨⟨Z1023,(R (R (R Z5489 u91 91) u112 112) u115 115),Z1023,Z1023⟩,⟨Z2310,Z7145,Z2310,Z2310⟩,Z3656,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z5570 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2463,Z7199,Z2463,Z2463⟩,Z3733⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5042 u14 14) u78 78) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1571,(R Z5833 u109 109),Z1571,Z1571⟩,⟨Z2744,(R Z7541 u104 104),Z2744,Z2744⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5212 u91 91) u106 106),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1827,(R Z6796 u28 28),Z1827,Z1827⟩,⟨Z3105,(R Z7823 u104 104),Z3105,Z3105⟩,(R Z4306 u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5393 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6927 u104 104),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3446,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4959 u14 14) u78 78) u91 91) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1222 88),(R Z5631 u109 109),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2567,(R Z7255 u28 28),Z2567,Z2567⟩,Z3784⟩,⟨⟨(R u7 Z310 7),(R Z5071 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5859,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2849 u56 56),(R Z7596 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z548,(R Z5275 u106 106),Z548,Z548⟩,⟨Z1852,(R Z6839 u28 28),Z1852,Z1852⟩,(R Z3233 u64 64),(R Z4384 u106 106)⟩,⟨⟨Z882,(R Z5419 u91 91),Z882,Z882⟩,⟨(R u43 Z2204 43),Z7050,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3530,(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4984 u14 14) u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1312 u28 28),(R Z5687 u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2620,Z7407,Z2620,Z2620⟩,Z3837⟩,⟨⟨(R u71 Z330 71),(R (R Z5101 u84 84) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1701 65),Z6733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2944 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4103 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z707 7),(R (R Z5321 u90 90) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1898 102),Z6863,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3331,(R Z4582 u106 106)⟩,⟨⟨Z943,(R (R (R Z5465 u91 91) u106 106) u109 109),Z943,Z943⟩,⟨Z2254,Z7100,Z2254,Z2254⟩,Z3615,(R (R (R Z4884 u76 76) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5015 u14 14) u78 78) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1469 u30 30),(R Z5778 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2680,Z7471,Z2680,Z2680⟩,Z3875⟩,⟨⟨Z387,(R (R Z5176 u84 84) u112 112),Z387,Z387⟩,⟨(R u43 Z1773 43),Z6756,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z3019 57),(R Z7763 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u71 Z746 71),(R (R Z5353 u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3380,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩,⟨⟨Z1054,(R (R Z5494 u91 91) u115 115),Z1054,Z1054⟩,⟨(R Z2319 u46 46),Z7154,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3670,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5591 u112 112),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2507,(R Z7210 u104 104),Z2507,Z2507⟩,Z3739⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1583,(R Z5839 u112 112),Z1583,Z1583⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7559 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R Z5217 u91 91) u115 115),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1831,Z6806,Z1831,Z1831⟩,⟨(R (R Z3119 u122 122) u128 128),Z7828,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R Z4316 u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z5399 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2100 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3470,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5637 u112 112),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2581,Z7274,Z2581,Z2581⟩,Z3800⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 Z1640 88),Z6103,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u120 Z2859 120),Z7608,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z4064 u14 14) u78 78) u91 91)⟩,⟨⟨Z555,(R Z5288 u109 109),Z555,Z555⟩,⟨Z1859,(R Z6844 u28 28),Z1859,Z1859⟩,Z3256,Z4420⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5426 u91 91) u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,Z3568,(R (R Z4839 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4989 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5761 u106 106) u109 109) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2634,(R Z7418 u104 104),Z2634,Z2634⟩,Z3854⟩,⟨⟨Z334,(R Z5136 u84 84),Z334,Z334⟩,⟨Z1712,Z6739,Z1712,Z1712⟩,⟨(R u57 Z2948 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4118 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),(R (R Z5326 u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6867,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3341,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5469 u91 91) u106 106),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z2259,(R Z7128 u28 28),Z2259,Z2259⟩,Z3633,(R (R Z4897 u76 76) u115 115)⟩⟩,⟨⟨⟨Z155,(R (R (R Z5020 u14 14) u78 78) u106 106),Z155,Z155⟩,⟨Z1490,(R Z5785 u106 106),Z1490,Z1490⟩,⟨(R Z2687 u56 56),Z7484,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3879⟩,⟨⟨(R u65 Z415 65),(R Z5188 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6760,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u57 Z3029 57),(R Z7768 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4186 u84 84)⟩,⟨⟨Z754,(R Z5361 u90 90),Z754,Z754⟩,⟨(R u71 Z2016 71),Z6893,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386,(R (R (R Z4738 u14 14) u76 76) u78 78)⟩,⟨⟨Z1073,(R (R Z5502 u91 91) u115 115),Z1073,Z1073⟩,⟨Z2404,(R Z7163 u104 104),Z2404,Z2404⟩,Z3694,(R (R (R Z4922 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R Z5611 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),(R Z7222 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨Z247,(R (R Z5053 u14 14) u78 78),Z247,Z247⟩,⟨Z1595,(R (R Z5845 u112 112) u115 115),Z1595,Z1595⟩,⟨(R Z2771 u125 125),(R Z7588 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u43 Z503 43),(R Z5248 u106 106),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1835,Z6812,Z1835,Z1835⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7846 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4346 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5404 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2157 u46 46),Z7038,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3498,(R (R Z4795 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4971 u14 14) u78 78) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),(R Z5666 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2602,(R Z7283 u104 104),Z2602,Z2602⟩,Z3806⟩,⟨⟨(R u71 Z320 71),(R (R Z5084 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1666 1),(R Z6409 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u88 Z2911 88) 120),Z7616,(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,(R (R (R Z4083 u14 14) u78 78) u106 106)⟩,⟨⟨Z564,(R Z5294 u112 112),Z564,Z564⟩,⟨(R Z1867 u104 104),Z6850,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z3260 u125 125) u128 128),(R Z4450 u115 115)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5435 u91 91) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u43 Z2246 43),Z7079,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3574,(R (R Z4864 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4995 u14 14) u78 78) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5766 u106 106) u109 109),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2639,(R Z7449 u28 28),Z2639,Z2639⟩,Z3861⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5152 u84 84) u106 106) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1741,Z6744,Z1741,Z1741⟩,⟨(R u121 Z2962 121),(R Z7750 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5340 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6878,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3355,(R Z4676 u115 115)⟩,⟨⟨Z980,(R (R Z5482 u91 91) u109 109),Z980,Z980⟩,⟨(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),(R Z7133 u28 28),(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112)⟩,Z3642,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5032 u14 14) u78 78) u109 109),Z164,Z164⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5819 u109 109) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2706,(R Z7496 u104 104),Z2706,Z2706⟩,Z3883⟩,⟨⟨(R u65 Z424 65),(R Z5196 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1819,Z6766,Z1819,Z1819⟩,⟨(R u57 Z3033 57),(R Z7798 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4258 u90 90)⟩,⟨⟨(R Z780 u14 14),(R (R Z5376 u90 90) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2022 71),Z6897,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415,(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112)⟩,⟨⟨(R u88 Z1103 88),(R Z5516 u115 115),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2425,Z7170,Z2425,Z2425⟩,Z3710,(R (R (R Z4929 u14 14) u78 78) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21287 ok21287)
