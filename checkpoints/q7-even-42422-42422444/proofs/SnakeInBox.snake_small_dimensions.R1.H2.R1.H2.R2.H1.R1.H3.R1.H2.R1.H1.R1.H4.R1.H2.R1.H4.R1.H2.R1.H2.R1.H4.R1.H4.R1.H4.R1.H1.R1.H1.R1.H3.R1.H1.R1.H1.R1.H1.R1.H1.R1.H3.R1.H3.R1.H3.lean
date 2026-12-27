import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 855785094202769428) (lf 90117)) (node (lf 1008894837821505680) (lf 17046683702) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 9371846808334429126708) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 1008922871206690900) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1138699) (lf 810742494416699403) (lf 7453232287984164061210) (lf 1138699)) (node (lf 96768164659336) (lf 136354072559706) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 1035933474257109046) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 9150621008329054142554) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 954868679756480523) (lf 7453340380972290916390) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 9371846795140289593372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7010555456314998652936) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558611) (lf 1117021359777448042) (lf 891820485338775620) (lf 102814874558611)) (node (lf 34638576050203) (lf 9371810775139363586092) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704933445) (lf 9150666030031676768320) (lf 5704933445) (lf 5704933445)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 13691347020) (lf 999880488116797460) (lf 1204359)) (node (lf 15235113123) (lf 119859653066816) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150469) (lf 8855392017465150701620) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025113761) (lf 9150593983432754987092) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95117487743109) (lf 98959670804487) (lf 8191210137324945391642) (lf 95117487743109)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 1144026463994478646) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772442827) (lf 9371999954911015813216) (lf 15772442827) (lf 15772442827))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 7231979454286396899370) (lf 10403094675)) (node (lf 132504104607917) (lf 8634058096983858167836) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 9371981919621785370682) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121139304) (lf 7674737322161552801800) (lf 8121139304) (lf 8121139304))) (node (node (lf 17594132414484) (lf 123155772080156) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 1026915279752052780) (lf 35738356244535) (lf 35738356244535)) (node (lf 5839167561) (lf 1035937872303800392) (lf 5839167561) (lf 5839167561)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 8191147084731138834454) (lf 2483134469)) (node (lf 11611185285) (lf 131954818023496) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 9150566944242804670516) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1035947767908483158) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 1144013269854748683) (lf 7453340377673756033056) (lf 385055)) (node (lf 26391299309580) (lf 810733698457960476) (lf 26391299309580) (lf 26391299309580)) (node (lf 129207314784459) (lf 136347495612470) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114685647) (lf 6272523563778688778248) (lf 17114685647) (lf 17114685647))) (node (node (lf 46732801122309) (lf 125353654517846) (lf 891809490222497840) (lf 46732801122309)) (node (lf 12550824099) (lf 9150638988642703196188) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 8265096213702441074752) (lf 132506252353743) (lf 132506252353743)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 9371999926323713490988) (lf 140200551866543) (lf 140200551866543)) (node (lf 51683154018330) (lf 9150639012831959007304) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211583) (lf 6272568606372032331796) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 864776899690758172) (lf 999881587628425238) (lf 188423)) (node (lf 88859811120685952352403462) (lf 128657088397396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9150639001836842729524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369535652) (lf 1080990361923141718) (lf 15369535652) (lf 15369535652))) (node (node (lf 1695903) (lf 128652189450294) (lf 855785095276511268) (lf 1695903)) (node (lf 4228243499) (lf 85767678771228) (lf 4228243499) (lf 4228243499)) (node (lf 14027432139) (lf 1080989262411497526) (lf 14027432139) (lf 14027432139)) (node (lf 16174940336) (lf 7453160220494521352200) (lf 16174940336) (lf 16174940336))) (node (node (lf 10256777031044682629126) (lf 1053965467436007520) (lf 111063023288394) (lf 10256777031044682629126)) (node (lf 101167217803412) (lf 954857684640120876) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609772716176) (lf 8855419045659984740416) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 8264979113515059462196) (lf 106115691323553) (lf 106115691323553)) (node (lf 1745053) (lf 8265123241897275113548) (lf 1745053) (lf 1745053)) (node (lf 3178833) (lf 7305631310497920057364) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 9328574471) (lf 101165002719252) (lf 155659)) (node (lf 1008911880453062800) (lf 12482953274) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161633475) (lf 8265060178308352278580) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479582) (lf 1080980466318360660) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 614411) (lf 864785695783780396) (lf 7453250302382673575962) (lf 614411)) (node (lf 1400875) (lf 128657893703776) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 954873077803057206) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 9150666044325327929434) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940553) (lf 1026926277485690944) (lf 8191246172719034187814) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 9371864809538799108124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712335) (lf 9150485882748046737466) (lf 1712335) (lf 1712335)) (node (lf 8523800679) (lf 855785093397463048) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 1144046256076603504) (lf 936857581124190278) (lf 120409073901723)) (node (lf 34088820228122) (lf 8486403088396713525292) (lf 34088820228122) (lf 34088820228122)) (node (lf 46734747664404) (lf 8265060189303468556360) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195163) (lf 7453232280287582666764) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 1106006) (lf 7453178242589612261398) (lf 1335435)) (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 1008905279020646452) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 8855464092651374805076) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 900818890849321012) (lf 7453376403172240179226) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (node (lf 936859236700815496) (lf 1026937269984591926) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175161575) (lf 9371981942711529554020) (lf 16175161575) (lf 16175161575))) (node (node (lf 12013723795) (lf 981901276328181844) (lf 7453376411968333201450) (lf 12013723795)) (node (lf 16174686353) (lf 8486511165991677591580) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 900825484362317888) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712122552) (lf 8191264170624869285896) (lf 16712122552) (lf 16712122552))) (node (node (lf 88521223397525) (lf 131951865233436) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 8265123224305089069100) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120885321) (lf 8265123239698251857992) (lf 8120885321) (lf 8120885321)) (node (lf 3309863) (lf 7305766414088694906892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 16643981319) (lf 7453340372176197894166) (lf 9463472261)) (node (lf 15369281669) (lf 13690912844) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 8634085131775761973300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 1026943867054456918) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 105562444922934) (lf 7453376406470775062560) (lf 1187979)) (node (lf 97318390292621) (lf 7822230220953321111580) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 1035947767908483126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144046262452797646) (lf 7453115184498247565320) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 117110136283283) (lf 136348770959446) (lf 999895881279586352) (lf 117110136283283)) (node (lf 29140480991253) (lf 9372062967922403770396) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 8855392024062220468288) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 8191020978444014092300) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287689374) (lf 864790088797044788) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14698504347) (lf 954875276960628812) (lf 14698504347) (lf 14698504347)) (node (lf 3350935) (lf 7453160227091591118868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 6493974574551758274586) (lf 1237127)) (node (lf 11879637157) (lf 14630469718) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 954865381221548086) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007367) (lf 1144046255204073558) (lf 15504007367) (lf 15504007367))) (node (node (lf 1140957193) (lf 139647305891894) (lf 7453367401470543560740) (lf 1140957193)) (node (lf 12819243183) (lf 1035913683047727132) (lf 12819243183) (lf 12819243183)) (node (lf 13758980237) (lf 1080990361923141686) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 7453178234893030866952) (lf 811091) (lf 811091))) (node (node (lf 10134634630) (lf 1117015861950873696) (lf 7453367415764194721854) (lf 10134634630)) (node (lf 34638307581975) (lf 1026915279751790636) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 8486511185782886891584) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 7231817308207136849932) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777233) (lf 12885426230) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624206496) (lf 8043645206227906461748) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034775) (lf 8855446073854818779212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342673) (lf 828752501322055700) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 12080734260) (lf 7674728321559367811092) (lf 548883)) (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (node (lf 42336097181763) (lf 9150503893848021368884) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 8486484175180238897236) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 94567328825388) (lf 792718203792261146) (lf 1663115)) (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047028805) (lf 1117002666804314166) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 8634103170363527299168) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7674638256168252833928) (lf 1144019867797536832) (lf 909818391173873702) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 8634031075386093895708) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 1144016568389910586) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7453340364479616499720) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 98966515908636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 117112082825364) (lf 9150503904843137646664) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326235) (lf 7305676342096147333132) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 15033491552) (lf 7305658333195195957270) (lf 1597603)) (node (lf 10773348923200854310916) (lf 112163608428616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1080962874132316212) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 8855473099850629562452) (lf 7181459523) (lf 7181459523))) (node (node (lf 7527046286980775231620) (lf 1008905281637974068) (lf 7453223284083444187168) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 774704901438930972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 1117009263874179126) (lf 1663051) (lf 1663051)) (node (lf 17114734823) (lf 9150639029324633423974) (lf 17114734823) (lf 17114734823))) (node (node (lf 7748434236364146507923) (lf 1008922874092453972) (lf 909828291610361904) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8634103132980131954716) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 918839882871832640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523792446) (lf 5682263784414951669772) (lf 8523792446) (lf 8523792446))) (node (node (lf 88521223348365) (lf 11543167020) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 8634085127377715462188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120967241) (lf 8486511190180933402696) (lf 8120967241) (lf 8120967241)) (node (lf 3244331) (lf 7453367388276404027404) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 17046683655) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 125906229436549) (lf 131955086458956) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 8486529193584326639668) (lf 56630151028807) (lf 56630151028807)) (node (lf 57181383442468) (lf 1117015860944044118) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695889) (lf 5771804683) (lf 8191264183819008819232) (lf 1695889)) (node (lf 96768634470540) (lf 8633886960198017777692) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535388921869) (lf 1144034160575987766) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262184165550) (lf 5682263782215928414216) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 810733704834072708) (lf 1035947770391609434) (lf 104465953521726) (lf 810733704834072708)) (node (lf 3557064724) (lf 8043591158634331406380) (lf 3557064724) (lf 3557064724)) (node (lf 123709085524113) (lf 1053947873035206720) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326211) (lf 6124994649384040972300) (lf 3326211) (lf 3326211))) (node (node (lf 10805829787) (lf 112162266251316) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 981883680853508148) (lf 1581121) (lf 1581121)) (node (lf 1843419) (lf 8855392030659290234956) (lf 1843419) (lf 1843419)) (node (lf 3162439) (lf 6272586620770541846548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188959098322862084) (lf 1008892084880637963) (lf 6272631660065350516762) (lf 1188959098322862084)) (node (lf 11879637129) (lf 15704342614) (lf 11879637129) (lf 11879637129)) (node (lf 1035937878814244998) (lf 1026922976333217846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 8634085152666482901082) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 8191264186018032074788) (lf 2214731785)) (node (lf 1433771) (lf 7084387479601361141788) (lf 1433771) (lf 1433771)) (node (lf 13758931085) (lf 1144046255204073526) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 7453205256490795139080) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1080989262411497483) (lf 891817186803892286) (lf 50031738724379)) (node (lf 531458844581576726) (lf 7084387488397454164012) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107586579) (lf 8486529200181396406336) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 6272613637970259607564) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 704566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 8633941016587685855284) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 8634103159368411021388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277151) (lf 7453232284685629177876) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 891794097059708948) (lf 1138821)) (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 8412724220483030745172) (lf 6510223393) (lf 6510223393))) (node (node (lf 80999653353768227677749252) (lf 1053936880133685292) (lf 999900282681540634) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 139653278580836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436416009) (lf 1008918473160097846) (lf 5436416009) (lf 5436416009)) (node (lf 7181451338) (lf 8855473106447699329120) (lf 7181451338) (lf 7181451338))) (node (node (lf 5570207763) (lf 954875280517398604) (lf 792726999885283370) (lf 5570207763)) (node (lf 12953460909) (lf 1035913683047989276) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 7453367386077380771848) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 8634031084182186917932) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376054807) (lf 8486457146985404858440) (lf 6376054807) (lf 6376054807)) (node (lf 3277089) (lf 7453277316283856453644) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 15301640203) (lf 828755799991205910) (lf 1409359877)) (node (lf 15369281699) (lf 123158724870216) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 8412697181293080428596) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 9150666041026793046100) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 1035926879670681652) (lf 792721502327144480) (lf 647185)) (node (lf 26941055131661) (lf 8412490002516081475612) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 125351037157430) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734767) (lf 9372063014101892137072) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801122323) (lf 1117009264881107028) (lf 855780693203468336) (lf 46732801122323)) (node (lf 3959873587) (lf 8634112140179386712092) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 9150503900445091135552) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783935) (lf 6272559594774731063308) (lf 17114783935) (lf 17114783935))) (node (node (lf 720662262378037388) (lf 116559775957036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405471) (lf 9371972904725949218860) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 9371954905720602493000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 909804097522712588) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 7674755344256643710998) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 119860995244116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 9371972909123995729972) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369781444) (lf 1080989262411497558) (lf 15369781444) (lf 15369781444))) (node (node (lf 1302663) (lf 123154631229494) (lf 7453232293481722200100) (lf 1302663)) (node (lf 3288719403) (lf 837755296490635292) (lf 3288719403) (lf 3288719403)) (node (lf 43985633099788) (lf 1080987063388209206) (lf 43985633099788) (lf 43985633099788)) (node (lf 7584153648) (lf 7231790284410349322248) (lf 7584153648) (lf 7584153648))) (node (node (lf 7822230220957683957892) (lf 1117012563684425818) (lf 999907981276201030) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 8633886968994110799916) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 8265123235300205346880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260681) (lf 7453160222693544607756) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (node (lf 35738289045536) (lf 1080962874132054068) (lf 35738289045536) (lf 35738289045536)) (node (lf 1843413) (lf 1053954470104973388) (lf 1843413) (lf 1843413)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989885118226438) (lf 1053928084040663068) (lf 7453223280784909303834) (lf 1188989885118226438)) (node (lf 12416491657) (lf 123159932829786) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 105558888153142) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 8855464095949909688410) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 1080966172666970123) (lf 7453277330577507614758) (lf 5436088337)) (node (lf 1450033) (lf 8412580074508629049372) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8265006138411358617658) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7453232278088559411208) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1053968765970890854) (lf 8191291221909447508030) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 8412580083304722071596) (lf 16711622837) (lf 16711622837)) (node (lf 14698569923) (lf 8855473088855513284672) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 8191075021639542636556) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 15435874358) (lf 106113677893777) (lf 106113677893777)) (node (lf 3615931174303144902723) (lf 8265042163909842763828) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 105785658228184424395685918) (lf 9150639015030982262860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211625) (lf 7453250299084138692628) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 891813891221798932) (lf 155653)) (node (lf 1008911880453079196) (lf 105565599039546) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 7822338320538517733428) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 1026937269984608340) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 106507) (lf 810742500255236140) (lf 6494019610548032061466) (lf 106507)) (node (lf 101166211170440) (lf 139652607492186) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 1080969471201902646) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 9371981937213971415130) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 105558888153099) (lf 7305793449980110340134) (lf 14026940557)) (node (lf 11216124835161333678124) (lf 8412634117704157593628) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448523) (lf 9371810782835944980538) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7305703361494888349704) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 1144042957541720170) (lf 936856481612562500) (lf 120409073885339)) (node (lf 32439015923739) (lf 7822320301741961707564) (lf 32439015923739) (lf 32439015923739)) (node (lf 5704933397) (lf 9372026958916594040896) (lf 5704933397) (lf 5704933397)) (node (lf 3293463) (lf 6272640659568023879692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 14228185172) (lf 5903651740395191353366) (lf 1335431)) (node (lf 8338730055520019054755) (lf 123158187999296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9150539922645040398388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 9371954912317672259668) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552868493) (lf 98959670804491) (lf 855768598575562778) (lf 112711552868493)) (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614601) (lf 116554004594742) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772442795) (lf 9150666047623862812768) (lf 15772442795) (lf 15772442795))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 7453340383171314171946) (lf 12013707411)) (node (lf 132503030833297) (lf 8855419025868775440412) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 9150639005135377612858) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040054) (lf 8191246156226359771144) (lf 2040054) (lf 2040054))) (node (node (lf 17594132414476) (lf 125354795368476) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956091) (lf 1053936877918928940) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120885333) (lf 1053952271081717832) (lf 8120885333) (lf 8120885333)) (node (lf 3211559) (lf 999900281742016524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 15704612970) (lf 909828289865531414) (lf 4630618117)) (node (lf 15369347237) (lf 136352864600136) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 9371927873127721943092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442819) (lf 1053962166686400598) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 102258474139659) (lf 7674701306558673305632) (lf 647199)) (node (lf 24741830492172) (lf 6862999529118679597084) (lf 24741830492172) (lf 24741830492172)) (node (lf 8043708269824413548682) (lf 139646433148982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114685615) (lf 6493884492663606050824) (lf 17114685615) (lf 17114685615))) (node (node (lf 10182836931262867980292) (lf 126452897726550) (lf 7674755358550294872112) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 9371999917527620468764) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 8412670166292385923136) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866527) (lf 9150666019036560490540) (lf 140200551866527) (lf 140200551866527)) (node (lf 50033282596890) (lf 9371999941716876279880) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244351) (lf 828744804740546580) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 900805696709787676) (lf 6051252716781923729434) (lf 319495)) (node (lf 15503515811) (lf 131955623329876) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 9371999930721760002100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1144040757645852758) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 131948911968267) (lf 909828290805055524) (lf 1695919)) (node (lf 4228243495) (lf 981870486713974812) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1117018059967332406) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 1080987063388209163) (lf 114361558171728) (lf 84023517546408279781031942)) (node (lf 34638307680295) (lf 94563771793452) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 6493947545257412608012) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8855274923874838855732) (lf 106115288670369) (lf 106115288670369)) (node (lf 1679517) (lf 9150566957436944203852) (lf 1679517) (lf 1679517)) (node (lf 3211601) (lf 7453205263087864905748) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 10469212171) (lf 7453340371076686266388) (lf 286731)) (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8412634130898297126964) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 1117009263874195540) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155211) (lf 954857684640038919) (lf 828759098794573850) (lf 1155211)) (node (lf 32438747504683) (lf 131956428636256) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416069) (lf 109956934729782) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 9372026973210245202010) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 1035933476740448320) (lf 891803992664358950) (lf 11879587985)) (node (lf 11216124835161333661712) (lf 8043735265026314502172) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 13893198023) (lf 9371846811632964010042) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 909828288926007304) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 1144050653854679160) (lf 999907975907491910) (lf 120409073868947)) (node (lf 32438948806682) (lf 9150485875051465343020) (lf 32438948806682) (lf 32438948806682)) (node (lf 14295916693) (lf 8412634141893413404744) (lf 14295916693) (lf 14295916693)) (node (lf 3244315) (lf 6494019602851450667020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 1138774) (lf 7453205264187376533526) (lf 1597579)) (node (lf 29140078338053) (lf 131954281152576) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853827) (lf 1026919677798563892) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 9150611997831264501844) (lf 7181475939) (lf 7181475939))) (node (node (lf 7526974222789667537028) (lf 918833289358835764) (lf 7674755346455666966554) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 139654083887216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514207752328) (lf 1035944469373550646) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114734827) (lf 9150639028225121796196) (lf 17114734827) (lf 17114734827))) (node (node (lf 14161207443) (lf 1008922871206674439) (lf 7674755355251759988778) (lf 14161207443)) (node (lf 132504104607889) (lf 8634085118581622439964) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 8043681241621995257920) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039992) (lf 936823496263729160) (lf 2039992) (lf 2039992))) (node (node (lf 10805813403) (lf 136349911810076) (lf 10805813403) (lf 10805813403)) (node (lf 34638576148527) (lf 9150566939844758159404) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510256201) (lf 8412697192288196706376) (lf 6510256201) (lf 6510256201)) (node (lf 3326247) (lf 7453340366678639755276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 8191210135125922136086) (lf 10000343173)) (node (lf 99517413499013) (lf 123158993305676) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435608825923) (lf 8855446060660679245876) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731139264549) (lf 1035951066443415638) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1187975) (lf 112159514787894) (lf 8191246169420499304480) (lf 1187975)) (node (lf 97318390243469) (lf 8043591149838238384156) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1053962166686400566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144046262452797614) (lf 7674476113383164837896) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 99516339626117) (lf 139647305891926) (lf 909831590682116158) (lf 99516339626117)) (node (lf 3557179428) (lf 810742494550982700) (lf 3557179428) (lf 3557179428)) (node (lf 123709085556881) (lf 9371900858127027437632) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 666609717644263436) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 12080037940) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751483038) (lf 918833285130797108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245066907) (lf 8265096220299510841420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178821) (lf 675621314945531924) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 85771235803164) (lf 7010483408616565243930) (lf 1368199)) (node (lf 12416508069) (lf 15033172054) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 102260353220662) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007335) (lf 1144050653250650198) (lf 15504007335) (lf 15504007335))) (node (node (lf 2214731789) (lf 864793392365174842) (lf 7453376408669798318116) (lf 2214731789)) (node (lf 1450159) (lf 1053928081825644572) (lf 1450159) (lf 1450159)) (node (lf 14027432133) (lf 1144040757645852726) (lf 14027432133) (lf 14027432133)) (node (lf 811059) (lf 8191047997842755108872) (lf 811059) (lf 811059))) (node (node (lf 10604437638) (lf 1117015860944044043) (lf 8191237178713918963774) (lf 10604437638)) (node (lf 65425170161687) (lf 1035922479140749356) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107619411) (lf 8855446067257749012544) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 7305604284502109274124) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 13422362678) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115221553312) (lf 8265006135112823734324) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034767) (lf 9150593979034708475980) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342675) (lf 7453223277486374420500) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548899) (lf 1105974) (lf 882786897804951572) (lf 548899)) (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (node (lf 46734412128323) (lf 9371864822732938641460) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338129) (lf 8634058127770183745620) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 981879286095626284) (lf 882806692369694746) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 128658162139236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899512329) (lf 1144024264971190326) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860044872) (lf 8855464099248444571744) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1204243) (lf 954873081225707592) (lf 7010555475006696325162) (lf 1204243)) (node (lf 12953460911) (lf 8855392004271011168284) (lf 12953460911) (lf 12953460911)) (node (lf 1695943) (lf 8486484160886587736122) (lf 1695943) (lf 1695943)) (node (lf 7986667575) (lf 8191210127429340741640) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 10469425180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 8265096202707324796972) (lf 102816351084699) (lf 102816351084699)) (node (lf 5839151127) (lf 954873077937373256) (lf 5839151127) (lf 5839151127)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 15033171979) (lf 7453232285785140805654) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 116561655005256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 1116991671688151092) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459491) (lf 9150621005030519259220) (lf 7181459491) (lf 7181459491))) (node (node (lf 139275) (lf 1008905281906409524) (lf 7453232291282698944544) (lf 139275)) (node (lf 8633913991695749628042) (lf 774704903586414620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081294923) (lf 1144030862041055286) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175128783) (lf 9371999958209550696550) (lf 16175128783) (lf 16175128783))) (node (node (lf 1220629) (lf 1035944471856726100) (lf 101166881767472) (lf 1220629)) (node (lf 3959857203) (lf 8855464061865049227292) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 8265060184905422045248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826907979838) (lf 5903624713299868942348) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10805813397) (lf 105564659515436) (lf 10805813397) (lf 10805813397)) (node (lf 96114251527134608856825886) (lf 9150593961442522431532) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1549304248956272712) (lf 8634085142770878251080) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3260715) (lf 7453376395475658784780) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 17046757502) (lf 7453376400973216923670) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 136353133035596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8634103146174271488052) (lf 56630687899719) (lf 56630687899719)) (node (lf 55531914428452) (lf 1144037459110920278) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1302667) (lf 9328836662) (lf 909815092638990368) (lf 1302667)) (node (lf 95119165653132) (lf 8855247889082935050268) (lf 95119165653132) (lf 95119165653132)) (node (lf 42336231399437) (lf 1026943867054456886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144042963649282222) (lf 5903624711100845686792) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 954848892909928580) (lf 1053962168901124186) (lf 909834889216999492) (lf 954848892909928580)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178546321) (lf 1080969471202082880) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1008905279020384308) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794261) (lf 9150539935839179931724) (lf 1794261) (lf 1794261)) (node (lf 3211591) (lf 6493947549655459119124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 1008892087766876188) (lf 6493992588950267789338) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 16107044950) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177416278150) (lf 1035930175722176566) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 1026922978950807610) (lf 909817291662245924) (lf 3288473609)) (node (lf 12819226791) (lf 8264979100320919928860) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 1144050653250650166) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 720650714149552136) (lf 2023635) (lf 2023635))) (node (node (lf 32437673615379) (lf 1117018061242564708) (lf 7674755366246876266558) (lf 32437673615379)) (node (lf 531454995955236886) (lf 9371783753541599313964) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 102157552558725185994768402) (lf 8634103152771341254720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3326223) (lf 7010483400919983849484) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 14630469686) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644342851) (lf 8855301945472603127860) (lf 6644342851) (lf 6644342851)) (node (lf 52232909938767) (lf 9150611993433217990732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3318163) (lf 6494019607249497178132) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 7674755343157132083220) (lf 1204357)) (node (lf 15235063971) (lf 112163071557696) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 8412670159695316156468) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332622835744) (lf 8486511196778003169364) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 81000833945388945089052676) (lf 1080958477897957420) (lf 101165405372442) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 128658296356966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 1035940071326974006) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181451306) (lf 9150621011627589025888) (lf 7181451306) (lf 7181451306))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 909828291207708714) (lf 1812127763)) (node (lf 11879686289) (lf 1053928081825906716) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434573) (lf 8855464078357723643962) (lf 62127843434573) (lf 62127843434573)) (node (lf 139654621749478) (lf 7674728314962298044424) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 9150539918246993887276) (lf 102816283967642) (lf 102816283967642)) (node (lf 5839052823) (lf 8634031099575349706824) (lf 5839052823) (lf 5839052823)) (node (lf 3195173) (lf 792710507210866700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 8486484157588052852788) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9372026969911710318676) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 1053941278180196404) (lf 909828290536620064) (lf 385035)) (node (lf 24741897609229) (lf 8633850931400998748188) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 126450683002934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114685671) (lf 5460866824533992112136) (lf 17114685671) (lf 17114685671))) (node (node (lf 29139004465157) (lf 1117009265149542484) (lf 7453367408067613327408) (lf 29139004465157)) (node (lf 12550840499) (lf 8855473069064303984668) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 9371864829330008408128) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114587327) (lf 6493920523659648335884) (lf 17114587327) (lf 17114587327))) (node (node (lf 1302559) (lf 11543429164) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 8855473077860397006892) (lf 140200686117051) (lf 140200686117051)) (node (lf 50033349713947) (lf 8634103157169387765832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 999876090070286348) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 85771235541020) (lf 8191264178321450680342) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 123159530176596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 8634112153373526245428) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369781412) (lf 1117018059967332438) (lf 15369781412) (lf 15369781412))) (node (node (lf 1433735) (lf 125351036895243) (lf 7453250307880231714852) (lf 1433735)) (node (lf 3288719399) (lf 864776894657511452) (lf 3288719399) (lf 3288719399)) (node (lf 42336164282380) (lf 1117015860944044086) (lf 42336164282380) (lf 42336164282380)) (node (lf 7583957040) (lf 7305577260705321746440) (lf 7583957040) (lf 7583957040))) (node (node (lf 954862087519248516) (lf 1144034161448697946) (lf 108864000032838) (lf 954862087519248516)) (node (lf 101167217918116) (lf 9150395803058917769260) (lf 101167217918116) (lf 101167217918116)) (node (lf 8855378520966094717072) (lf 8412697187890150195264) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293449) (lf 5903651734897633214476) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (node (lf 4362469408) (lf 1144013269854765108) (lf 4362469408) (lf 4362469408)) (node (lf 1843405) (lf 1080976068271849548) (lf 1843405) (lf 1843405)) (node (lf 3342663) (lf 7453178241490100633620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490004101) (lf 1080949681804935196) (lf 6272640667264605274138) (lf 13490004101)) (node (lf 12416589961) (lf 125358956118106) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 981890277923356726) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 9150612001129799385178) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 1080966174479351866) (lf 909828290939273254) (lf 5436219409)) (node (lf 35737416605713) (lf 9150449837458353291292) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 8412580091001303466042) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 6494019600652427411464) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 999903577860980798) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8486367059599694495788) (lf 16711688377) (lf 16711688377)) (node (lf 14698569875) (lf 9371981922920320254016) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 720652913172807692) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454621) (lf 15704342582) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 8486403092794760036404) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 9150666036628746534988) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3228009) (lf 828759098391920660) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 909828289731313684) (lf 286725)) (node (lf 8265006124671624773776) (lf 109963645616186) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 918833285802065972) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 1035944469373567060) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 221195) (lf 94561624227851) (lf 828755800259641370) (lf 221195)) (node (lf 101166882275464) (lf 125359358771296) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047028807) (lf 1116998268757737526) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 9150639022727563657306) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 1008911876090232843) (lf 7453367402570055188518) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 8633995046589074866204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 7822320309438543102010) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 1117024658312331376) (lf 7674755370644922777670) (lf 102815008776339)) (node (lf 34088820293674) (lf 900814489246040108) (lf 34088820293674) (lf 34088820293674)) (node (lf 46734814781461) (lf 9372062987713613070400) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326231) (lf 7010510422517748121612) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 14227767307) (lf 6272586621870053474326) (lf 1597575)) (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709957996704) (lf 8486529211176512684116) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 95118293049477) (lf 837768490630152203) (lf 7305793443383040573466) (lf 95118293049477)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 981901273039798326) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 9372026976508780085344) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 116557292945492) (lf 855777394668585002) (lf 14161191059)) (node (lf 12953460881) (lf 9150566931048665137180) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712122552) (lf 891787499989942280) (lf 16712122552) (lf 16712122552))) (node (node (lf 15944663597068) (lf 126454307012636) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356211759) (lf 1116987273641639980) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510272585) (lf 1080973869248593992) (lf 6510272585) (lf 6510272585)) (node (lf 3227943) (lf 101164465848332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 16107233392) (lf 999900282413105174) (lf 2483200005)) (node (lf 12148056197) (lf 139651399532616) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 8412724202890844700724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442787) (lf 1117012562409111638) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 102263909990454) (lf 8191210140623480274976) (lf 647215)) (node (lf 26391299260428) (lf 7084360458003596869660) (lf 26391299260428) (lf 26391299260428)) (node (lf 8634004080183119200394) (lf 1008926169741606966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114652879) (lf 7010393326728413020168) (lf 17114652879) (lf 17114652879))) (node (node (lf 10182981046450943836164) (lf 128652189450326) (lf 8191264192615101841456) (lf 10182981046450943836164)) (node (lf 837768498751226002) (lf 9150666010240467468316) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 8486457142587358347328) (lf 132505178579145) (lf 132505178579145)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 9372026947921477763116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070923) (lf 9150666034429723279432) (lf 14967070923) (lf 14967070923)) (node (lf 3277119) (lf 7010438369321756573716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 918820095219302428) (lf 6125039693076896153626) (lf 581639)) (node (lf 15503581351) (lf 136353669906516) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9372026952319524274228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1117021358502264918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574581133446) (lf 136348770959414) (lf 7453340379872779288612) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1008892084880850972) (lf 11879702699) (lf 11879702699)) (node (lf 13758980293) (lf 1144039658134208566) (lf 13758980293) (lf 13758980293)) (node (lf 974931) (lf 675614717875765256) (lf 974931) (lf 974931))) (node (node (lf 86871553228934) (lf 1080987065200279648) (lf 122058139566174) (lf 86871553228934)) (node (lf 34638307680279) (lf 981879282806997036) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839167571) (lf 9371927879724791709760) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 828747003226963980) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624272048) (lf 7822284277342989189172) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008926177527169180) (lf 8486511192379956658252) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3244369) (lf 720657311219318804) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 10470121500) (lf 7305793440084505690132) (lf 548875)) (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8486421107193269551156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621381278) (lf 1144030862041071700) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1269899) (lf 954857684640038923) (lf 7453277323980437848090) (lf 1269899)) (node (lf 32438613270563) (lf 136354475212896) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874309) (lf 1008916274136809526) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 9372063002007264231514) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14027071633) (lf 1053947875249963072) (lf 7674755353052736733222) (lf 14027071633)) (node (lf 11879702701) (lf 8412670146501176623132) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 9371900854828492554298) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 101164197412872) (lf 8523800631) (lf 8523800631))) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 936859780147445834) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 8633995055385167888428) (lf 105015911276715) (lf 105015911276715)) (node (lf 117112149942421) (lf 8486421118188385828936) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 828755799320117260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 14630469643) (lf 8191075027137100775446) (lf 1335443)) (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1035926877187522612) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 9371972926716181774420) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 954862086377865268) (lf 8191264180520473935898) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 139654620758136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362699792520) (lf 1053958868151468086) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175161551) (lf 9371999957110039068772) (lf 16175161551) (lf 16175161551))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 8191264189316566958122) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 9371954881531346681884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553310987325458780586000) (lf 9371846814931498893376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 999873891047030792) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 139648446742556) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 9371927868729675431980) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120967253) (lf 9150566955237920948296) (lf 8120967253) (lf 8120967253)) (node (lf 3162411) (lf 855760901994168332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 16643981323) (lf 855766399552307222) (lf 11074084997)) (node (lf 125906229502117) (lf 125358016593996) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 9150593965840568942644) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 1053965465221333078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302673) (lf 116553870131207) (lf 891800694129475616) (lf 1302673)) (node (lf 96768634470564) (lf 8412526031313100505116) (lf 96768634470564) (lf 96768634470564)) (node (lf 1679437) (lf 1080983764853276726) (lf 1679437) (lf 1679437)) (node (lf 1080992568866095278) (lf 630578721601978376) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 117110136348821) (lf 1008926172627337306) (lf 936853188446388286) (lf 117110136348821)) (node (lf 3557179412) (lf 7084360466799689891884) (lf 3557179412) (lf 3557179412)) (node (lf 132505178579089) (lf 981890277923536960) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 5682272791614206427148) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287591070) (lf 954862082686631988) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245001371) (lf 8412670172889455689804) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 6051225691885624573972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 981870486713761803) (lf 7305631313796454940698) (lf 1630343)) (node (lf 11208532105) (lf 15301640278) (lf 11208532105) (lf 11208532105)) (node (lf 927851487757353094) (lf 981886979388424246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 8412724223781565628506) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 918836587893719098) (lf 8191246171619522560036) (lf 3288473613)) (node (lf 11745452199) (lf 1080949679992520732) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 1117021358502264886) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 6272613635771236352008) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1117015862219309152) (lf 7453376422963449479230) (lf 1269787)) (node (lf 65424633159703) (lf 1080958476085542956) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 9150593972437638709312) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 7453178237092054122508) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 13690830902) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 8412580087702768582708) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 9371954907919625748556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342681) (lf 6272640663966070390804) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138742) (lf 7453376399873705295892) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 954862082821095476) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338081) (lf 9150566961834990714964) (lf 6510338081) (lf 6510338081))) (node (node (lf 24740957921293) (lf 1008900883859898412) (lf 909828290133966874) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 131956697071716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 954875276826345526) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 9150612004428334268512) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1543675923) (lf 1035937874518523976) (lf 7305703380186586021930) (lf 1543675923)) (node (lf 16174686383) (lf 1008892084881113116) (lf 16174686383) (lf 16174686383)) (node (lf 1827023) (lf 9150566947541339553850) (lf 1827023) (lf 1827023)) (node (lf 17114800375) (lf 855758702970912776) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539877081226) (lf 105563585773596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 8412670155297269645356) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376054855) (lf 8265096218100487585864) (lf 6376054855) (lf 6376054855)) (node (lf 3211553) (lf 765688909446594572) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 15033524320) (lf 8191102048734865047574) (lf 1089541)) (node (lf 11611185315) (lf 13422477384) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 1144013269855027252) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 9150639019429028773972) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 1026919677798285323) (lf 7453250305681208459296) (lf 253969)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 119852807929910) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175128751) (lf 9372026979807314968678) (lf 16175128751) (lf 16175128751))) (node (node (lf 29139004465171) (lf 1053958870366240852) (lf 7231979457584931782704) (lf 29139004465171)) (node (lf 3557187619) (lf 9150611967044938924060) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461164236816) (lf 8412634137495366893632) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523595838) (lf 6051198665889813790732) (lf 8523595838) (lf 8523595838))) (node (node (lf 10805813389) (lf 109962706092076) (lf 10805813389) (lf 10805813389)) (node (lf 96114251522628260181950494) (lf 9371954890327439704108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1794139) (lf 8855446071655795523656) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 891789699013197836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 17046790270) (lf 8191246163922941165590) (lf 13221601413)) (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 8855464075059188760628) (lf 47834057990211) (lf 47834057990211)) (node (lf 57181383196708) (lf 1035953265466703958) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1433739) (lf 119856096297014) (lf 8191291205416773091360) (lf 1433739)) (node (lf 96768634421388) (lf 9150395794262824747036) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388872717) (lf 1035951066443415606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248530) (lf 1080983766665396314) (lf 936856486981271620) (lf 954862087519248530)) (node (lf 101716973740181) (lf 8412526040109193527340) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 1116998268757917760) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 12080300084) (lf 12819112095) (lf 12819112095)) (node (lf 4362584112) (lf 1026919677798301748) (lf 4362584112) (lf 4362584112)) (node (lf 1794253) (lf 1008918473160179788) (lf 1794253) (lf 1794253)) (node (lf 3227975) (lf 828747003763834900) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 1026906486276390940) (lf 828752501724708890) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 16643981398) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 1116994970222805046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 9371954915616207143002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 1035930178205564986) (lf 6494019617145101828134) (lf 5435957257)) (node (lf 1433767) (lf 8855274910680699322396) (lf 1433767) (lf 1433767)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7453223270889304653832) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 1144039658134208523) (lf 8191264200311683235902) (lf 50031738740763)) (node (lf 12953526453) (lf 8043645201829859950636) (lf 12953526453) (lf 12953526453)) (node (lf 14295916739) (lf 9150611986836148224064) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 7305631306099873546252) (lf 3178773) (lf 3178773))) (node (node (lf 106113677910173) (lf 15033172022) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 7822320306140008218676) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 9371972922318135263308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342687) (lf 828755799856988180) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 13422911560) (lf 8191264177221939052564) (lf 1335429)) (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8486457135990288580660) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 8634085149367948017748) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 7305766421785276301338) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047028745) (lf 1053954470104891446) (lf 7047028745) (lf 7047028745)) (node (lf 7181254698) (lf 9371981940512506298464) (lf 7181254698) (lf 7181254698))) (node (node (lf 5570256915) (lf 1008918476045942860) (lf 936849888971980842) (lf 5570256915)) (node (lf 16174686381) (lf 1080949679992782876) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 9371972912422530613306) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 882780300735184904) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 10469687324) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 9371900847131911159852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232641372183) (lf 9150539933640156676168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 855785093665898508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 7305703369191469744150) (lf 4630585349)) (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 8634058110177997701172) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 9372062998708729348180) (lf 15772475619) (lf 15772475619))) (node (node (lf 647179) (lf 1080962874132037643) (lf 999900283084193824) (lf 647179)) (node (lf 26941055082509) (lf 8855211860285916020764) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 128649974693942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772475599) (lf 5682227753418909384712) (lf 15772475599) (lf 15772475599))) (node (node (lf 46731190509573) (lf 119856096297046) (lf 7453376415266868084784) (lf 46731190509573)) (node (lf 12148170915) (lf 9150620974244193681436) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 954868679890862144) (lf 123709085573321) (lf 123709085573321)) (node (lf 140204243140798) (lf 828743704692031500) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 9150620983040286703660) (lf 140200686117039) (lf 140200686117039)) (node (lf 51683154083914) (lf 9150611991234194735176) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 837755301926486044) (lf 909809595080851478) (lf 1105927)) (node (lf 10847144912192639614982) (lf 125358553464916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 8855473082258443518004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909249589412) (lf 1144039658134208598) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 125353654517814) (lf 7010555471708161441828) (lf 1695879)) (node (lf 4228259887) (lf 918820090991263772) (lf 4228259887) (lf 4228259887)) (node (lf 43985633050636) (lf 1144037459110920246) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129386946608) (lf 7453151213295266594824) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1237015) (lf 1026943869671735392) (lf 936859785516154954) (lf 1237015)) (node (lf 101167217918100) (lf 837764092583657516) (lf 101167217918100) (lf 101167217918100)) (node (lf 8855446076609906966672) (lf 8486484164185122619456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 7084387492795500675124) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843357) (lf 1117004865827684428) (lf 1843357) (lf 1843357)) (node (lf 3195211) (lf 6272613642368306118676) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490069641) (lf 1116978478823964700) (lf 828753601236353050) (lf 13490069641)) (node (lf 828759099600830600) (lf 126458467762266) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 1008911876090232886) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 9371972930014716657754) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731940489) (lf 1144016568389681163) (lf 999900283486847014) (lf 9731940489)) (node (lf 62126769446957) (lf 9371810766343270563868) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 8486367067296275890234) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 7010528434717234380808) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590957989897410068490) (lf 1144040758518464614) (lf 7453376426261984362564) (lf 85232590957989897410068490)) (node (lf 136352328261812) (lf 8633941012189639344172) (lf 136352328261812) (lf 136352328261812)) (node (lf 981901281160872082) (lf 9150639008433912496192) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162391) (lf 7010501415318493364236) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454609) (lf 16107044918) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8633977045384704884788) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 9372062994310682837068) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309929) (lf 7010555462912068419604) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 999900282278887444) (lf 548869)) (node (lf 1008911880453079184) (lf 116560715481146) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 8043699249423435006004) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 1053958868151484500) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 352267) (lf 94567328563244) (lf 7010528444612839030810) (lf 352267)) (node (lf 101166882259080) (lf 126458870415456) (lf 101166882259080) (lf 101166882259080)) (node (lf 4899528713) (lf 1144019866924613686) (lf 4899528713) (lf 4899528713)) (node (lf 62129454227529) (lf 9371999951612480929882) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 7453376409769309945894) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 9150503880653881835548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966989007) (lf 900822185827434554) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 792708308187611144) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 1144046255204073483) (lf 909835983359918150) (lf 120407194820755)) (node (lf 34088820293658) (lf 8265042159511796252716) (lf 34088820293658) (lf 34088820293658)) (node (lf 5704818709) (lf 918844280918343752) (lf 5704818709) (lf 5704818709)) (node (lf 3162395) (lf 7305658327697637818380) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 14228217940) (lf 828747003898052630) (lf 1204363)) (node (lf 29140078338083) (lf 126456722931776) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115943860034904068) (lf 981883680853770292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 8634103163766457532500) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 864790088797028363) (lf 7453367395972985421850) (lf 112711552835717)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362699792580) (lf 1008922871206674486) (lf 114362699792580) (lf 114362699792580)) (node (lf 129207784521898) (lf 9372063005305799114848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 116557561380948) (lf 7453367404769078444074) (lf 10403111059)) (node (lf 16174817457) (lf 8412724189696705167388) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 9372062984415078187066) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122552) (lf 7674755336560062316552) (lf 16712122552) (lf 16712122552))) (node (node (lf 17594132365324) (lf 128653330300956) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823350956087) (lf 1144008871808516140) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120967255) (lf 1117002666804428872) (lf 8120967255) (lf 8120967255)) (node (lf 3260711) (lf 7231979437793722482700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 16107266160) (lf 7305766419586253045782) (lf 4630814725)) (node (lf 15369412773) (lf 116561923440716) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 8486511179185817124916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 1144034160575987798) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 105557411676171) (lf 7453367399271520305184) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 7527082315773431414812) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456714) (lf 1026940568519524406) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17114652847) (lf 7305541231908302716936) (lf 17114652847) (lf 17114652847))) (node (node (lf 99516339626131) (lf 131948912230411) (lf 909823888732012592) (lf 99516339626131)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 8634031095177303195712) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287689390) (lf 9372062976718496792620) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 14698569931) (lf 9372062992111659581512) (lf 14698569931) (lf 14698569931)) (node (lf 3309887) (lf 7305586274501646270484) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 954848892238331932) (lf 6272613645666841002010) (lf 1122439)) (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 9372062981116543303732) (lf 113812943986883) (lf 113812943986883)) (node (lf 531481387455791142) (lf 1144042956669141078) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1187857) (lf 139646432886795) (lf 7305793448880598712356) (lf 1187857)) (node (lf 11879702695) (lf 1026906483658768412) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 1053968763756265526) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 5903651732698609958920) (lf 974899) (lf 974899))) (node (node (lf 86871553228934) (lf 1117015860944044039) (lf 7305793463174249873470) (lf 86871553228934)) (node (lf 30239992635415) (lf 1008900880973873196) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 8412724209487914467392) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 7010456379322219577356) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 12482723894) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 864790090273521716) (lf 106115624272032) (lf 106115624272032)) (node (lf 1826911) (lf 8634085144969901506636) (lf 1826911) (lf 1826911)) (node (lf 3293521) (lf 6272631656766815633428) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 7453367392674450538516) (lf 286739)) (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8633995059783214399540) (lf 1613893) (lf 1613893)) (node (lf 1144036915530023070) (lf 8265123246295321624660) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1400971) (lf 954857688331354156) (lf 8191147086930162090010) (lf 1400971)) (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 1035937872303685686) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 8486529217773582450784) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14027202705) (lf 1080969471201902603) (lf 8191264187117543702566) (lf 14027202705)) (node (lf 106114751783085) (lf 8486457122796149047324) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695947) (lf 1026922976333447226) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 7305766411889671651336) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 999910174930747466) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 954857684774584364) (lf 105015911276699) (lf 105015911276699)) (node (lf 14295802005) (lf 8633995070778330677320) (lf 14295802005) (lf 14295802005)) (node (lf 3293467) (lf 7010528436916257636364) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 14630871130) (lf 7453223278585886048278) (lf 1597587)) (node (lf 10773132750418740527108) (lf 139650862661696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 1053941275965440052) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 8634112170965712289876) (lf 6913024067) (lf 6913024067))) (node (node (lf 7527046286980976582794) (lf 981883684142137396) (lf 909811794104107034) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 6641602571436743295004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362699776136) (lf 1080980466318344246) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175161519) (lf 9372063007504822370404) (lf 16175161519) (lf 16175161519))) (node (node (lf 14161240211) (lf 1008922871206674443) (lf 909820590197129258) (lf 14161240211)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 7822338327135587500096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523792478) (lf 5534689831825006821388) (lf 8523792478) (lf 8523792478))) (node (node (lf 10537361557) (lf 98967589650476) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120868937) (lf 9371927884122838220872) (lf 8120868937) (lf 8120868937)) (node (lf 3195179) (lf 7305793435686459179020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 7305793441184017317910) (lf 13221568645)) (node (lf 125905692565637) (lf 126457528238156) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 9371954894725486215220) (lf 47834058006599) (lf 47834058006599)) (node (lf 57181383442500) (lf 1080987063388209238) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433745) (lf 116557561364534) (lf 7674755349754201849888) (lf 1433745)) (node (lf 792728653582860428) (lf 8486313007608072929308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 1117012562409111606) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262452601006) (lf 5534689829625983565832) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 117110136283269) (lf 1026940571136852058) (lf 999903583229689918) (lf 117110136283269)) (node (lf 29140413874196) (lf 7822230229749414133804) (lf 29140413874196) (lf 29140413874196)) (node (lf 132506252353737) (lf 1008911876090413120) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 5903633720499123699724) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 109963242962996) (lf 6375858207) (lf 6375858207)) (node (lf 1144019321196232862) (lf 98961818304564) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 999919527894007962) (lf 8634031101774372962380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227973) (lf 6125012668180596998164) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 981870490002604060) (lf 7453205266386399789082) (lf 1122313)) (node (lf 12416589991) (lf 15435874390) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 1008908577555300406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 8486511200076538052698) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 7674755351953225105444) (lf 5435957261)) (node (lf 12819226795) (lf 1144000075715231772) (lf 12819226795) (lf 12819226795)) (node (lf 14027432077) (lf 1144042956669141046) (lf 14027432077) (lf 14027432077)) (node (lf 64877763379250) (lf 6493974564656153624584) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 32437673631771) (lf 1144037459983581280) (lf 8191246185913173721150) (lf 32437673631771)) (node (lf 531458844581576742) (lf 1144008871808253996) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107586627) (lf 9371954901322555981888) (lf 6107586627) (lf 6107586627)) (node (lf 3260687) (lf 693631315408535564) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 14227767350) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 8486367063997741006900) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001999) (lf 8486529206778466173004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162463) (lf 828753600833699860) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1106053) (lf 12483387450) (lf 8191246162823429537812) (lf 1106053)) (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 8043735278220454035508) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 9371927890719907987540) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 936849887898239002) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 136354743648356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7047094345) (lf 981896874993221686) (lf 7047094345) (lf 7047094345)) (node (lf 1925227) (lf 9371972933313251541088) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 1117002668079775816) (lf 7453277332776530870314) (lf 1812111379)) (node (lf 132504104607919) (lf 1026906483659030556) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 8486511182484352008250) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7305793433487435923464) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 8486457131592242069548) (lf 104466155454618) (lf 104466155454618)) (node (lf 7986733143) (lf 8412670170690432434248) (lf 7986733143) (lf 7986733143)) (node (lf 3244321) (lf 7010555458514021908492) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 15301927012) (lf 6494019608349008805910) (lf 872488965)) (node (lf 12148056227) (lf 119860189937736) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 8265123228703135580212) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 9371999948313946046548) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 1026919680415924276) (lf 7453277327278972731424) (lf 385041)) (node (lf 26941055131685) (lf 8264916049926136627228) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829040083011) (lf 123151745466422) (lf 58829040083011) (lf 58829040083011)) (node (lf 17114734799) (lf 9372063010803357253738) (lf 17114734799) (lf 17114734799))) (node (node (lf 46731190509587) (lf 1080980468130512980) (lf 7453340386469849055280) (lf 46731190509587)) (node (lf 3557187603) (lf 9371972895929856196636) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 8633995066380284166208) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783967) (lf 6124985642184786214924) (lf 17114783967) (lf 17114783967))) (node (node (lf 10537312397) (lf 112161729380396) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405487) (lf 8634103141776224976940) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909905947) (lf 9150593976835685220424) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 7674755338759085572108) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 891795196571336726) (lf 11074183301)) (node (lf 56628540203047) (lf 14227783764) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 9150611980239078457396) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909316706469) (lf 1053967664244621398) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 123151745204235) (lf 999887085186564128) (lf 1695883)) (node (lf 1433647) (lf 9371756723147742019612) (lf 1433647) (lf 1433647)) (node (lf 43985633099844) (lf 1053965465221333046) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129454063665) (lf 828743704423596040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087049461892) (lf 1117012563415990362) (lf 909835988728627270) (lf 954862087049461892)) (node (lf 99517816152213) (lf 8486313016404165951532) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 1144019866924793920) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227913) (lf 7305586270103599759372) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (node (lf 4362584096) (lf 1035926877187260468) (lf 4362584096) (lf 4362584096)) (node (lf 1794205) (lf 1035940071327055948) (lf 1794205) (lf 1794205)) (node (lf 3260743) (lf 7010456383720266088468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989884648439812) (lf 1035913685531148316) (lf 7305649328194964455450) (lf 1188989884648439812)) (node (lf 11879620745) (lf 17046683734) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 954868679756480566) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 8486529214475047567450) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 7453250308979743342630) (lf 3288604689)) (node (lf 1564847) (lf 9371783744745506291740) (lf 1564847) (lf 1564847)) (node (lf 5436465227) (lf 864793388808405050) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7010510420318724866056) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1144039659006836836) (lf 909831585313407038) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 8265006130714777223212) (lf 136902151184565) (lf 136902151184565)) (node (lf 14295916691) (lf 9371972915721065496640) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 7453205258689818394636) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 15301640246) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570650179) (lf 8043681235024925491252) (lf 5570650179) (lf 5570650179)) (node (lf 105785658228184424664121374) (lf 9371981929517390020684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178857) (lf 7010528441314304147476) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 13691314252) (lf 909808495569223700) (lf 1597573)) (node (lf 12013887651) (lf 12885606464) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8634031088580233429044) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 8855446078252865290324) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017453136398098442) (lf 1144008871808172043) (lf 7453340374375221149722) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 1117004865827602486) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830449360938) (lf 9150639026026098540640) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10134659219) (lf 1053954472319729740) (lf 101166479114282) (lf 10134659219)) (node (lf 106114751766673) (lf 1144000075715493916) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 8855473085556978401338) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147497) (lf 7453376393276635529224) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1008900880974135340) (lf 1564735) (lf 1564735)) (node (lf 6510272597) (lf 1008916274136924232) (lf 6510272597) (lf 6510272597)) (node (lf 3309861) (lf 882806691430170636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 7453277321781414592534) (lf 1409392645)) (node (lf 12148121765) (lf 128656283091016) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1008926169741606998) (lf 15504007363) (lf 15504007363))) (node (node (lf 385031) (lf 1080962875944468532) (lf 101165808025632) (lf 385031)) (node (lf 26391299309604) (lf 9371720694350722990108) (lf 26391299309604) (lf 26391299309604)) (node (lf 129206375243971) (lf 131948912230454) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772475567) (lf 5903588682303826657288) (lf 15772475567) (lf 15772475567))) (node (node (lf 46732801187861) (lf 123154362794070) (lf 8191246178216592326704) (lf 46732801187861)) (node (lf 12148170899) (lf 9371981903129110954012) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 8043735284817523802176) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 9371981911925203976236) (lf 140200686117023) (lf 140200686117023)) (node (lf 51683154083866) (lf 9371981927318366765128) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162431) (lf 5903633724897170210836) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 8191291199919214952470) (lf 73735)) (node (lf 10847144912193109417990) (lf 126458065109076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 9371981916323250487348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 1053968763756265558) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433759) (lf 126453166161974) (lf 7453277329477995986980) (lf 1433759)) (node (lf 3154468903) (lf 954848888547098652) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 1035953265466703926) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 8191020976244990836744) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256632915856606773254) (lf 1053965467167572064) (lf 999910180299456586) (lf 10256632915856606773254)) (node (lf 99517749035156) (lf 864785690750533676) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906933904) (lf 8634058116775067467840) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178765) (lf 6125012663782550487052) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 7822257255745224917044) (lf 106115691389089) (lf 106115691389089)) (node (lf 1745101) (lf 1144026463994560588) (lf 1745101) (lf 1745101)) (node (lf 3342667) (lf 7010483405318030360596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 1144000076588236828) (lf 7010510430214329516058) (lf 900799099506311300)) (node (lf 101166882275492) (lf 131956025983066) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416071) (lf 1026926274868150326) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 8855473103149164445786) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 1144016569262653498) (lf 101166210678822) (lf 10805715085)) (node (lf 62126769446929) (lf 9150485866255372320796) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 8855301948771138011194) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 1080992562758418538) (lf 7674737355146901635140) (lf 102815008792731)) (node (lf 1531963) (lf 8855301941074556616748) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 9371999937318829768768) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 7231862344203410636812) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 16643981366) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 9150485879449511854132) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 981901273039814740) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342697) (lf 7453277320681902964756) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p35068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf4076921ca65b018c12d532b81f613ec063532984f20b323b7c76f018d4b3e03192cea493018c1b49248a64f043c992c50501c94c8e0878af18a0e039256ccad9074e2bc2990c20d04b14c7e18a80e48ef720043bd531d86d2487a98dc08724f94c663e88752a62f48d43e95315832e07fa989c2b506014ace95981f2a62300140385249a492031a987c2df243d4c36087930c8fbb201c3ee530d811e0b9407244c78122131a985c05f018e1da4402875300ea0014910432386460392984c3e303fd492e063924b02c1132e04884caa603071c0429300a60f184429953058a0e183a981c36924554c0608d836924f94bfe14d800f02ed4bf638986eea5db4bb426552fb806e027297cd2810f614bde07984fd0e914bce27b805f07ea4bca97ac05f25e7120c22f52f181e614043328748a5df1f8429752ed804a03923b9c773018d4bae0638769100a1d4c03a52e98c2e17da973c05f02c14b6e06680d325b54b961d081eca5c7185c8db47498912017c3a452e1856e0c0296fc36b06ca1bba5b8c769018d2d7e5b88b81075e2d7a910d22104b54b5e02f92d6a5bb4a043dd52db89da02aa236c3fb08d94b6602f8078a5af00ec03852d581e20b6c91552d387a60c22968c6170a6548ae02f92550fe61ea412c800f000a48aa92ac05f0eb61e0c92a5249a492097a3e2c8010f894b3e08d81c5010e0e041b4817725764b36926878aa467005406392330e854b2e3f987b4a5930bac36947c7838e02143e352c790061f3a962c11f25211f6e3e487da8f8f0ec40bb87c725871fcc3c752c18ed6031a8dbc0c70a6646dc3b452bf885a08f2941d28303d94af602f80e9013201cc9408762a577046c0af429387020a4a95cc56b0bd216fa95bc08705254ad606385eb03e14ace9268796a56320043d952af81324ab63da87f30ecd4aae0458101059649ca954d24d0f614a9e3b880c6a54b0ccc1a651e38f5a478c18052a3842249be937921ea5431c2c94fc5f10e654a7633d8720a537490c1f5529986720ebc1c3524381fe490a94bc333070d4a5628480e4a52703f43a75217819a034c90b529180d2077c0b2528f87be04140ff528d86660d2a945c295018e48cc3d75289900a1eb2943c3d106114a1640187a4a5071e5c940c8030ead49de0319276a4ff18440f8527d80c2031c9258162a4f703841e752798f5e494418251db8096476a93bc03900e11d864038760a437486c18241758ed21eb40638175053549d6081927380a602a2938c08700c60844930926f852a49b63d1926b900e1eba924d2490f49491603192608e9f022c02480a88e831e843d487410e9e1d4c3ec9244a4d31db40634749818e1da43b687410e921d4c3ea9245a48a01d2933c8030fa949963d09260a4c71ea43f987d8a4c3084412d525f83be4976034816aa4b706c40ff525987ea1674232525781ca009c0b3525580e2000c0af525381320c043b09251900e1ee2927c0910a060392923d247018d4936401877ea4971dfc924c8030ed9491e3b791d902bd1ef63a787bca48b001c22f5243811606c490b5241900a1df23a2c0610e8948fe030803b01e248f60389219818e48643a9523b90021e328f2d1e50601489e91387a0a47307140af5237900a1e8291ac8070f111f4640287d0a467201c3b5523183da031c90c8792832302340c847458236031c3b4876b0eda1d043a287490f261e243bf81ef02f217a40b0522f823e0592916c78110021e9a915c15f00e248a63be9227900a1d4a3bbc8070eed474e04891d2a44b1d3c3d452238c561a62910c7a9018e1d3c3b8521f8422096290ec3012437031c3db9219900a1da290bc0510151485606783cea4271c243985211848e47a20cac08d03290f263808720878f0f2406f83c6a41f1c54906c37b0e49482e0b881a0a4131c04399520785f20f52902c70d0e65480e0f583d6a40304bc09686fca3ff04341f551fd872e0e641a082ac862f0cac18b80e4a3f700b40178646a3f3088417882aca3ef0bbc15551f585da0ab22b0c6f10e45155e2ab80d10ac147ce00d802f0889086610c8217073547c61cb839b011e085c17782aca3df0eec1cb51ed86ae048c0a851b5880646d28f5c0910a16100c26551e986ea0d6a8f3d1df1e56121479051e58f42478e40287b68f7f20143df51e181a2038410051df892e11fc79251dd80da11b28edc067020a01fa8ecc8010f01475e19d835a8437086410d86fca3ab01b4285846ca3a7143426551d18e2a18128e7c35902a1473603687230e2e11d28e5c1052393074c0ff51c78dc20bac8e2c51501c9470e092857ca383141c8dfc1d70c0d1ca638b8728a37b04140e982008fdf0d640ad4209900a1fba101c209019a080a8ddc7150e4d46e631085070abd46de40287e0a36b024428584c2a367091c33051ab81220ff48d546098a0a01b424f83fb08dd181630480e10c09469e28291a6a363075c31085070c1546be0338505094611ba8d6c0670212129403f51ab89be140c26151a98a0a128c23651a78946157a11ec251047a00ca8d2c4b90b790abe17882aea34712e42e151a18ce64662727c53d0aa2039270fc12f031d38267048e1f0b46393a704c5a70b5a38228cfc5750aee00ca8cec2fd0db9466e19c83a10709466610e82ed04cd465e2f491958ad616f28c9c2fd057d4646292852b1bd5) (ReplayFast.packedGroup 6 0xc1e9a980fd26521d3a17dc1c700c60da495d4159809203f403390f7210240cc0308159017203ec88682fb0f62200c3ea807f235a11dc2519105220e166c1f7845c85f740cc08d8381010e03f416e829b052e49cc10782fb032e43643e38279268d084e31091c082b340cc08d81c721ee0e0404382dd02b2065c0bb878d10021ecc14d820f02eb436413c90fa82b3012403380fd00fe022c16e874f015649cc15a87af100e1ee4180830507a20f4c85982032222150c36b910c80f30c1c1099101226e427c8918f112092452c1b281c501e6084404282db00c605d4805815902ea402c02881c501e6084404282db00c6065c0d890c1089e01e41b5810322e6126c8bb444f8236071407987530eae2014401877d0f2e4b9c8cb81ee86d703cc03c847706d60a543d788070ed61e543dc80c703de0c1427a86110a3a1b542af917286d703cc038803d22d201e404582b5015a133427691730896120c8ba916d00da14442364175823603cc108808505b6018c01c92770ea6201439f87a102ea005412d84f507da115c8b6806d08e90d960e280f30422021416d806306ca43041b581970332402c0acc15924e20a5433187b10f5e200c40387570ed61ee40388079018e0c1401e845126950566079821105b6018c04582b5056e439402980a90162032c068810306b245cc22788030eda031c27c916d02b211d6031846d08ea1d4c331880524c9056601785df02b111b60388079007a11dc2369168889f018c3ab87a500f2096c23b84830cc611cc8b6444ba65613ec30b8769100a1e4c3f081f305fa14c21b5c11b038a021403181790f161e2440188070eae1dfc3d2876b0f2a01c403c92e704b6031c0f7803d089e198c28e934886cb046c0e280f30422021416d806306ca49c414a86630f621ebc3da8803100e1fcc3ab877f0ed61e3c93b92d700e201e40b080c702f2402c872803508ee113c27a8197239e45b4010802f08dd0d9607f80f3010a022c15a82b724864394805805324ee02a43a98197100a1e1c0bc4213860e112c87c90f71df2420481982dd010e0e0402f80f3038e046c93f836b06ca1f0c0be81770b6a065c8ca90b307a6084c88785b70f5e201c3ca87c103e60ecc308872d0c0916de079805f010e0b7414d9273000a040c886807122221d5c36b88030f764b4a109c11b010e16dc961829b04261bba8cac19700be021c16e80ff24e61ec4401877f262246540b053118f5e201c3b587b110061dfc9ad5273810e022c14d8297041e0ad493990d8a5871ec43d78803100e1dfc3b5934e8f8703cc02f8381010e0b743c5878d100620043ab87b30f854a8e02f8070a4ff071c079805f07020b7495d877d100a1d4c02f808724aa1fcc3da87c3a6220a6a225c3070116018c171844b268e0da4814903f1dc240ec04281c701e60e04108829b0f621ebc3da8803100e1fcc3ab879d0f4a1dac3ca87b90f821e3c12d80c70cc613d43e185b52546416c961902b07a64b4c1d983010daa1cb415a82b7205e1b4402980cf01be02a4305819724fd4b0e0e380ff03ae4b0c1e881ff26a702140cb81b102ee045c7e452c381e60b8c18082b5248649dc7e452a381e6031c995850120b2414c3049051007a01d424a905c8f8702140be817b0226000c08b81971f9201440a8834706b240bc15b822e88970b8c2258ee9211a40a407981cb2455112e1718063010a4d4c0e382e30896445a208c6f10d4d0c1e20887c30b6a4a8c96190f921ee3be484090331f120b74043838100be03cc0e3811b006e0ae414b87b10f5e1ed440188070fe61d5c3bf876b0f721f043b380c725f602640cb819b21664d6c887830707a2080c310910d093201ca183c2dd07660c1c396851b236244329adc0f300be0b749a7c0c70be60582961c369258640a2951c4112546104404281c7269e43e487b8ef920663e2416e838100be0ae414b87b110061dfc95d534f838e021403182e3269e3c1488b903f1f320e04108811b01d200dc14d87b10f5e200c40387470f4a1dac00a8261018e4d661f684570cc613d49abd13d26ab01b423a534f85c6018c042934f26a70e04108935185361ec440187a5243d4d3e17181c708974d3c81d4411a20244dc84f91231e2241247d5806305b6021410880f3038a046c01b82b9052a49c43d887af0f6a198c40188070fe61d1c3ab876b0f721d9c00a8075018e0c1404e841108964d2e28f9349a2d245b430491728f874d2c3e192a3a10242347b6908900c60b8c04182b925451f0e9a58085038e4d240e3808505c61f0c88b903f0702084408d817d24db4ac414d47c385c6071c936811b0f864d3e77f80f324551f0e1718063038e02141c087c2a4db0b8c031808520763d641c0921f057249b414b534d8d4e1bc439e534ba69642041b49028a69702140e392c3269343e487b90331f120b741c0811b057205f414b92b1a5621e32961c08500c60b8c1b4903f1dc240ec7ac80f30702084401b829b0f62200c3ab80708f87487c0be92c30f510ed617181c70702487c1da87a510061f0a9a3d0fb268b0da482147df8f921f7a9a1c8050f0d479690f828f23c94d0640188070f3a1e943dc823104b64cfe33c8304a67b04540af533b805e111a99cc08d03ba4c8a99bc1d302c94cd60e980e4855f023c15751ad809e46b2999c70d0ddd4cc617886d2a65f)) (q (ReplayFast.packedGroup 6 0x49d4855407580d201d48ed816a80eb0b74043821107020a6c3d788070ed61ec440187a50eae1d1c0e38063022e1dc40cc8ef101e600e40639261002a01d427a866307da113423b846f219105ae16e808704220e0414d87af100e1f043dc876b0f62200c3d281c700c601a476e8fe301e60f4c063926125a60ecc27a86630daa1cb436880cf01be05ac0b251cf85ba01a477c9081216603cc0e3838107a6473c7f891db823e05a28e7c1990b6e07b28e0c0f324ed1e2607f808b0ee2065c3c451bd8efa01e23e1c0ff01161e2605585db040105ae089801b0702021c16e808b05361dc43d78197100e02a43dc9312813b01e404e908d21f2445c04281c707020b8c108829b0f6a1fcc3c7816b1f32096c29890b701d6066c3e182bb21be09e4898453180d24cda12dc0850226047c0bb819d1ffd05ae88b82e3010a08441c0829b0f5e201c3b587b110061e940e3825b216e012407e806300d201fc93091470cca44f4251914301f2031c27d914503c205aa12dc06903a614c40b2819702261dc204ec07905ba02743c49089010a071c3be90b501ee0f4c12d8f93033647048de911aa38300d402690db057a494a8decf93211202140318069237a047c0b280cd03c201fc13c912d21b646a499751bd9f263fe401f90b52112066c07b808524a60af413c90da84b742d41e99089038e0b7488d804901fa42d407b9089010a018c034807f04f2096c08f816503c244b43a781972352031c3b488050f2618540f851a989f6140489584a322511d3e07e82cd0e9d096e024806904f2436c106912f01fa01fc04590b501ee42240428ff9022e011412d82b50e9e178c056425b80c60c0490e87bb10061d1c3ce87a5002a08c412d84570c9a44a425091268f2b018c3d893410f5d1e2616e808704221df43c487951eda41bc15c9195852a1ebc40387b90f511e5610882dd0f2a3e8485d80ed0572066c3e147d58226047c3b887cf8f9e066c0cc8f448f9f3ddc0ce8fe28f2b08443ca82b9056e1f1e13c8f808f2b0b74043838105361ebc40387b90f62200c3ce87a91eee03b43e1819d0f2a012c7f147c3810e0e0414d87b50fe61d9c3b8800301311ea616e87a88f2b065c7bb819d1fc6047c0a8834706b242c4020822e8f131e5484a8211010e0b7413c9079056e1e2414a47958422021c03182dd038e0e0414d87af0f6a201c3f9876b0f2a1e3c3e1877102f6044c3e382dd00d242ec07b83d303e2059406381e10bd6457a3e3c7af100e1e543b58211010e018c16e80690f12059415b827903c242c487880f707a64ad23e1c0fd0422065c3a782b50f111ede85d819920091ea607b83d306011e263d788070f721ec440187a5009203f403182dd00d201fc12d878901f603dc867878da1a6128c33290c88f130b74180830507a6434c33286d72192128c8674781852a1ebc3da88070fe61ee43b3830101320f4498a477f85720adc7c0477d80d2074c0b54771810e071c1c0926d02ed14c608291cb0e9e4ca41f2409d85ba43dc84081c70702027485983d301ee0e0416e853121f51db630b910e8b6f021c3cc87951002201c3d9878925fd14c6043827921b2083c15b91e3053511b692887ae813b021c03481d302ca00b4013801b022604a408f8ff1013a3e2407682b9007e06741b5d2af052d0276034810500fe02748de85db0155027623b8105010e065c0bb878b0f1a200c40087cf0f660a6c14b8013000a083c15a90d9015a09e4266835d04a6192421a8423220901e603c809d220244dc89190492296427c1b590c102360714042851d01ee11b228ec2b704f24392236c21105b6018c033829524e21ec43d786631006201c3bf876b0f720584063830508b613d48b68473094645dc36b917286d702141b58fab08da11d68728279229511b616d808504220ae414a87af100e1ee43d888030f3a03b40209271060a08c433c917686d7041416d80670092452c13c836b21ca01fc8bb80fb056e45cc93884a30cca45b21b5c049020a084416d806704f2439403f9177056e49c4332829522da1ebc251880722e61ee436b8304813b027484690f9222e40fc183c08507020b8c108829b0f620566401877f05f5027616e8159060e0dac844903b1f2602140e3811b06d2027486d827922350276076806300ce083415e804104b21ea43d087f3100a1dc43a687670f061edc0638015013a058c18283ed08aa146c89491a922550dae16e808704220dac8148f5907020a6c3d887af1006201c3ce87a50f72410c15c80ed0422018c13c902f0082498418282310cf241721b5c3690422021c03182dd06d63db415c926e86d70da4108808700c60b741c09350860f0b7487b908120663e2404381c70702018408d80ed05720a5c3d787b5100e1fcc3b587b90f1e031c0bb8197033606748598ff1020a476c18083d103fe075c887932b0a024434251910682b30564183908920760da417d878110021e9c16e911b00c609e499090da860f0b74183902906d208440438063243e1e9440187b1052a0adc83c827921290d9604380fd0f2e1ec40f68295032e0ad43a743078422021c03182dd07020a6c3d887af0f6a200c40387f30f4a1ee43c7830701f64c741088063009203f416e806720b201fc82e84a304b6199482943078702071c03182dd243e4d1c1b4830704f240ac81783d325c1) (q (ReplayFast.packedGroup 6 0x495415a82b721b20d649708197089e4a8c96c803d220a4b9c88692f1820613b405652e789364442227c11b037a1d4c9a1844f02f14b86028815b0bbe02c292ac0f724aa4b6424e9110a4ab0b640de80f724aa046c3a992412512201c14b871307060dba96dc20f00764b5614a92f925454b4e02f80f7037a0b640438199022e00e495187530eaa1d649a187c90eee1e640bc814503de159c1b5c5eb0b7905d63b590b301ee0b6403a836b1f120ae40cd817525a30104107927181324ab414a436ba166012407e80f7037a01fc9388ff106d643ea961c087056e083c12d436b81fa022c16c808704f24b1486c911120660adc1078061052a49ac3dc92c1060a0dac36b81e3221a443c2518501220d49c607b927121f54a3e2f98160a4e30b6413c90d922220adc1078045052a1ec4935879d0f7208c4182864d24e11dae03a876b251d4af60a285a102c14a3e94790faa577043410052718dae49c2947c39f1f124a3c86c80ed0572075416c83df04f23be401b92bb019e04348869111078a0dfc24d829725f201ca95dc03701da0ae40ff8197256b02643b192afa5024a8a947c0ed0572079c043820f25070f5c12d527f8bb60812200c40107fe1bf292ad25523c64b2c8ec82950eb2001495147a1a54648a48f1476ba1f61dac77c80f300ea07543d0927f0f0e3fc293fc3df01fe07540ff819724fe4974819527f8072045c0e292a30ea61d54920877702be050c93bc33106951e8607982d900760adc10782950f6249ac940879d0f7201cc11883050d0e44423b5c07503aa1e847f8876b21f549d63ce87b08ed7019c07f808b03aa0b6413c90d922220adc10780450ed60a543d8926b0f3a1ee411883050c9a03ec938d105235a4432937c19d24c949b60868558a43348648e0478780a21e1a932c1170ee1498612f926308bd112e07d844aa4b3073496151e580c647923a2c1c90e89096e16c825aa443018c910525381124bda928c2db25e11d060328740a47f06fc91f477185c21dc21dac06307690a4e0438292a47313ec968522f85ba4b4a90fc2e32601487627f9258a3f3020c95e51df837e4cf25b8c06d264d201e0df92e6900b06fc96a480389f24bd2400c08325f51ffe16f92708ffb12648ef47ef80ae1fba03bc05f00ed01ce02f807282ef02140bb425980c6096214cc08705310a56043829482f302140bc417d810a05f2230c06508c1117e032845e8133020c04c44bb811212ea22ec06508b91196032846488c70194231417b810a05ea12ec06304b90986031826084bf018c12f416380c2058a0b0c06102c1057e030815e8137020c04d409f8106027a3fdc52709ad0a6e043829a897b022425e4297810e0a5a3a3c8030e8d1fd640187fa8f3b200c3ce477990061de23e4c80516e11cfe402873e8ae71f242b947f38f921ffa3f8c7c90fe91fb63e487ec8fd31f243f447eb8fe61ff23cfc7f30f3d1f3640087f08f3320043cc4743900e1d0a3cdc8070f991d46403879a8ae71fac2b940158ea200523a6c74d00291d2e3a580148e8f1d1c00a47438e86005239fc73f002901c6078805f00e10ec61c081c705c20ec28fbc05f037a03cc01c819900e147d617786ab07760aca8f6c063261d478e08d806124711e260de8788a3b7015496d51d583aa4a3a8dcc08f23f1469e04791f4a343023c8fb519980ae47b28cac109234d45d608691b88987024426140b1811602c2056c08b015944de03591a0898b024426244c981221322133c06b04cd0ace04782b28557023c15542ad811e0ab2158c08f056111be036846e80ff019c03f40ab811602aa054c08b015102be04580ae82cf01a40b34e1f811a387a0c7c08d031d0636046818c832702340c9447180da11c2239c06d08e51f0638b87228f6b100c8ea47af80d646623d0c0490f0f06c43e1476b8dae443428ec2f725290dae03380c789ea01e617b80e480eb01e403a9101226e427c89182db010a08443be90c101ee031c7d582b903360a543da87f30ece026401b804108ea3c42063d1370efa430484f9123018e3c440b487692015096e8f1829482d303dc0de8211010a0b6c0318117033200e493b8753100a1cfc3c387a1002a05a43c440c7809203f489b877d218203dc84f81bd2246084404282db00c601a403f925d03c245d4063876b100e1ebc14a851d2295031e063932b0a0245cc251916c82d715a4377416982f2498490f862f0ade0e0c04ec7110ddd01d603c809d00ea05a484690f9222e3e6404281c705c60e04108829b0f6a1fcc3c7825b0a621f020b4c2dd0efa05a48408f6d211241bc04182b9042246520b4c1c706d605a40b58efe80e34a0c038416985ba01a410887d502d10dae04282dd21ee3be48598f89070203cc0cd803705720daa8e7cedd033a3b228dec1d302cb01a4917407580f201d484690f9222e02140e3838105c6084414d87b50fe61e3c0b287c1a16e1e243b48ffe8f13021408b819902ed059603481d302ca006c089878880eb027403c8075211243dc77f81c70efa05ae85a83d302d61eb63b48ff88f4b190c0194769823e1d5e034816882d703cc0cc928324ed01d604e8079237a01a48e780751dd241bc0b591db1fb505ae1e981c101e60844031808705ba022c93b87530eae201440187690f5a1e5c3dd80c7052a07cc0f692d3056a0adc290819720f2) (ReplayFast.packedGroup 6 0x148607b82d9052a49e43d9879922ba07c629081ee82d7096c0ba807502d61d3c06780cd01fa040c79392c51dc2046c02880f7037a084403182d9010e4e0c95387c925961e4c14a829b056a0adc1bf931d1dea0f141ac83d125c2065c0f8861725054e0e9628ee1023606f410882d909f63ca49bfc73b263b0f3c1bf839b25620cec1a1819702a11d3e03a817504b605ac0db807502ea096c0b5874f263a0a02997c2b5036e02a278fc4f509f613e47948f1f03c601b403c474f84f206dc3a75329856e49e22f7c5ef0bd605849668178a5f706f43d9926b24761e64960817903de13d42da85eb0c223ca40f18606a03b13d480d84fb203a078c03c416b837a084416c816b01fa040c76e8f270332045c958837f019a033c07b81bd00c60b6404383c5079e0f440f687930f9213ec94152878f7a4a1c9be4417a4be3b820b5c21105b205ac14a82b7082d1dee3bd874a882f0ad420b8ef500a64b5699380a88f031a9c31b864504a5105e024932882d703dc0de806305b2021c3d9926b24761e64960841702d63b740cc81170f1207bc0bc81ed06fe17ac3c052838e763ca20b5c2d90f624a14922804900fe09e4251816b21e61994875416b85b21ec4942924501ee084415b927925f6066408b816a882f0b6403180f7010e06f493592c10f661e6491d84171dba3c9c0cc878909f607b41bf87819e520f443c0441784220b643d9923b01ee06f4031808700924cbc03f8279082e49e415a82b7015a3fac87784cd0f12112c1bf90f10f031cec1e3441785b21ec4942924500c603dc04381bd24d64b043d9879925f606640f78521082d0bfe1fd935484b705d4108808700ea0e7c12d80f305fe4a0c17f825b02ea01d43c080cf021a03cc10882d926fe4b529c0d2a3006e3e829bfc1d501e60b641ef937d0ea64a8c96c80371f6e126c7dc537d84224a249bdc29b26f30dfc1e252d59f420ae401b92d4a6d303cc10882d90ffe0a5493c87b10d024bda3e1c66326aa3eca3c0c1750422096c03a81d50ed60bfc9b48fa08ed703cc16c8087057200dc3c042ff85fe096c0ba80750f8642ec031876aa6ef43248ccc66326a91dae962902b023607149b590b106b203cc16c808726ea033c06680d10206433c3b5819723321d4c92093430f9205840bc85f30b6a434497ac73b0c1d466696c849b21a51dae07992e123320ad41cd876b25e94dd60db931ca56305dc958829aa6e70dfc0bb531d86b2014c05585df02b51f0e17f825b26d642c402980f302ea084403182d9010e01d47f18117238200e43a9875525121ddc14a829b056a4d841bf819702de02a43e480cf019a040c1e790cf09f61cec86842ff84b601d498e81d501e60e7c17f90e300a606d43e15371a50201ca9b7c51326db0fec237536b81e60b6415b92daa6d307541ef9367840e4d962ee81fea6bf084416c935f056e3fac08b91c100724d8e3a9875525121ddc14d9361a51a050a9afc0f304220b6496d82951fd61ec494091c0882f406c8778117082d4d7698087fea6a71cec1e5534b8dae458299ed2ff00fd4cde7db92d121dd4c068b0866522ad1e36308820685ff0f5c961425b80ea096c07682ff1eee3b240768fa101ce0f7c9a591d485ff096c07d80e702ea0bfc77890cf266e0adc3ff80490f1a01fa17fc07505fe03ec79380e726023c2a989c62304094c060ea83df25f3188c10343038a0a4d5217fd31300ea05d417f827904220b6414a926b0f72012403381d5011603ec073807f25f20c0c1e8820722ba0bdc72752f984f2019c0ea808b01ce4c0217fc04903aa039c03f827f07be4be410382ff059a02b44e285430dc14be61ef82cd1365096e0ba8211010e01d41cf92f904b64a0e7bb82b92505096e108806305b2021c12d8ec905721ffc14a86630f624b2c9268767267a46f477081c502360584953845b09ea3c7c9aa83ed07f61d340218f18a67b3b248e7933d1db94bfe108877f24f20b6414a87ff25fe4b447dc87950dae011c7db91ad1f61096e1cf825b04f24d4a9adc54f0dc14d4e7d082b90422021c941535185ee4d3e28980e4a69707549a0c5dd040d096e1cf821107ae021c961825b05723e0299ec03f01314be60ba807525f24d04778933d036e4a4a9a0c211010e075407f924303620ad412d83d103fd4be60ba92f926823bc29a4c5450dc149e616c927905294d067f18117267a4a4c0cb8417266f4cdc858533d859a4cde13c90ba882f084416c82b70ffe105c14a532f809203f404383d104b64cae15a9329a5264c9e2f180aca5f301d497c8f0b263b0f7c98e53218e760bdc1e6531d81fe07540da81fe882f084416c87b10f3a1de49658063010e01143ca8416a5f34be4989c2b5036a4a4a988d1ed245a478a987c2f707894be603a92f902e94c069809160882f01143a68231028a18bc20b864ea6031b5c28e915ca5ff43cc36b866521de128c875416b84220b643d8928504b21c443ce87792596018c04380450e9a08bc0a2862f069205aa97dd01f0dae199480d84a320294be6108808704b60e7c1eb52b5823606f43af876526861e640bb81ed24ab0dfc3b5c3d1078905d63b590b301ee01d40ba8ef924aa3e2415c819b006e4ad292ad25521f54bde94092d8a5eb0b64043830104b61eec00292aea5a706f40cc803900e149561cf92d31fe24b14819805101ee)))) (q (q (ReplayFast.packedGroup 6 0x3bfc0ea80ed05b61d3c92e903a8e9f00dc951875324820f7c0ea808500c6071408d81610f921d3c895810d040e18842cc912c8e9f13ec990912c82eb03b416d827923aa436c0cb820d057a010404c87630ece1e7494287bd04624cb41828679225d05ae840817521ed031e03a874f02d643e484691171e0a1e1c85b80c72276450a8a3c50523b944ee07881bd010a0b7c108839f22764a8c3a99237251247b4922829b06721c441b89145810a44f608d9144a277040c16f821100c600d401e913b09da02b415a82950ffe1ec4935866325024b0430492d908a244f28a2c2df0422018c9518753246e1f2439f93592489031e07881bd0116451481f81df258a3ffc01c80f1037a021416f92d325460f443a980c7019e4df28a2c11b010a451401e913b23521d4c96c849b228d46a616f8063246e1f2492284f509f2198c17f913ca28b0b7c108806325461d4c91b87c90e7e491427a84f907da46a23c3d1170f0e3ffc01c9144a61f47643a5514587be45148a351a98cc64d5a8a2c0ff03aa0b7c045849d00ee1d4c91b937d248a036c8d447938a0a1562063c0f505be018c951875326fa1f2406d80c682d71d3c03a816b21ee3bfc03182db01e645147fc879322564a0e02887808f274b1481d9089038a0144042808b25061e4c27d80cf019a44b439d83cf07360cec1a181b702a14a0e3e4875325b2126c897478783aa1e1a8a2d089073e045c01c9145216a06648e087530eaa4d0c3bb92198f12050c8fbc333070945168a2912b02064224079808505b6018c04581d507be407c81d81c523821d4c3e484f505ee03941e6806d0e7644a4280912ca28b03cc844808505b6018c0459145216a06f48fb91c107a21d4c9a187c90f121e4c27d837f019e03349a9912ca28b03cc844808505b6018c04580ff0f26407c81d81c52431407e0ea925c8f274a0c27c806d22511e0608181b709de02aa0b5c7930206451410882d90e9e01d41cf878101ee05ac774930f1fb601449629029100a06fc1b3917d056a02b427690a7007a4a8c3a99289070e0a6a0b5c79302061e048a2807502d64ca480f517d81ee040c108806305b2021c14a87ff24f21ec493586630daa4a0496092a325b213d401e847708a2156c276847322f94ca6962805102064cbc87752d5807a4a8a877c1bd01ee084403182d9010e0a549b487ff0f6249ac82e866325024934960811b100e4b6427a845b08ee11cc8c3501fa5aa014c081901f26d20ad427780ac8f271e4c8a2874f00ea43bc77490ab250e42ba877c79301fe4d2c8a2807521de05aa970d37d0ea546361fd91dca1df4ca4962936b0a3e43bc94392e1032e463482e535187f61112970c2b5258a01440de80cd019e084403182d9010e02c4266844b25c240bc878811b26fd4b861ac92e0a1df147c15a936b21de0d640db92e0a6534ca480f928781ce033406782d909361b5c96c8753250e1d6a9a5c25b20dd463607b918d0932113c96c518d81ee46342279185893a4b6228fc1bd01ee084403182d9010e0a543ff851f0f6249ac331928125824b6427a845108ee11cc8c2532982d2406a3c9d1450e9e01d41cf87931dd24c3c7ed936b26ea41e2987c21105b247043a992372512096414d92ef86720e1a3c9c781228a05ac3c9805100a64b5228fc2d9010e0a5493c87b124d64a04960851f25b14b569b5935f03323faa3c9d2d50f264dac9ba90f2a5ab1e4c80fc169203d1e4e3c993688f03451410882d90e9e01d412d8ee920de07541ef81ff0f0e065c7ed925d007240a408a936b26c647023a7c7810e9e43e488b82df009203f403f91ad04f211dc251913b228e437c89e864d008e19941f787ff248a0ad43d180ad0f361334211474f8f02012407e874f21ee0b6c03f91ad04f211dc2519127225e436c89480470c9a083433283ef265a1e8c3d5879b0fb61fcc21284610b461a423a7c781009203f48a2874f00fe09e425190af20f242a415b86650ffd45160ba90808f0301d43c090f92286022c03380fd018e4234042911705be0844031804900fe11dc8a392d5216e06f407c92ef056a02b426692210f9246a43f081e30a5a185c8a240c789f6031c0f19144a5df0b7c1088063052a1ffc93591a92582078c27d9144a5ab445c16f8211211a07541ef91d50362065c92e8fff207e045c0e292b106fe4c3a8d4c66526a244f23c0c0750f0243dc8d4912aa50713ec99451a981f6422404282db00c6012407e8067011601fc13c8477225e436c36b9283056a02a405684cd25aa42d40de92ef23524ca606381e322594bbe3e492eea5ab065c10686d701f6422416d81d507be081c921861124ba3fe429a903b022e1f943f187e7038a4a1491a87bd02ee09648cd8308a507083416d83050f761e74942932d0cca44a42509127008e193411847818e9e4204855821101f609e485790790dae4ca23a7c06f02d50d96024807f00ce022c07b821105b24a0c251827f26ba0ad405480ad0a8a0d943a787810d4e190c96a4365837a08441e88365250a4c04922531d85ee1b42941c049265e4a0a96ac147046e00ca941c0f724f24d2c8ae452182ea012403f852109461e4c9ae45218092096c07b81bd02ea084403182d9010e148495392cb0f260a52290c25b00ea022c033901d033201240ba8211037a14843c9c2b525a91d3e51482fd1545) (ReplayFast.packedGroup 6 0x3c2a02bc043210243dc02b8ef904123e2401b80e9052e0ba4400878d216606f481f8fff21b2043c88692e700e647e43a9875905164d0c3cc817702f607bc08e90b6a1b306f4074803725461d4c3aa875926861d843cc809903de0ad4145832d02ee05ec36f811d221a42de30b85bca11b133404d503f87ba43ea3c6c0432102015c77c82091f120a5c40082e901d200dc08583e103aa3ffc06292a30eaa1d743b087e901320ad419686d50dbe4434973878d0a653ffe02190f700ae08247c4829721023ffc77c50338c52194a7ffc80101d21dfc86c827521f520060cb819b2166042c400429780ae3be41048f8901d243dc8409101052e3eda7f8c0e30ab10a5e84090f700ae3be41048f8901d200dc021829725451db62da817c852f066c859810b033a3fc40cb9101038e0e0417080e900be02143a9875d25121efc3e487e9052e0ad404b82eb07620cb436a91110eda1b7c88647878c4208123b6c49b09f614d4887861103ae08121d8c3d107c60ec48de93468413010c080808b00ae3be484090f70f0e42cc07882091f6e4404174876d007600e486c8ff1036e4aaa3b6c0f1037a01c495183d10ea61d6492093430f3207bc3b690330236201c0bb81790bd20dfc88781e307891db603481df089605a43b6910c9fd7017c1b587c89f6f0a643a992a3000600143b8429987020b849a192891f6e003c14d420981e206f4080819703324aac7f890d900a2083c01d80a901564a8c15a875325b64a2410482d7018a0b8414c910106fe05c418c8feb03c6443c1e3872d0bee185c277910c9fd70f2c396873b09de443c974910c8f0f1e1c87d4f99836a4aaa3c3cf990116015c77c90f72102010c3c381b11fe2045c01c8feb0ea64a8c03b80f5221a3ffc3b8910105d207545b89107091244427ffc20f04ea43627f5d081022e0f8c87b93431f6e440417481d5203e40cc1e281c526e53ede1c081c702ed3e660cb87878086040484090f700ae1e1c880880187c21f0e0ea81fe8f0f3be495590d900760404170838124e61ec494092a300ee03d488690fb02020f8c8888495220a476c0ff405780ae43ea3b5c3b901c91d9e0f181688a4b083c14a927504611486024810704ee02ac2ef851f82a6056c091835a8a3b1b44367851b8c7a1a9a227c6ad01c9015e13d804380ae010c898444b83be01a428e425b85be1ffc92282b5244a02a43ad803500ed010e02b8043223507c601b819b00e105d628a817482d714449aa416985ee4712063c51108e5027e31b86a680eb498c231404380ae42540b5821105b601d415c829525961d9c076808700c6015c12d81bd03361494953876b013e010c7859153235a457428d927880eb015c84a80571f42096c0b5805700ea031c785816903e2112c081915d250e4582225c16900a206f407b844b22fa0ad405480ad032e13b422792d522a5112e0de80f7010e0b6c031915d0a3e0ad405480ad032e1334227844b25464b648af803d08ee120c8a9915707f60d9628891dc82d305a480241f1a58a410a0bac73b2639031e0ba805702d6031c12d417581fa015c29040c781fa0d9202bc075018e015c87c908d222e3e640428175216e06f407587871e0a00dc0f88fff258a44f481f479581d61d643cc83d503d91e1e7cc90f905be423485b819b01d61dfc13c90de8eff0aec9684175a22e42347cc81751e0a03a401b81f11ffe4b1481f81c522891de69408779249a4af4039476b806e03a493841f1833a045c01b80e904220b7c95187530eaa4a243bb829505360aec9b0417587be0754082934123a9015e063807502d60b6c0ba80f700ae42247b6821105720a543d8928103e23ba43a7c037254507c607b908904220b6c7b682b9052a09e483c80410f2a42ba02bc1f100ae3e4c01b819b037a03dc1cf807125461d4c3aa93430eee1d3c7fc92c52076046c402919b02ed1d3e08b921880af0b6c1088057006e149202bc1691e8a4b149b58f8106b20b6c07b8085037a3d6408d845b007a3ec40b48f4526d63e048778fb9056a015c0cb844f25b211dc24d84891f6e3ecc32bc5052319015e02b815102b600b41298657086e12743538a3e88b7084403192a30ea6490491b87c90e7e201c92284f507da116c3e141f181ee07c47c98eff033609e43a7804121b51d3e16d8279225e436c10682bd01321d8c3b3879d250a1ef4118933f265907c610880f703ce0b6c031877f0e9e00d43c381f102121dac9628f5900fe066c13c92fe8f0f3b24770803f258a3b720f8c0f703e24b147ac82b903364b4413c902e83e303dc0f381f08eff084407b82db00c61d3c01a88010f0e042413c807f0efe4cf425187ff03361f1e7d986651f711dae16d87cf0ed61f1c01f82791fd5200608d808501ee3b2415c819b25f60a523c3c21101ee0b6c13c877f24f21e1c0cd92d1266e1b5c87947879f6e3e0415b92790dae3ee20f8c7cf0ed607c401f87c683e3079c3e781bd010a03dc7a2901b05720a5493c87b324d61e640f892c08ed70adc96880451e891d3e10880f705b6149476487c704220b6c15b82950f2a3ee2292c0f703360ae4938417582d60b6c063807502ea42247b6906f04220ae407681d5052a1ec496592810ece1d3c774803700e6200493c85250ed60434855474f84f2475483c819725a105d60b580c700ea096c7c990b502ea)) (q (ReplayFast.packedGroup 6 0xe047d5803725461d4c3aa8759246e1f243b087770f32491427a8457201646f4860819b013607bc26686110a3245cc36f855c88af4d0c22b445185be021c03187b124d64a0494292c125464b6492284f5007a00dc23b84510cc63ec49b68fb28f8b010c02b811d08aa1f148a587c502ba15b416f821125ae0e0e3a99237251247b4922829b0e220e0c1b8480185be08440438063022e00e40cc92a30ea61d649a1873f0f3205e40f7856f1fd51f1616f8211010e018c1c08fb70536065c3d8926b25564a0494292c125ae4a8c96c924509ea00f423b84510cc643a49b690ea88af045c0ce873f02f2026c0a2862f08ae15bc20983f88e8b08447d091bd0a4349bc802445585be084422a904907023edc14d81970f624a0496b92a3205e00dc290445585be200491583692296046c22a856d84ea439222ac2df24560da4108808700c600ec96b8753248248dc3e4873f02c2491427a83ed08aa198c9aa916c8a434aac7ac4209856a0b2c96d90e4823b015c021811d041205ea14cc4fb0dbe42aa104c2df0422082406681070202042c7648ef1033606f414c8ee11e164b143d98edd06fe045c9584299837a0ba416f821102364ac41bf83c507ba3c2a104c209082e3c2c16f82991d920fcc778819b0efe09d477a43f387ba07541b6d31508e90a661ee811b038a0ba416f8211010e018c14c8ef106da4ac41bf92fb052a0ad419683c503c63ca43a284fb0dbe3c9a1b6c3dd05323bc4045811b038a0b7c108808700c6065c14b819925560ad476e8ef5052a01443d8926b0156493496091e302c23c7c1b683671e4e13b478c80470e8e15b41f986ee8533071417481d508ea065c2db81d501163c7c9898f268413082414c82df04f61f142904ee98c6e19623e2c19b21750a6616f83e104f60a648e581970a431dfc13b90e2853307541f082df262a1dfc23a87c484130a6410485208f67077c17483dd0789082614c90ef00ce077c0458209037a07240b490d08413019c0ef82e90116039427a804905be0844043806304124a9c9658295056a4c9a290d0ef04f6022c3ea806705d20b7c108808700c614843d9902b1dd2078c82d8fff254e1dbc9658799052a07b40f782b507a2185c19686df22b93ffe0f1905b01c2140427d8fff20a6457436f91950bb6156a3d9c27b01161f5403382e905be0844043806321763ba407081e322be1d143d984fb052a457415a86df065a0efc28e4fff8a0213ec82984a322b93ba616f808700c6039427a85b707a248c2290c27b0faa0ba416f821100c6065c14b8209056a078c14a87b1249a065c3ea8ee9205606642908fc89dd3046c0b0859922bd1ece3d9923b023649640bc47d5837a0714815429985320f84174875f83aa0f142988129073516de16f8211010e018c95392cb26f50a6614c81971ffe11d60ea83e105d20b7c10881c502360dae9bc92b08533075417491d520860b7c1088063038a3e84104c067010e022c94980e5056a13d4945411d80ae0b7c108808700c6010c08e81070202042c0878ee91e223bc4764830f1e4e0e040cd85b725620a6c14c81ef000649ac3af92c10a32026a08ec043023a05ee774827b2129047602b82df0422021c0318043041211d418785eb0faa3c4477883810ee216dc14d811d03de1ecc935923b25820dac0bd47d585be1dfc13b827b21c51f1613b902e8bd7024c16f8211032e066c3e78ef12182012c1c0829b0f6249343ce82fb20561f5413b815121620d1c02082bb045d11d610883b108ea3c4493792cf1dba46f4770447585be1dfc23a82df04220e043b8829b02261ec494285310bd50ec604982df0422065c0ce878d1e22473c1c0829b0f621ecc92687c505f60ec48e48ee08f1b437c16f821107020a6c3d887b3250a1f142f591cb07c60ec480245eb84f64d1c8f6420980ae0b7c108808700c6010c3c68209061e42dc7888ec91de20e04967808b0b6e0a6c77081ef0f6649ac034923b258205ec27a85eb1e52078417580e4a16f015c02190df04221dc496781130eae3ffe13d904284131e3402b82df0422010c1048f111d920e043b892cf0536045c77087b31dba074c3e281b1076207fa104c78d00ae08441048fab0ee24b3c08985311eb108263c68057008609ec10490b71ffd0826021827b0f1a015c10490b7836242068a582110ee2045c802478d8086015c16f8211010e018c0cb878d21020c3c85b8f111d923bc41c0808b03320a6c76e87b124d6014492692c101560bec27a8ee100d203940f08f2909f613bc79350b7a16e43be13d8fa0a16f0c3c0cb82df0422021c0319293056a0a5493592c1216e437e13d914aa16f019c04584f501ca084416f819725260ad414a87b1250a012405592ab216e13b486cc2df04f6438c8b091530c9a011c29250b7a16e078413d915f09f6457285bd1ed04f64d12859c319252542063c6819700ae0b7c108808700c63ffc7888ec90702071c045829b0f6249ac92692c105f613d4770903f80d24cd27ffc05705be084404380630086019c7ff8fab0702071c14d87b124d6493496082fb09ea3d640e980e50732205a7ffc2df04224a4c15a82950f62493418c91cb04f6452c17d90429003071c0e290488f1b0bac021430f838e06f48604297832e4a4c0548ef100a2066476e42098086082406f81fe84130c3c1f18fa12526) (q (ReplayFast.packedGroup 6 0x7541029341239508160ea83e101ce4c5423a9042836f039c1028edd045e06dc78580e7016e02d41178ef101f23c9c08b821125620dfc17483dd24be3b8414cc3c503c63ca414c924d0b32058214cc0b701ce1ec414a82b504bb1b7c196422f83aa0f8480f836d1dc10816073820504f6022c11790bb01f2112c8ae422f816602dc07390bb01f2457413b90e320860124108811b200a011411787b126560a52117c21100c64a143a3924507da198c8d79300840b05e40cb847507c20ba413d875f208505e60ea83e1009208140b4c5db015505660ac816900ae047405b8043045e1da40bc422f84f6452c10880b707021dc414d81130f624a148f68757268905660b4813300ae047405b80e7008608bc2f5815921de3b220acc04300ae047407380b702d204cc117825d1e1602dc0738133045e0a5c15a819700a202ac9558133045e17ac0cb8159023e054c86c843300fd0976028827b1de203e43c08f26845f065c3c6822f1e1505a602b8043023a039c05b81692102015c1088043023a039c05b816904f63c449328edc845f05cc13d817984223c44770838105f64aa414d416982f21edc0bc8f0b032e0ec40ac91cb21661d147d54159842205a47d09293056a0a543d8914b02b2410a0bcc17904f606de76e81991de105e60cb817304f605a67888ee102870da4988411d80ae010c08e8169036e446c1ee82e9073e422417c81431ff24b1481d81c5023605e47c9803725461d4c9a1822f02ee0dfc3ca83c503aa42d2117c3dd032e066c85a810b0f8505e67fc92c52076046c0e283dd05d2040413a805121b6083401d92d70f421d4c3aa875906ce49049a187510f3205840f8817702f20dfc1e281e303aa44b485a85e903dd07c60cb80a9056a0d341174143a11200e495187532686050c7c9819d053240ec3d0836704b9050e01c92a30eaa1ddc3a993432112045c13a90db03e2050c1a4825d20760a6680f87b3216a0dfc3c4425d80724a8c3a99343022e0e7c0e2838502ed07c608083dd032e06643e190b4836f047488d811d00ae05a40219089224606dc7c9803725461d543bb8761038e018c04282e30ea61f2491b9303207609d486d820d265a115c3d641b7a2464224080808b05c6071c981903b00d20214031827521b644bc106803b25ae1d4c3aa92370f921d4499684f50cc6199489482eb01ca074c0f090b5225a13ec89586df0c12449c3268231056a0cb41e8807125a6065c90b8ff880eb01d412e4169823a010c77f815d84f6446a08ec057008604740ae8169036e3db401b82df04224a8c3a99289084d06de0b4909502020ba416f83dd04ea41e496b81b70ea606ec9be41b785d20b7c043806325b64b5c15a8753065a1f249be829903c642b20b4c1b7039206f40dd82e905be08440b481f11eee434401b92a30ea64a2414d837f0e760f3a0f8c16903e206dc0dd82e905be0f841c1416983e206dc18784130202022c0e481bd03761f54868806902d10c3e0de81bb05d20b7c96b875326fa0f8485d41f1836e06ec17482df07ba4df43a992d708aa4b620dbc1b707f20c3c1cf82f91f4242ec1ea81f087f306dc18782e905be0f840ea8383a6fa1d4c9c0430f84220b7c228829b06fe0ba41ee87b3061e09d410882df08a20a5422d808700c60fe43a987590f924df43cc81e321620e0c81785ef21e1116e16f808700760aec7ac8f770236116a1fcd2d7254600dc7c0430f87ba0ba40ea83c4836f0c3c16f85b70ea608449448295056a0a6c1bf87590f320fe485d81b7100240120dbc2e902020144054819703da0f440db83c48c5f01a40ef80e487f316dc3a982df04224a2414a82b505360dfc3aa879b0ea21ddc03180870f924d0c920810101160ba41ee87b3065a0f141e3827501b2078c0db862f00721d3c0cb819907f242c23a7c11702f22004815928f21a10fe63a782b5015202bc02a84cd0cc20fe23a7c80121a50fe608b821107f2050c11686ab16610fe60cc83f9218d06de0db92168bdf07bc08d85ee8c5f1b7c80e45b7a5ae4a8c96c803508aa040487192ab05964c9a22ac275093a43ca187c2e905be0f840ea92e125ae0c3c209cf9921c50c3e96b81d507c2040404582e90b6e4b6427a80e500da09d4875848921e5057608e80570086057484f830f08aa18bc20987528c5f1d3c7b645218c42081a22ac11d02ba010c02b830f1eda0b7c1088451084f0a5415d907904ea4252187d09f061e070483784130ea64b5c951907900724aac0d88fda88270b7c1089237251247b41d6829a861f427c187906f212a0b7c1088413084e1d4c3ac923725121e648f692e50535109e96b827520f1104e08082df0422065c955907925b64b5c15a8755015e02a43a8879b099a014402a8fdb214e42bc1fcc03b0c9a1254119813f084d0c3e84f82df26061df4814415d823a015c021815d0202042c1878fab2182066c16f877f21ca09d48a5430f861e0b7c108838108a20a6a1c1cf81033642c2104c5211f4105ce0e9930882df3d649378fc882bb047402b82df0422021c031804308aa05743e281c7061e08247d5803725461d4c3aa923725121d843bb9245053605bc0b991bd01361cfc805862f028a15a420983f90cca45da104c1c7061e0b7c10882092486402c01c838325451f160218057023a115416f8211010e018c3e284510536) (ReplayFast.packedGroup 6 0x66c79f502f8c4e1bba815c28f0709087e10f82210df940a637e82210735407e04382d9254d407630680cd0ab9402e087855c9fff046c4004ff9811213fc3e44feb85c6073c9344fe381da03dc75f4fc98c2617e27dbc1db072206327d9c10b1f6307540724fab8216075c0724fa18a2611ca7ccc2e5058e3e0610b82aa807f3e9401f90089eb3013403f4f298d0a1952793c62b0ca53c7e3d782809e333b24072808d07353c4626884cf1e813c2e17e83d4852f0a5c22e4eff821a03fc7a34ef589f2120c14b84629de30ae404c92ad256d3b86339826686db03a401b836d0c4215640cb908c9d93023c17780e49c3f045408d8f309003018492547d5838a05dc96681608f8b0ae418247c380b600ca3dbc0d1019e1cec367446d85b20c0423692b6852b0b6410782b705291ece0ec8127824e059a224c50b08911ec60ed839105de0f123d6c39123411e9634d879d873e0a241ca479b820202b23cac1b307cd1e3631486508f130dec395415b847e0d6a0aac15b003605523c3c4350cb11e0637b865888df0bbc1e64449880611ba221c443003e11223bfc10301591df61fe84448eef1c8c378865a8ee31be432f475f8112020c2c8840f09b51d3e19d839a87130e8c1c444758106021c23a4745849a0d7a322c24706c10ffe37b865b0cb2016c1ff84448bfb0a941cd45ef886e19622f5c32f0699172e31d80328b8317b42e045b7864e0faa2b6c63b0c7200ca191c3110645149635c80e488fb05341af447585fa0b0222dc13f034911660f381a288af091c1ad44558c6e196a228c2a507291136199838a8897085c156442786320f9220bc0850106104e0f581a2880b141c2aa80e487f318ac34f43f38ace170a1f6c0630fb2499c912926900164cb21d8c05501550e0e2ed84c686db04343c3436b87ea122414c436783ae0434578430f807a03cc24a807285f700f423e829988be0a5e98c807284b73ddc26a90c6845f01240554209811a17fc2fe80e50042063a102c5cb1c3d07c606880cf263a06d631e86ce80e30f4c0e080708363072c1b4815e82f316640b14173807601ca0aec6450f49050e283860c823b19a433786fc81670ba41964057880e101437e40438086015c08e80e7016e02cc0a18eff01e203d407490b522563e4c941908902ba436c13a911a82bb3fe401c808b041a057417481d516e244a489784890cca01dc0b7d22726590576106912302b240ec88d81b502e505661b482fb245a09620a1c04301660572077c4ef036a02aa059c11d016a02dc0738057008603bc07880f501d202cc83790ab1eda050c9418fda8287022c01c814305d20f840ea8b7126fa42a43a98077091242ba0a1d09f028640a484a81d307c64be20a1c369022a47b4916815e8167047407780e901e202dc0738057008602cc7bb814302b23eac0ea83e1258a0db47ac415984220e0414d87b1249a0bec8de8f5882873d1408b81431f5607541f082e900724df43a98077093a3ee20a1c21107021dc414d81970f62493417d816f02e60822059c11d01de03d407880e7008602cc0a181592506433a0a1c0b300a2047407780f501e2015c05b804302861e0486741438422490c0d882b5052a1ec4926928523da46f40a18179268e452a0bcc3e30c46080a0a1d17305f64162059c11d01de015c021814301ea03c405980b5016e039c0bc8fe3219e42ec01c811705d208441ee90d303e2065c958837f0f6640ac1e280e1040a1d4c3ba8077028a11dc24a84890afe431c864805509da4d42102c21100c6490491b873f02c249141f6845926ed07c617483dd21a6081403b81f10ea640ac0ef937c840b022c24a8489218e43248ed8b7083e30844031807704b61d4c33192410e7e4df40b083ed01c211649aa90c882f302d405b80e707c2075480f8179262a0ba40ea811707c208441b541b7880211120bcc1d507c20db47e44143823a03bc07a80f100ae084405980b700c6050c8608fe3219e0e0408b803905361ec494092850e8e0fb403b924508ee1134331817b2191050e08e80ef01ea02cc05b80e700ae010c0bc8143200a045c01c914b0422018c1c0829b0f624a04942874700ee49141f68477089a198c0bd91568287039c05b80f502f20f8c0a181d325f1050e07380b701ea05e40598143022e00e40db856d042202cc05b806322ee07c400f805522d2125403b8753246e1cfc92283ef0cc60c0c8b641f1836a02dc07380a901560ad427685250c9a45a20dbc21100c60e0414d87b125024934942874700ee0bec92283ed08ee1134331905302f714142374143a016050c7e44179842245cc80d8381022e0a6c3b887b1032e493417d905902e64572077c04301de05ea0acc3e1040903be08e80e700ae010c0ac81b702f203bc76480eb1de23c2c96283f31dc103be13d80ef045d05962f0815681df09ec07383e103aa09dc0ff819708ea059405b8fa121c6417407780410576457429291ad0c9a41420bcc1b702f23c2c028813301ce0f749628ee1040a3bc407c8f2702360ba41ee82751dea084405a80b701ce4c441b381f125620dfc14c41f1832e0a5c05582b509da0a5478c87b1008e1e740f8420583aa496a0bcc0e702f209ec85d80f9250645720bcc1b102f106de0db8205239e3b240758ef108ea105a102c27b040a08be7d080eb2175081613d80e707c2))))) (q (q (q (ReplayFast.packedGroup 6 0x227404a828d01ae03242ae838713020ce414780410dbe0f941cf8384870f248c49d80d501a60244045802b0032023c04f86ab12e6111c1e7898d083e0ebc36f91211f4e0ae489a428d8082010c09b889d12da0a3449a8984851b248c49d8091005600640478527027a260404f8973088e107c8aa413d851e447209bc82b008204dc09e85d723760a3209ec041012a46ec02080d701aa034c1e7860d229e0ebc42a4137812a010406b80d501a6023409b8607027a1c541e7828d2132453c1d7906b02e221fa146c28d129a17c44ad428d8bd217d44b7413d80821c9209bc0410e4a035c0698091011a1bcc38a860d0b9d0256021804111ca025446c813711aa174c467859f11a504de09b885b0bc204dc42d88d911a617a446785670bc6232c3928091011e1bc435391a511c104de0b8892711b102567ad85d90bba216c0b888870122022c0158019011e023446785db1196025c7b0828f11c2027c46e84471261010e7eb8857012a24f4021885b11b217647ad88cf1012022c040808f011a05c41f985db1196025c25a8f611e9a06940d1828d027a04dc98791de80873f5c0208857012a24f402185d3075a0e1c2ec894c870f022c047808d02e20ce48428f65204e0ae415d908b20ea0e1c1b4826920f90eb62ec887287571a1439040438082215c04a893d0122023c48e85d10bb6010c14783ab10de252c43243ab86720a3c815838b073e0eb47e8404390ae0254020893d123a176c2e883390e0e0eac021888f123e3f0444843ab8122023c433886f10f2159c77d40438672022c0468043123e3f041d540438e0e0354048808b011e00a4046809f0d4e189c31e82670086246404b86ef1eca16ec4948955129e1a1448dc41f0c9d246648c86ef0ace246a498c41f1ed1247619c87070122023c4398931123a17544a6856702e225744b08efba05e1a9a4aec33920cd24760208873123a025c4988091011600ac00c808f011a3e347b2828f2092027c4ae8447083e3e7a4a5c4b9223524f62ee8834812b02544a5893c92a712e48cb494b8bc2203249ec5ad104d24d619386e0812b16b404a88cf0ba623540b88927a572234a04ac5ad012a169c49340958672174c04a8935070d02562e98095126b05c449a40958ba6025449ac5a7127902561d7839f0ba63f5c02088570b5a025430880d701a6024404792b91296181c9a64095812a0ce40cb89350ba63b044a98fc125722512760c28f128318ac34d4935926a0a3c815838b073e05c449485d512320eb61f2809705f20b0204ac09101160204047808d0b4e02544a2809f12810eae04b8f64812b0ce4147902b210a40e47c6911b075a0eac04a819b1ffe13dc27f861a911f010406a80d3064e0f9435583ce90af215c4474895848e196a447cec1111d2246048808b005600640468f65212a134c2689093212e153c22248578ba6224c2f085d910ae22540b892b9112101060209053101d3b062d1889091bf3dc47ef83811f9d12ce12182ce8517022c047832105a107a6198834c8083205c7eb808b011e02341ba81e902ca0f8c1ef84b3102a0a2c1ba816507c60f7c25980d50122022c047802911be3b040208efb057a3d4c1b48f829df740dc1b490f48083099c13980409d83022c0479113057a3e3a020c663038e0eac0208f931f163e5476092530ce63e42020c663057a010477d9119222e03a41b586732229237e1ba928d102112ce15a8091011600640478029051e237c1c08fdd09663df246fc28f056a024400c808f00523d8c7ae84b384a6027c42141e986ea3f5c06980c9004e00640a881e907c60f7c100880d0966237c7e68f738bb23efa46fc0270032054404581710702237c79f82b91ff912ce1ef83e3096620527adc5d111a912ce013801902a2022c047808d051605c47f988df1e720af425948dfa0b23efa259cfbd1fee3f9c1b4826b1fd90a2e7b090252106421c1b482bd20f609ac83841e9901a0dec4278375004e00640a88f71051a0a2c1478fd701aa034c048808b011e02340f48381209205c47b9809f0d4e0f3c39d86f70c7a173c46f8951253a253a0f4c027003205447b88091011602040468fcd1f7e17642ef8fd31eda3d347ad8e1f00c206fc41a8821102207a409d84b320b3174c41744b3896612d49194fd385720aec0cf906904ea418a7e6c08b011a3cc415c82bb1fa609d47e64fcf811602347e78fde91bf1c1c38188dea0933f042e985d120913fce045808f1f1606747f94fdd85760adc7cb4fd190ca05c448d4f638116023415d82b71ec53df67be82b921b93f161478f71811e3f447b8819b033a3f727b8cfd10116023c79c81991ee13f0682c88789f7b3f047de83df1f893efe4068811027e209a7decfbd1e5e066c7df4fc19f820e047de50238c560a3c25c869e82cb022c0138019011a05940dc4f5d8116023c0468f5d20e20ae48394fcf9f9e0da47de9023033e3d327e7c08b011a41947e7819f1ebd419e147838a9fa3022c047808d1ec2419c0cf8fd0a0f341e447483a3119141e61d08911875e2442835c95b075e235282dc03706d713f41b55053811e022c829505982e2254a829c31905a140ee11f82d29fbf022c0468f679ece3dce81d8fdf033a3dca7b3cf6720d541462f685bea09324d42d68960a0870e841eb4fd7804e034c0b34f679fae067c7b3503b8332) (ReplayFast.packedGroup 6 0xfbc2304f8b820602ba7c3c2b70f511d0628782f10d4a1b3214cc2990e813dae20f8f269057213c41385a310553d5e087810b0c493c8e521867f14793b6676c91e69de30e6c16391f09db3121c791422f81fa08ba76bc64100653b4e1cd83ce927f08748d34423808e123432684228c1714342e6860a8d97085413346c98d92038c365492d854a0b32492cffb1dae09dc7f447fd85ba03ec3cfc6d7236d1e5e38187208ef31de449685a712491de62d685a3127d036619886ee802f005c06c848700d2019c2428ee48ec30f7437047278f464cb2277c5cd031d0db60df80f7100105a62be86fc822b10cc42540d99de2005a04dc79f046101760e680398b3a058200bc72700da3b4c01c872700da05a47b5877900723b64393801700da11dc06e80cb013613ba00bc797022a03cc23b80dd01b2032c036806b00ba3c8c7ab8017093a442c8c382db23821d4c3aa92410ec206c48b883df06da1ff48c54017804a005c26f91ab0ba611127abc49d1f691ff60e68ff88f2f01b40348f8a8ef31c9c0368f5a8ec70bf41ed416980da11dc06e80cb02d213be79186230ab107be13a865a82d30f8c06c80cb0bc649fa04dcf2309da3d6a01cc72700da00e424e90cc80731ff40b481bf00d201b40e190550e4e3b6430e806900da03c401c847701ba032c2ac84cd20ae125482792a309da1d547ab8761013505a63938ed901e200e423b80dd01b2032c036802102d2156426681ef09de178c2ea84eb031e06643bc84950f2e1d8c04d8fb48f2f03c401c92ae8ef3036c06c806d00d23ebc82790a50136045495a876322ce49340d844ef81ba032c23b84ef0ab107be06e80cb08ee1564393806d1db201ac0f78f8709da440c24a910a83df01a4036806b2062045406e80cb0ab213340788039033e026c3bc876282d31c9c76c80f1007205a4957879682d3184439380f103de03640cb802100da3b640b481990ba2063a0b4c1970196005c0b4409b833e026a40fc08704221d0a04dc0eb01351c9e39385d90bb6208c23b806d00ce009400b881f088a106478b4fa786d220127cfc20d04b13e36147919a9db70e9c9094ed988ee009400b87270bb617742ec84450042005c0a9806d00ce3b6476d849320193b6624384791db11c9e23b87269f17127482b4f6b893a45027b4c0f305b61f24400875300064a8a7b2c48509223c5a7adc493093a46023fec06d00ce1ff47b28f5b1e413d9624284871e553d8e10892209ebb0b7c9224f5b80da3c8a3dcc7510f713d4e79284791e393d36373834c9e47126424e91889de3166c4144ee78c6a196a771c2e326053b4e24e848722b53b46006846483330664836819d1ee906660cf81991ed53afe380872e9d7b08344b04b27838a3ffa409c8131da63aec0cd8ed09027204c75f819d1dcd204e0cf81991d790a66009800505311a4e19083ea886710cc28b872700da019c25642fb87de0bea219c4330d261c8a393c83110361694414469381ba03645934433905201a4409905f0e4e3b8c034806d20aa121c06c80cb040e40b4078881b1062167c411806900da415403590350e3a0374065806725b212ac830875b086619943f5855d0daa1a4a393c37b0e4d204e393837b1052166c03680d900d6442406d881306d245bc44883cc9dc701b403480671dc6166c79141b5836a19da393cef10e4d3bee2cd903492871c24397472780d201b40359159208a43f42cd87270e2e250c33291649de3037406c8727164f1c54306416384c248b40b14985874e48124bdc5e3040125ce1dd83e892df01b403586350ced25b63ac87d709061174003807292c30b6c91047418e824cb24aec6f70df6088a4adc3ef08f211724a7cb170b4e2c9a4a5c1570bc205424a2c52d127b4dc43f24931809203f403f478f803e00940158031233e16423b2c0d1019e1cec36944e789ce0a4e1fe84c281330e0415c809902ee000c007893081331e3c91d92cb0eca0a4c0028098927716e40be493185b23bc2493c1c50236058a48fc40b0df9247637e89198a1e1a8420584c4922f1c143838cbe91cb276c4d188e1827e297246cc06924ad23564d880971325234e4fc867b13ed232e04b81a691231c54391488f8d0a0f22181c4ab060612ba443c1d51d91161637485850ca521fe31a86588efb196c32c805b0ef921e604b84dc90e70cfc0a4835e90df17b42de48658c5a1a6242dc42d087600ca42bc01b267516ee1d383d68a37015405844b58122023c28d43ad875a010a208c08b011e093416943ad8116023c18c828d847e0b3a0b7c23f06c104f60b78072812b179c30d4043902e0254021880f0bba203402080d701a6023409e85b502e21c9c38a81370c1e4264146828f128a17d44c1428d811e0234842413d8ba220ba09bc091011e1042021c0950bba010c020889d10fa176c045808d1246025c2e8813d12b102560218137008202542ef85d312b2227414685e110f90a36491808b011a025c09ec1711ec902560218137113a025419c804112760a341d684b50b762604147869b0c4e18ac4b9898512da035c064813d0f0e157a09ec0910116023c279813d086a14ac48b48098e2218b437745bb8122023c35386270c7a1bbc388897a896b010c09b828d113a02542ea85e312b221f40b8895d111e26021d6c5670baa25621c3c339075e40aa146c043026e)) (q (ReplayFast.packedGroup 6 0x12c464e8ac709622ae457c8585176e2cd44328fe7165d16165818b091bde2b74315822d0b0a3fce198933295f312c47f98bb7166e2be48868ae69fe712c49118b02957312c455c4c9d8bae3fcc64e5059845a49da7f9cff3176e41627f9cb031be308b48b085871e4d32762eb8ab9a4462ae2563caaf1bf212c45688ac7159a2ede20f83f909b60aec7b545eb9bf2171c2f59167171b04fc8ab84b1171a2edc04b8ff309b6136420784190a2e129c6dd4bb7993a37c248fc409123d2e365c68bb7083e16242b28ba2a2cf12c46fc8b58a2bb089477345eba2ba43ec09f85c90bd60e6a6f7c4b110ca45846f987c11bdd4586116835096d3488c5b4515da2ba37e684f8df8a2bb43ec25885c907320e7c9118c5917aa456e3868730a2b31c04398511585f2316a64ecb8d193a08b4198834ea1f7171c28784c50062409a607c09705852d665ac8c53181e107c856c09709b5417e02980aaa0ab0cc46ec4e0785f20b322e3c5d50bae171c7034e37863a450a703c31d059a0b4437082411bcf040c05545c78baa171c150850f098a0094017840b1bce1df26fcc50f0989379e048885b0cb21984205824f00653766112834a9b1f0a1c617c22f05a92c6e84f84c48b8f171c19090551b1e12c42ea8c2f20be171c82a8b1b0642379c71b8e351b9e1c046ec8cad06621c84326834a9bcf0a2425883f8985f171c82a8321185e363e7f38e06985f417c2e383210512175425883f91bce37e42d78c2f26b6363a82fd0fb1c4e174472b50598b462c5a82ac3bb0e7a1724726c6f523dd2c6e2e382890baa12c458d4e2f81260b52703c6e10a064cc258dc32120be2c6c1fc8c0f1bcf107c6ecc4d718b7145c3704b1b8d3a314a2e3c2890baa175c2588b1b0b8e1ac462d8dd907f2379c71a87971c5d379e1fc8e4d1682425c6764dd98d62316c6ec91591c4d37666ec8fff1c4937667ff8b2f212e337a62dd0551bb20fe448ec79718b5171e38a906d071a171c48e4dd998a63ffc6284cbda0b21622617cdf90b5a379a58dc28909622c6c8568c2f07f238dc70385d11c3a17c488a4c2f8d3a389a58dcc2f051217542eb84b122b617443e0916107f2376420f8cbd1656167c58d4cbd827e457465e4dd99bb2167c6f35161a2c23ffc72bce570b3e3a428b0ce8f0b3e39528adcc2f051217542eb84b122b60fe47268b411bf2399409f841f22bb15942c44e4d8ba239328adc4b10ba20a247269117a22e3a528acceab0b46395a617c2890962417c2e891591892167c617515987f231142cf8c2aa2af100c28584c49c9b16b42d18e4d07f2392282acc5707f23182274d05509d1450e12182cca10b0ff484244e989d2450a7fbcff70e794556198856b0ddd454e65283a71c2d452e1cd9145872a076c0c75143863a0b4289ec62b0ca144ee0f58a84a26b17d42de51318e1644b62fa8732a25703841e6512983d6269a893c02d0329448e2d185ad1c9144862a380e4a1c70094871511d8b4e380a88cc5a31c91445e2cf8e5aa22b2614656511182da0fca887c31d05a944363869109874e1cc2883c7070e41438e06e84caa0ab175482a90e2a1e305c422650e38a1e0bc4871509f881643c2110c221213d438e15980310995415682a90e2a20b19fc1e450d3865e434a881c3a719d9440621a887ea1fb16b462750e3a1c643ee14484b10d3943e62ed90f78b5a43d62d18c28a1c7176c87185db21ea16b485950f58bb643ce8458e9ea1e30ff432c50ef8a1e1b3a874c5a3163543962d68c1ea1c7387471a90df8b4e381a7a6cf4d0e414376374869ea1b716b484550d9886a420a869c16d072d43462fa8e4ca19f07ac0d350c98c5219e432750558a1e4152863c13f2183159c2c450b1863241f204ec5670c520cc404e50af83d6186a82ac5d5216242bc82a50bb84f209ec16a4dff8bda17c46ff50b7827e26b2858c50f0996102420590b0a16b159c4374e4b8bea392a859c5a31c9942c638a86fd071a1cf2857c31d215542b66a383f91a8542ae27086e0a153085c32f50a786320b52852c5490dc1427e10b865a997b07a465e5097827e07a284ac6eb0699424e0e880e4a11b04fc1a6508b8b3e3992844c13f06a1421e50f8453144d4216121865ea107090c33050818486196a83ec24305a941ee2cf89f0a0eb07ac0d050738aca0362838c21d05da0aca836c7150e7936060f58d80a0d716ac2d6859f1b4d41a62d5859f1469419e2d38a56a0cb0c74370506386360b5282fcc1b07f2307a82cc6ed0699415617886cea0a716ac2d68bfea09f15944044fdd8b5a278a4a2c0f51289026616e80988f2f19ec3cb496d81ea25b27becfdd1ef93fae0318feaa03b141c80e4fc989f63f2277ac0f51de908260ee820882b30b8c0ac481f80c6207a7adc4871eb524ee0e4893a82f307340bc4fb385d23eca3eac11b0fa9412607c9238a08b03dc917503980ca487281bc03723f1182e0ee860a89df07742774fe381e63f8a3c6c6790f193b8617a8ee0a06b078c990464586ea1912077c0ff01dd40c619d8394840b0774102502f8d4646e2813c2f1055923c64789025810a021c226500d85e203927ffc62d0d3d3ff6112840f0c4e19727fbc6f507293fce20f84da9fdb19fc3904fe98e161cba7f3c71724193f4e37987229fa31be433b4fcf81e60a627e6d22900e53f0619d83969f7b) (q (ReplayFast.packedGroup 6 0x2fe637c863b19ad2fd65fa8bff189a16ac6114bf597f2414c2d88bf497f32fe42d78c18a467329c2d78c8ca2232a3452185ab14c9206e00b881aa0d700b42be91109b2b46e41ca4b31966241ac8e28a649663365459892329b2b380471085a91b2948e6046802919ad48ce6db85a11ca148c63808b988443335c110839a96b31c548b085150c0e034c5ac522f848e0d7a915c62d0d3548763838705179d30ce2f48c32a43319dc13286cea42f273c2d289d4a3fb47f462185e9186947f62f885ed184d42a625c90a8a3f305b48f851e7a3ce27628f5c3e704ea0fa28f3c5a713a9477e61b8c09234631228edc55d0951473e1cb8399011e46e2676cced0699472e046808f0731472628a91bea38b169c2d88a3499db1bb41988ceca3830324069820702c946f68dc80330302335a8bcca390b5229aa861d0c322f2186486250c38c2a184c86151b986820d0c019518d8732023c8c64e4d9c9a45828dbc3bb07cd46a695c85c31a6212e46a851a7a572170c8caca7109722922676cccf1982327c67685e923492d660ee8b58a31b0eec8fe82f1073145ce3828707196d45b628a8606a2cf0e5481786fca2c30eec39e5135998a468c64c512387fa131288ac4b910dd44461a0863b0df91e9631687a524253fa62f88fe8a1f717c46a650e3865e0d2a86dc5f51fd12cd632c8b350cc12e365c6834aa16b19dc855c51323b92d6606f81e323f921be2f685c110de05b437486e50d3e1ccc1448b58a15315ac89a5095844a1972758c527012e1362755c6350cb93a461fe84c89b9f1c246e74e6d8352063a72bc5ed0e652c6e2818b1a8b0b10f432c409d813a16142ef91149c4f333c6b183a71d19386e2f689848c83190437e4e0b80a204040544e058bea17b47284dcd989e169c61a4cd787360e5c17782ac98cf1bd41cb4c538e021c147234b998e061c1473148e1892e1244242917e8b0b174c04e44e98c7608e432d423b8c7608ec32d409d8b0a43ec8b6809d11c2307c71384e9173208b493b8cac961b0e9c1ea48e18b0a43ec629916d0bc60274258922311c22c32629c09d22ce306a205c40b055930764328c1c988b0f341ca4c3da32e382a5acc39f0731247670d85a71c091d862b58e0a8693465c60a409d8b0a43ec1a4858521c6024404e906d0d6e0f041e184c716b2039204ed16d0bb616141a486b10ec2247461e8c451d6233b404e8e84988b1d8486d90b2987b3aac2d68e90923b314c48e8c609643159c2b28e448ec31d842c290fa8ec30d2435884b122da178c590876096b30ca48554b21a446373409f869903d218b466f43838dde0cc464c43498b0a0e0c2c2834916b212c46228c3d165642d45904c45968630f62f19114881718ec85443498692161488a84e123d61b845ca850f0da6132c38b840b0e4a09bc33b43498692176c8b643498b0a43ec1a44bb182da0a241cd4ba390ca311a1a4d18d0b0a12c45d18bb1187a0d2491191728693159c38091230c560d2455d4c3d896230f45d59173045a49dc6674c3d8e0230f43158abb0b060d26377858706923c9a61ec5ad1cd92ec65d88c3d216a313261ec5670e0216b4622862b0d3e1bbc144832f22212ec661b85ad18812e8e2588ba317623abc5e3822d24ee33ca5d8d2230b5a3a5a373c6e706952e8e87e8c66971b0cbc1ca4b598b0a43ec8c690950b0a12c45ac813f22c22e342ed8e57174608b41a7833119ae42d46654b59896230f46318b590bb642d46244ba39762167c5d143838a1e0e0a8b0cead22c22f028c6c58509d244520cec19d09b545f620f8588a1d30ab41ca5095a1d204fc25890950d3145ce74a90b51cf545b62c29114a2d3025c7d150e9a1d2459e2589222a22344441cd51158a1e131a874c585096243a487dd09f0a1e132a874cc3918b2159c2de85f5185540ce2ce8f489bdf32a419888e50699373e2f8872e8b0b17542c24dcd90ca2cba2e5c6610cb610fc2e54d97873e481a470c8e103d232a26a1c32707c932762d38c14972b0bac3704b69a5921b8259cc70d074e4a7a59ac6f923e12cc62d185af1b3d2c261939348960b0be43704ad1845a422255dc351069a1bb437385890c9a1c822f5c2f10729171e194931e8b0b171c2c28df9157617ac5688b99195a41647134ad18962488c35884b110ca38922f5cdf9157612c42f58c1e958f1c4494e4abb8b8e16142eb86b1158e2b445848b0515762ce4598841f162308b48194b098962175c3589223165e2b9c581c62d0e220cc406c858306992b462eb84b115a2488c5664ac78b0a171c5638b8d0b8e161456384b11606488c09f81e91122338a581c13f03d22da48b08af98b4632e2563c4b116b21d8625886b12446219462845858bae16143b08ac71bf22c32563c4b124462c423b0cdf90b8e16143b08b991b9e025c60f84b11c4e08b4162911509b11d866fc858521f6171c3b04ab980a602c23b0c4b122ae2be455c8865158e2c0c91184b11c56373471280970e2e172426c87250732145c3b04b038962488c6a1910d19512b1e2588ac695f317ac55c8701158e2be404b84db09b2145c911840f0e4212442538d9695f33734116834b06623252563d22317292ae69118e2c8bd7488c60d45858bae171c2f58ac70b0a2c1455d8ab91bf22cc255cc22d083e43a45a086530c521f0459c45859bf2171c2eb85eb158e) (ReplayFast.packedGroup 6 0x41646534957986e2f4c6148c190ace4bf24a1c09125d906be3c481ae8dcb0cc497e463389720fe22d5c34319ad06be08b88910bae178c0d785ab14f62a645248a4c8b5735cc6bb8d35222a356a0d7c1170bc622442eb81af0b561b943198a4912862f044a98ba69287250c631822d24ee33ba4a1c4b9232e30d4116896a8dcb26343728943222a2df24a1d11517e2354411692a125720e7c0b690e3072d1b962f68d371a6218ac385856b0e6646a4377839f21a516ae0d788910bae16ac3728bad188608b493b8cd08b5735944ab89430f8235720d7c5e3112206bc2d58a38966b12e45db45ab966a16ac524c5ed222a26144fd45ab8bda2924385856b234e16ac3994b3594aa2a9c4a98a76947306bc44885d715061b964af898513e506be0d785e1143916fe37285be931b34ec6ab8d6512a635fa4c5c37923f20d6a4b4c9310501257e2f685f114d1255e2f690fa927340a466b49218a2a41b229bc5372241244e036934e90df12e41fc8bb112dd1dee1168f6a8c6729344e889b720b227b22cbc3792375115e66b839b005a115a26dc6e104ee12a222bc0310afa087a212c9131465045e2eb8116868321bc51c41af8b3e287a08bc1af0c66224408b422181c215620d7c33b044206bc917423d81c2157208bc4250e3a045c11e85e10ef20d02212c23d09b6109422b8c4912be0d0222bc42508ae17848458e3488af136c22b89de884b109411e8597022e255c1a0459789b6115c4eb44258bc6109411e8597022e25a41a045978bc208f426d84571832159c2cb474b86760ddc1ad835d035e47c2212c5e3047a17843a5877b131a262c71e84251d6d1dee26d85e10ef6115c612477b89b6159c22b8c1323fa46923a5c23d0bc21d2c08b877b12720d023bdc74b022e17b411e856706824694490474b89b6178422b874b0ef61bd4391477b8ef6088222bc33b08ad0d0619d923904a2492c1a08659166a196a5d1c50d098d115e1bc8456966b060495f46db8a06131a2d5c16d073e3f0211ec5e11662178c11e43ff85fa1b6a11ec23d09b617841ff8c091b9637b46f0833b0ace49646ea816d0bea16fa1ffc5e1047a291c11e85ab146108f62f0823d14b60ffc4378da887ff159c1ff886f8b4229aa1ffcdb31b72367c2fa91a4847b13342f084db10de0cec92c818124720ffc59a823d1227169452b423d899a366c48984b910ca366438b823c966b178426684db10de0cec92c816d07fe495c59a43ff8bc229642d58a3684a3052c128835e847b06bc1ff835f0dfa18e411e486f90de312461b84b90f822e8a437cbf710de307c25c87c1183921be2d5886f17f92fde60b85ab17ed2fe61bb872a90df12e443785ab18012cd682885ab1b85136e1a386330f1218cc44884da92df12e48d186e90d31136e2eb84da92d749dc661488b90b6196226dc6330bc2178c26d871712de21fc773872500b6222c21691c120d646f2445c05b0c6a11141fd826b0ced136e2f1896b09b61784445816d166a2fe47418e1719a2391c316871120e52fe695c8ddf24ae383259acb3517f230cc198910d1aba413c6a64c339992373c65a4bf99c2234fc8a99212966b21bc82885ed097234bc4c28c9492d7136c2f0888b02da25ac74392b91ccd25ae4b590511abe332c59c8e4292d7384c6a38e1b195911be1cd846f072d197617e86d88ae310ec32e44db8ae2224431942bb8576136a4b3cca7226a159c662492f844a43722b8c57111172fe4110865b065e37622b8c18302da17842f18571111622c453c8567234616fc495c5f51ba922c66f692571ce9223617283949117383c6e591a30ad638022b8ce1d1ce23a842b385708fab034430647cb87764632319c5d7022d0d2628684c4822f045c1a48c410bc2305c2d18c268693178408b83491846178c6088c4d0ace318461991a48693178c08b86330bc21f2c2d68c0309720d223e5c5e121c91dee0b6925a8e97300c88a8c248c67178487a8c188b2f22c445991df084b05b41a0c221166a0d041a1885a822f17842f18425022e08ae70a8e730b3e391208bc6330ace43cc08b859f1bba12e48d2861309ae161c67641178c6643cc2b3819706fe37ac4b589671766469466d9277066208ac113834d1ca2165c08b46338bc2388471a8dd3097230f2212c4250c6616b42f08a588c6717842dece0f0b4638fa212c5e3247610942d690b30b7a168c8b98b9f0b46159c8d18085032e0dfc3ea8cb706621bbc1a5834d06e618cc1158063022d134626886da8b7b168c6ea4571a1a216fa212c5e1032e10943a590df09720dfc2de888d11162d84198870724ee0d3402287cb0dd215bc2b8869f028a083c3bd47cba4ee011419880d90c66045a2dec4b90f960cc41a582250b7a103c32e86270d311f2e25c919719451d2e21285e10b4e3722212c5e108ee065c324837f125e24ac5c98e1d1b9612e465383310e0e0d341a5822b044e045c374856f0ae21a7c39f82bb0f96109426d4117a34a1bbc8d181c90c62045c3a5523b8bc22cc286ec40f0cc116f625c84d709b6184c15d90dd0b791d2e0bb923b0e95496e82883f3182612e4631525997f247c466b801d0062111432e4eb7a0a20fcc6fe84b91d6d495e2b391a2a0a3159c828524d84921982925c63b0c7246f2922c7070e0632aa6ffcdff1d7d490e66d85ab1921414e198870706dd)))) (q (q (ReplayFast.packedGroup 6 0x4d52871c3ed08be438600690df8026488286eca1f03d62672869ca2f151e07ac4d6481f80c2018c1b94727903e1c9a13ec93104f9422e1b9908b00c24c3a328c7210dc61942868c2f50d9514be27b852ea167016c129508b86de0dcc0e58160924324844df4b8f971e271a842c105040141ce18c892ca0d70c9c77386e10cb6198428486370da6318c17a8281009e129403f506987320fa40e88e20a0b73f9c1bd87af04fd39d63158e750ca1414619083e8a09f016c69d4fcf85b63f3a814c2a7053a045a7d5c05f25d5108e26784229ed313e42cd895a95e3042403381e315e13b9627e83f508b93b5e0e281609d6f149c30d41159052045444888310b4e212a429c0f300e504567438853105220c42f881149d0f3a1c4184ea18d4a131274dc171257110ce41884331d0f169c4144433909620c4219871510a617c44144e8186720e841b74e7592820894738c2890599399e05582d49ccb10dc43f496d80c2491a148c29123c90a5e247803d00e500463d3875925460014996400392da120c8ec88070022000c14b45498a921aa42624e5180b247cc0a94e4784863b9a721c04b00fd38f632c84e910b5388608692949c3b0bc42a58399025a063a70dc1fd1c2d149635b85249c330bac7d54e17877e0ef407248958c6a225270ac5ed2409384e06f80e10d9d38461d083d49c1f09ec76c4e0d8de61bd40984e0581fa02b2076c6390862196204cc0ed01313806330865b0c7211126f8c0e920b537b6220924c9bc320d42d8881c9bbf48d43aa4dcb81a618326e4c6710df9370e1d189e698c317842ee8b30983b318460e4db98d521ad41594cf199e236126cfc1d50371366e0198181239d0c4616982d506220aca6ccc2b707a935ce046808f0735359689382aa9a77024469d4d5f83c60e5a5aec3a707462d726a8c2e50555088606682209a9b3e7415e90e09a8f085c1584d3f86760d7269dc3fd006534de1fe8d358a1e130a698c6370d4e1ab484f84c29a5f0c8416a44098812130a693ce051c8a17c47394c61a46616c4630496f819a25ba67ac2f70da52c9e2ce8b2699e3349c1d08cf299df0e8c1eb4c898c6e1a9c10b8cb098c3322464685ad1921312663086e097ef2fdc6244ced87f631d2668d1c522f1330609586fc996b196c37c835a99631a9c656c6af0555327632d86f90c7218ec1af8c85828e00ca63ac33d067e00ca634c05525e1318e06780d10da52e0e5c19110974f2ed45d685e9174d3186284855898bb3b942ce8f24989f018c7b44c4d85ea099a624cd01075e3212621c3a30e6530f6439835f067a00ca61bc14d06c12ec65d88a2c8e6b1cd49098e810bda3a6a619cd0d251a309260fc3a3074e31aa60ed2431961305e2d68c6898270e8450b495f92be29e42fa8a6a884b41a42124c09950617a453b4c018e361bf25feccf5075e31da5fbc3a7074631d25f8cd630bda35b2091c123024a1bf24c6c70113192f16199833118dd2ede31b908097331c841e48b989767175c2f182a50c6e1a9c287908509851dae1db876a8b43299c52285a114ed2ec650e85a3143d2ea652c85a314d1298653085a314e12e6e5cd8a6494af16bc52b4b8f9372168c4dd4b83970616bc2d18b8497072e3c2d48b82974b16844ea4b9b9486168453a4b938cf61a1462e4b598bba045a5a9c0cf019a0f324a1c50f12852cd62a784ac94930dd42db4a39871e0d6a4b5c41f12d52636385870d1981262e2fa872e92df0344307496b883a36423b0c5670ec1152e1e085ea8a73152c29c80e492cf18fc76b495788ae296a495c5f5173d24862d385ad171d045e2f0811691631c143838cb4871f08dc1228032835f33c40bfd0591789045e1c78117035e05fc88c8e1890df1c143838cb88e9716b488e417f871e05fc08b8e2b022e05fc88b45c3a27a1b6415b8940871f0e3c2e189570e9621bc2d18b9f20b232da437c38f0b86255c87a874b82fe3a7c7288c4d19b6159431586e48b87170c2d685c3071e05fc2eb874b0b3e39946f88ba48e972d6c6208c61166a178c60845c3871e05fc2e18c9d0e9608b42d38b8e8e97169c93b8ca28b872e6c611822d24ee32c21c7c5d7035e05fc1c785e308ae3a7c7398bb3166a37aa22bc5a314d50e3e2eb81af067638747008e0f0ad6178c1c78dca835f05fc0d785ad0707167c53a41af82fe419c532417f82fe06bc08b8a8482ff05fc0d78a8882ff175c0d7817f16b2178c2e1892108ae0e0c5cf8dd509722edc2f08e00870718ac385856b0bea46941c18c0888af18ac61b8e3f198a1c2c19885e108ae1bba2e1c74b02fd115e2b28e0e871f12e42e1417f835e115c0bf85d70c5622c4490886f17522e7c1c78b6690df06bc2eb84570bc618ac0bf88b1124224ac116886f24ee32648548cb6925730dc5e9838f185124864908bb48b87170c5d883f89243337482c8c4e916335bc6ac8d4f17d631f4385915490df30dc82c8cc488af05fc2eb81af0bc617845118a790676262c4b384571162495c495898488af3804711838f8bea26120bfc5d70c5606bc22b816d02fe24841c785e30bc221bc2cb896b12de08b493b834b0dda44d24b7cc3712de3022490d06d1242181a4b5c98d16a5255e4b58c1890df383c4378dca88af178438a85d70c5606bc22b832f0676255c4b5834b045a26365d48b67173e159c372496b9726) (q (ReplayFast.packedGroup 6 0x1bb440687ce905701043a783ad101b205c48880d501a60f147ef83a110291f3e18885d310ce04dc2d1886a8ddb0eb44308f710e9e23ac37692bf0822243414788888ddb1d3c475882b10821bb4354828f12191bb652488888623010418886ed0f9e20343a7882b101e208441d882f1086408c40b4841826e242433d890a9057022c047903a901b1d3c09b86ab0d52211c3808a490e6204dc406867b11e60e8c484480d91ea0e8c48547cf8dda0c442598041026e009c00c8151116e0f2c33d86a911711bb618884b30082009c00c92bf0dda05441e546eda57e0c44208882f101a203c3a786ed102e0a3c42146ed8e9e2084048808b011e023404b8f931ec212e40b888f6879722bc42c88ab117612e43e743118622176c25988b3026e177c2d688ac8623176c09b80910116009c00c86ed09e6177c2078153105610d441d867b10821ac440681370cf6210435488430e9e176c020808b00523c9c112831112420eb41e5482b9bc204da376c1370bb615146f044b389660d1c020802700321bb42e98899032e05443e785df026e20bc41084b910864afc44947cf8122022c04687cf105641bc0cf8f6c91330d1c020816510191bb61a38019004e055c3768041011602340dc8fbf026e20ec1a683311576233a449c83b0d5219ec4204847826e25f433d89768ddb01041a38019004e055c045808d03723efc1a686ed06620d441128661081e1624467482b8122022c04687cf1fb512ce09b871d105604dc4238685107617646f0843701ae032401585df0aba21fc9aa84a680834b344238041026e1a14345883b103a034c06488c90a8625ea1f0c137117e1a14345867f116e22a488088b88083262406980c926ca26240fd92eb00824ba47b940418032009c974898903f6054497392bf0122023c04680411faa3fd480284b307c20e64800838111de23b425c88f68967022c79e8091200a023c7fa92bf1ff612cc15c8899112612e44db52eba59a42c642392eb026d262609b898921624bae342883aa1634b34423498981a603241038989011642c24c4d2cd026e034c0648201040e4bac8e5811707760e7c95f915913114bae06980c90086081a966c0d301924bac10382010516010c1458d73022e1be496652eba5d60a2c02191cb07c2188c37052eb81a603249b252e981a603241d69366931304dc4c4868512ed4b9e06980c90bae174410052e581aa034c1e7842680830f7c02049118ba6009c00c85d702a523fe3a7804291930244045843509e5231619c86ee8797035406983cb011602347b88f6711fe232446288ea87b307ac1ec43ad8e9e0eb2474c3790e5123264748911119123a646283a111d14b8601b869501d21fcc3ae509d844a0b3a462c3a3074e231283fd09d0cca41fa4c1c1eb07b523fe47f828f13053f6695f80d701aa1b4a0ccc1991fb14b76112928ca5b709e432d4fd184e619da259c08b011e12ca213c041084d04de09b884e91bf035406980430789237637a8fd090eb022c04681b911ba21d446f88f2a5930de439541378e4604dc96452d58fe61eaa969c2b71e754b4679a864d1e814b3e1d78732a59b024404786a6a59717443064dcb81ae372a213d1cb084e010a020c08f011a0e64020474f811e02343a7497fa0724c5c49d489b913625fc14788faa593035c06a88910f821b4a1a2c031005e0d12320c7190c810b2616482e90736076c07252c58066062c8e752c3805e0a941a1809f0736143c0c584c2a57f023c048809ea57b0a9449692b985a6040405552b5847e0b32959ca8d0a4e294a958c9cb13de04fc4c952af8516010a62ac67b153931465c98c510cfe3152375c6eb06954ab622b8a86a5534c6477252a1863a4d2207ec4ab095a03f4276c4ed07614a7e314864e852f03d414b528f8b5e1a2452e528b8cfe2a52943c9e3045a2a5a93fc5ad150d49e633c8a96a4eb38a433d8e30a4e7154c37040fd820603f42564c0992be302454752718e1a0ebc3984a4b829a296c20f85e3149549be1ba8d429c9b075c0e88e4c87270e4c1029166a4cb0b346cb9030a4c30e848cd83d51c0f0a24703445788ae2a143588a8b112249845464e7585f239d2931c123006549863429256a4b70eec1f25259845a19428bcc0510161115e31a8891151a115c8bc88911519115e22b8659086e296a92bd10713e9386628a8e18a4970df413f4d5f83ba357a923c0f30dae43d2921c39b06aa0d0c0ab523b806200a4011801d1b2944d689a92d6965f1a145974e058bda3afa024c0491c091dfe029877ea47318ac48d52338ad646928fec2a507320e5437c812d09de1a9a8fcc08f05e238828f2d2131559477e171825ea383199487151bd8cca0b8c9304cfd9af633f41d78c80a3531a9415640e981d201ca8d3c6c90d9a463628a873ca2e70bc415951558a0a11ca2dfc5ed0b7e1cba7f0c41b0c9d3f667a18fe103363f62810c2f70d9d046e08d8160a033087c155450d8a1a0a4a7e5cfcb2042167480c513d893a121c82b5135a5ba0c0232bc49f0cad449e38387051915448e06680e10ab544862cd8a34a23b140c8915119812e271a88bc1e124b944563de9044a167016c0198431216511b610782b708d9444679d8f3525863ce2183cf3f1e5e3cc479b83071e7143ee0df92b302bd43d616c8308a1e749743ab80cd003601fa872c50b0806) (ReplayFast.packedGroup 6 0xec244807306d61d4c3aa875b1e8a4a240b987510f7a3cec16c82b7052a08c4182869725a21b5c1fe8f4709be13120b9c10f1e8e05cc27c81bd8ce63d0a0b9c10b1e66043c7a380e701a2033401d8663010e05cc7a184831dea1ff43ac8799037a03041708f3f0cd619c444c8f2f0b3a3d2439d90350c1a0f4430881f29133059c0948cc0837b017c91f87c91e5e06f444c4173821e3d1c01d8f4b09361ff43318753246e05cc499c6731e6d05ce10782df2659041e0878f471496039c0838ebb021e3d1c0858f3313123cdc06781731e862bc4133417382163ccc0838ebb037e017c0878f4701ce03440668483000616740b98f490eba4a043f489331e7e05d439d86d5260e1832578c03101a24d52525c4f709f23d148728f429313021c0df82df247e3b8c27d8f3d1e7e3d244bec3dd206925ee16c82b7226a495495b49798b3a22aa4bbc7d1226e1ebc7a1866308c612247a5496589f64b8a4aad2d91d7525460f1873b2596183a4a6cf3d04d63cd249ec8af1e6924de033810701c924ce04382e124d10f8605c80c309f213dc27d8f431e8a3d2404890e51c320f8479d492985b60b7c79d930d1e71248691392d88f8710043e14127837606fc0de8f2f024e3cc2488c4811e95243622f88f58cca3d2a0e4c1cd0392226479748d98ece40ca459c50111663d221f1c3e31e791ff607a807280270104082847f00ce13e4032890d001a004c1fa8f4511ea143c46c86651e6e0bd407281bb03ae07547a48f3f0c261ff448548d9820a11fc03384f908c6166c2ca8f2f1e92074c3d988d91c321d9c79882f51e763cfc0e38f3701f62582486c10508fe13e447a845f08ba19942cd85951e6e3cbc7a482f503a6145446c48f58082041423f806709f21f6493392250fca24344848f3b11ea23da486d2670fca11fc27c85151e92184c47b890b9e76242613d8f3c91ef03ec36b853291eb184c7a481d701ca0b5c17882f51e723cdc10888f38cca4cb2263c50f0d4a172426348ef856e0c121c6c38d0d823bc2476c0871ec5233e79c87b11e6123267a088bf89be447245dc067021222e63b388b780823d2a459c4fd09f23d147a3809115e122be13c8f3c8c434974797413d8002002c09e43e18cc6075c288806d0ce63cdc7a582db008218841b380e51e8e041475d849b115e3d141f087b4915f022427b930a87c304141f084ae8c433d2c3398f3705b6198c17886c70d7e1ad479c808704223d7491087ab0fd218848ba8f4709ee1ed47a2462183ae144423b860d0c2218847a386d709ee14d47a284cd22ad22b69818f2e9157059c79748a984d63cf20f8c4f91e8e1d9c39d89190a9a07c244dc1bb24b922663d98f308e6b1cc43808734912f0ce48154893863a4ad2444ccfd1a420e84675488399ca35dc1d08d1c90f721ec63f83af19f521ee1d383a318e121de67e83a7074631ca435cb5f16ba2dbc1d08b7290cf20ac6098a2e90c71b2c143482b90562802430cbf719e1204643083a310220e9c60b486197fa16b463e83af19f121766a58d6f0b5a361242ccbc7176a16b45ce41ed81e207b2423c8d313fd209e4138a66908726e44c7813f135d13567889010899f133c80d84d31e8d133e26a84cf1e8914be07a893d0a5d210602d84468a5f133c297418983123f0241dc39b03b60e52415cdc313d11bb6448850d0c3a1bb43914827a16e2792410c225125920461d183a718dd203e0848e42901b32cc68683a11a951f3e6888cc30742355a376c50723a218342ea82208a1b1e2437086a90e561c8c13786ff0dea143406386ad0bce224481a86ed0ba2177430781dd1abe1f3c3978dbf1926342c5808daf074205c483f90a28f9f34b469490db1a551bb639186ff0dea143435686e105f2179c448860d1abe1cbc6498d2d1c22342a34fc04f00fd143637086a9018e383c39544b38efa110a1f0c4e50b8a14321e5c13f19790c4624f865882cb0c9c14341378aba12ba020c1370116023402084b306221f3c95f816507960f8445788bf1176244433f81b91172216431a8f7121020a3c44143e182ca1f3c188813707c2244440889550cfe3b9c4a843e18f9e10441e5837f257e0c44020869f026d0f2e0b286ed0e9e23bc2eb83ad10ba20ac47541658082009c00c85b507c20f2c0b2815087c30f843e78311026e1d3c47d867f112a23d21f0c5b5101a203c1e5c041011602340dc87cf257e0c4425983e10795203e406837f0f9e0104208813706224afc34fc69f0cfe2254045808d037221dc4bc8fc5112d203618884b3026e203440788bf10f605342ee89370b5a2592407c80d0f9e12cc09b802700321a2c33f880f02a6055c2ee88111dce49fc4994811848e1f3a407c80f11723994454480f829a218c43b8247086e3aaa406c1330f9e009c00c819702e205440a984110bbe06944108097101d1f3e18890b08d3f022c04681b910f6226c7b843118d3e0c4495f88428d3f1a7c188c31100821f3c09b808b011a06e4488814d0bba203404585dd011a06e40a688270266159c2c4883b0b5a292a34fc7cf0e9e205c3e78411101e0c44020808b0f9e178c2ee808d037205344888137101a1a7c410480d925216b44a6469f851e0104048808f0972022c18887cf011a06e434f86270cb60d6488d47cf80820594188c3110ddb12cc408431180820c44488874f075a))) (q (ReplayFast.packedGroup 6 0x214171930a80bb03d407c805c82b305e479940398cc6000c7a1800f1e8e056475d81791e66082c2508f4b1e82186401c80031e8643940078f4700463cdc03181bb01be3d1426783f10a5a1f943f187e1258e1f743e4842309760b7c16d8f350d2e3ce479d8217058e0ab2105c0031e860384239415982b2008c79b82e304ae3cfc2a4898882b33d2c26f800104bd00e604483008007008c79b80031e5e077c79f82e3001e3d1c0e98f3301f200e475d848309f208cc14c403980063cbc879800f1e8e13e40018f2f03b23cc404281bb00463cdc03181d31e6603e40ef8f3f05c61dbc3e6926924ce07847a480e101be11dc4b286d50b2a3f24231872d0cc61b42001c00f1e8e13e40118f37037600e479980f9000616747a481e303ba3cfc7988e1f05c60da4042896c8007003c7a380391e6603e427c80231e6e018c0dd820b1e7e076c79880850466000c93492671222118a001c0231e6e0b6c79d800f1e8e00e479984f901f2000c0ac4233804623d479b420b801e3d1c01c8f3309f203e40118f3705c623d40b14039801e3d1c27c80231e6e004c0e881d703aa3aec7988f491e7e03d42ce921e801f00e479d800f02b3242475d40399e96003c75d81791e66008c79b81bb05b603dc01c8477094612947a18f410cca0fbc871820b0a021eac7a487db03c2118403bc59b1e5d00e607080cd0072157c2ed91228073003c75d8f4b115e00e48d692d10cc228ea023c4731e8500e636a800f1d7646b47a592d100463cdc79a820d05f209fc0078ebb02f23ccc07b82db1e9603347a0804708f63d0c03f801f235e198c99687a30f564a143a887f30f7608cc3468309068e1c741e8837c801f3d2c0118f37001e03c479981d303a207547978f311e7e0da444c81590f06476400292250eb201dc33191de801f003c0118f37037612547a186650912438c1718f3f0072152691492d8892b12547a28089001e137e0118f370be63d2424e92d90ea64a049208feb1e7e077c0ed8f2f1e62166470f8ed6892b008c79b800f0f6a127c7a0803d04be0b7c79c86a50929097e0118f3700c606ec91e80851e6207640ed825e892b13848ab4449843e0aca007c0e1019a02e42f98f490a0213fc7a18f450806003c23b849508923d0426f82210a92156a007c0b90be63d242808f43001e1d4c96c45f380463cdc0dd81e103c63cbc1b3cee31e7d097e4568f3e841703140118f370cca140412f8f4903c2078c79783691e7d003e91b9343248203140118f370be6198c7ae932d04be3ce4105800f0eda3cbc1b48f3f03aa078c79983671e911db60dd80e101be07640f08f311e9213fc7a284030d4a0acc265837f0ed917ce05c80231e6e06ec3d48f3f0be63d240f08ee31e5d1ea60f18f490be713fc180d0e51e89008e46c8023056f03dc079805d9e6605e475d402391de06ec06f8f3d04e609ac75d8f4b1e6a017c52589610eb63d243de80231e7e0b747fc8f4500ba3cbc0e98f331f0e1ea479c82b5043a46a202ecf3d04e6008c79f82dd1d76292c3ad87bd1e9625847a4928100be09ac79a88ef268649043dc8f3303a217cc70f830100ba0adc7a191371e71008e47792410376077c0ed80391e5e387c7a1816100463b822f9c1bb03a607440ea88991e5e3cc470f8f3f074a0e840b0808502fa17cc93440398376077c0ed81e31e5e387c01c8f4891df1d4c4778a4b9e962364079918480ef4a8c03b80f5092a12247a38f410c123d0a44cc1d303a222624c4c1df03b6226644c8f2e92c3078c0eb87b91e65249e2ce846291df05cc75d48d98c423cea3dcc6210f7122668f18f308f73037c3aacf3b0d973aec79f83d305ba03c44548f35007644d415a82b71e72087489b87af055a3d0c33186a506d63d12310c26f1e790d9e2cc88068047087479c82151e6a00a401183670ce6049c46c8f4286cf00c4130859b1e850c1e33982618a264d52083c489018a02dc16b806b00820fd413086630f5e099c3658f39005a3cd416c803b1e7601cc3a987d108ba4a44797859d020e0c163b38f4884c302dc1b5803b129908c629381f3074a0f520bcc01302e709cc79e40139e6e3d2c020810500ce09847a0849100263d1c28481791e860fbc0b98f39110e0bc479f8367207e3d24797850106d246f20b9cf371e9605e47a1866500263d1c1308f4109220104082806702e6037c17b8f3f0c420da48f687ab0fb6166c7de417980263d1c251830482e73cdc10882df051214247108367207e05ca009c2611e6e3d2c020810500ce004c7a1851302f23ce416f82110462039481f81d702e707540e88f2f1e923cfc79883070b320da40b983b50d2e198c39686d284633cdc7a582eb1e7603ec36b88af04220b7c7a08f3525a2011c15b88ef0f7208c2182cf3702f23ce41088f4b04c204147ac807f1e6a4b4400f803508e2198c7ae87a30ea23cf4118827b25a509860278f4b020a01fc8d684a11e8e004c7a141798a260414033808f110e0bc479f80e5207e0b8c0eb81d11e5e3d241b48e1f02f21e0c9128f9f1279058e0e5806106d2058c934927d250a003c13041638012002c0b14295810e08444b0417384c248b44934127810e19cc7a180651e96039c06880cd019e03240b98ebb0212041449b8f471e663cec27c86d705b20adc093921a82e7083c11286731e863d2c33180e701a2) (q (ReplayFast.packedGroup 6 0x4c2c10684771e6a0e348ee425982b23aec03c80f90cc6001c01782b70a26477423b813d2615058617482ef1e763ce415b88ec82b303dc0958f2f04b205cc00180f900f204ac79781791e6606fc0b081591e8e01743318f3d04f609e479d8f351d7a0214798866f0cd248020b0c66305d209941778f3b1e6e3ce415b829480f3058475d80f702563cbc03c82599e7e0da40b9c1731e6d01e60b08ebb09ea0084013800300f201f4084800f1e8e13ec7a4416182c202e427a802f06c9058603784f501ee04ac79780210ea648dc0b08f4709f60f847a4825f1e6e0da412c8f3f1e7a25f40884161805e13d408980c302563cbc3a9924102c2477407c80030b323d2421185510c0e18342e9889108ae167c2d38a6488471d4c91b84f501f224cc12cc0f90cc603dc0958f2f0042000c1b48f5d1e7e3b2479c40f9805e03e49aa41b18a9205820afc0070f5e3ce40438faa81f304ac7978007022613d4288850b0a0a3d247a28f47039a022402e880102563cbc28885991e9103de0958f2f000e044c07b84f50a22142c2828f491e8a3d1c0e6808900ba166493e40f7805e477407b825f1e6d03de07b8ebb02be47643ac8783244a11dc003845f04b23cec05c842281ef057c3c287e908ee009c0bc84a309423ccc7a38f410c3203e40d880f71e75096623b800704b201ca22fc85304b3001412c415f82563cbc017815f038a3cc4096812f023a4d520afc12b1e5e044c0af442385d604ac797800702260084013800301ca2dc449b80e702163d1c75d8f33037e057c4b691d900021d64039849b1e950fc63108f3687df1e2c942821106d70da412c4365a5b211dc8ee431f9e8a198c87243078996175426243018042009c00180e700ba03942848f46858f437c232412b80064972094c3970565008e33686750df9001e01682d7000e099c0118f2f025204ac05d4023858e3d0c0608113004602de2cd81608047009c16b80210006008c016800704ce1af40728f4b0cc60b1c7a180c5016e1e148ec87db0eb20b84240859b08c50b867a381091d76122496c42c7800e097e017830682b3008401381092649049e49d8f448047001c16b802d04ce008c2898f430a1e3d141fa85151e9214247a38007018a044c017801b0042009c3318f4b0902117c3e99235024e0dfc8dc893b017604bc798412780461b1416b802d00060acc79c82e1079e3cfa011c00705ae0084013802d0006039401182b31e720b6479d8159024e25320acc3290d99008e01382d70042001c017801b005a46e401180bf84ce02ee3358dc8804700bc0138021003646e41bf800705ae044c0168003025615ec0978f2f09963cc47a282670cc619cc7a1839712fe4bd47a44007816e0b5c089802f00360084013802d00063cdc17182db05be3cfc79d8f3904ae3d1c05d8fb301ca24dc7998ebb017e0dfc8dc83911e62001c1568ef106463cd43db86cf0d9a00ec7a487390c2e008c2bd84cb1e8a4b5c6ef893a8047198c06280b70dfa04747a18f4b09060dac4a28f45099a2462003cf3705c63cfc05d800712a23d22003cf3705be3ce43528f450d2e0b8c79f80bf07223cc41bf82db1e76000c01382d7017624dc75d80211f663ccc0628113005e16e449d878b0f224a043ef84bd000e0fd47a190ab08ee008a05fcf3705b63cec001802705ae02ec1718f3f0042039416f8f39005a468418f83c481773cdc1718f3f05ae000c05d83cf0a1e3d142898f4307ea14547a4802104ae3d1c16f8f3905c63cfc062811306fe0e44798893b0f16499c488890c8177143c7a285131e860fd428a8f490042095c7a382df1e720b6c79d82e31e7e031406080bf01760b5c089802d0e5a1b0415682b3058e0dfc1c88f351e6208342dc893b0f161e443a387f1007617dc75d861702b1095e0018509125108ce39c86a30df90766331867310063d0a0d8c7db1e82058c7a184f91ed2256c7978595222e3d220b1c4030a1601b423b861900ba145c0018f4b095e1b5c29a84cd22ae098435f807d01c903e602e85171e8a133c27b852c81ef144c00182eb116e24da01cc2eb2529008e078807280270424283800f1e8605e4799806700063d2c02080e512123cec07b88bb05ea0bc479f8f371e7207041e986651eba1e9c94287990f7607cc87a86110daa157a007cf4b06ca100c1fd8f41001e3d1c27984cf091a28c2007c365003e042403f4003801e3aec0098477000603e47a1400f8026003c24c8f468027003c7a3805d002613ec7a480230be63aea011c0231e6e003c7a3801309f63d240f18f3f03c23cbc1b481d71e66077470f805d0c32076487d4013801e3d1c0dd80131e6600e479f81df03b6078c7978e1f1e92185c2cc81610f0a1fb43f885b322b23f2207cc0e1019a08ca01cc00f1e8e017401c80f91d76058c0098f3300463cdc03181bb05c61dbc3cc81b11e5e07847a4861703b207ca119d1dd0417007c03f41d987a6242a0d8c0231e6e003c7a3805d02c606ec171924882c7003c7a3805d00463cdc04280bb1e6207640ed81dd1e5e3cfc7a4859902c503e60078f4700ba008c79b80f9010a00040048f3103b2076c7978f3f1f9a06c207cc0131e66003c7a3805d0072008c79b81bb0be64c2c7a482e305b6185c96c87590f320f540f94013801e3d1c02e803900463cdc0dd801303a2075475d8f311e7e) (ReplayFast.packedGroup 6 0xfec7a0803d08063d1424c852f0dae3d2a05cc2b725ed02d679781cb115901e631b865e80e73cbc02082b71e7601747a3800302b22dc47a1848901e23ccc07380730a42081c7a4859d1052393c51a4073856e3cec07883e31e6500e67a58041093e3d0475d805f00da001c0018f3704ae00e47a280131e760c3c3a9923700e63cfc03c8f3323f23ce48f683690a623cba03cc2b7000e000c0e08167115901ce0018f4b008201b40098f3b056e141417b8e2101ca14dc7278f330aa601cc7a4873b203901ce0e18ff880c3072c44d8f2e80733cdc201806d1e96010424f8f411d76000c0098f3b061e1d4c91b80610a6e455c352803880c33aec7a5849f1e82000c020806d00263cec1878753246e0bc401ccf391eba198c1304013821e00e2008cf331d7600440098f3b1e7a058405c80c300d600867718f36802322dc001801105d64c8a009c0b90186000c0358f371f4e005c79f92d9206a1d641e8879903e6184401040119e663aec79d80111e6e018475d80130d963d2a030cf331d76004479b84f50006004c39d860d1d76000c727840502ea19cc7a184872241004600980b9018603140018fa71e7e40d41e880210c2210140f981750f32198c00840218e7613d4306401385ea0bdc79b8fa71e7d001e0018027004200bc0958f2f00f23d0c0308f31025a04bc00384f50a0213f427c8f491e8a3d1c2e684cb09861a8437e87372362182c79985390a860bd417582f71e6e3cec79f80131f4e3aea003c0611e6204ac797800702260084013800300e63d24093815f01ee145407280b51e8e3bfc99c8f3306da3cea05ac15f00e63d2407c8127017e3cdc03c8f4302563cbc003817d1e6606fc05a417d80f23d0c05f8f3708fe009c01080731e92386479d81791d7623d47e7415f82b2049c05f8f3702563cbc003811305ee0bc479f8f3903960da498d4159856e0bac79d412780f23d0c03bc12b00ed02fe0958f2f00f23d0c2cd80bf05ce3cec15b812b1e5e0bcc79f81cb05da3ce40438126817f0184798812f025a00b405f40f98042009c00180e700ba03942838f4680e703e479b812b1e5e073403c8f430b3a001c3108f3b1e7a0adc139826b02b23aec79a803b00e61d740af8fab0fb6198c768415984e63d2c2448eba81f303e479d82eb02b203de0308f31005e00b404380891e7203dc7a2415981f23cec175830102563cbc0e680791e861674093c0070226200207cc2b702563cbc0e680791e86167400380b591ea02d207bc50f0d4a0acc0c584ca816b0fb4870846480c301e47a1812b1e5e01840038085038a02d479b82591e7603dc15b866301f23d242ce85010ee61f6c16340f982b23cfc0138259004203dc05a812b02da383403c8f4301f213f47a281f10ced03e60ac8f3f0e76009c12c8f3b01f2008400182b7024e03940958f2f038a0214030800702264b0491a83cf06fe05f42da896e82b3096479d80b51e6e04ac797836902b1096605a8f3702563cbc0e2808500f23d0c00381130042009c00182eb0602049c072810f1e8e13e479e8b2712da3d241b4816192fa3cfa093c12b1e5e071404280791e86018400384f50a1e145428487731e8a3d247a387db024d03de0958f2f038a021403c8f4300c2001c79d82b704b21dcc3ed80f70a1e14542848f451e923d1c093c3f50b3a244422e40f79e760adc0958f2f038a001c042806104b21dcc3f892c124d602d479b80f71e7a0da479f80f902da00bc00d8021004e000c4a88f49024e3ce40b080b51e6e084403c8f4302563cbc2ce81c5000e00bc001872d0bf617e42da85b91e8a132c261869705360dfc1e283df1e66185c2708f46824f01e47a1812b1e5e000c79d80f901ee02d479b83691e7e25447a4859d004e008407282b7038a001c042806104b21dcc3f892c1246a044c01781270e5a17ec2da85b91e8a1a9426541278006318c1e786a506fe049a12cc12b1e5e02d479b80f706d23cfc79d80f902da01e47a1802f00360084013800309ea140427e80e51e923d1439d87650d4a05861e791b91da503de79d80f9016a3cdc03c8f4302563cbc01080270006056479f80f709ea13e445980e51dfe3aec4028f3281ef3cec15b80f682b303e415b80b51e6e03dc03c8f4302563cbc0108027000613d427c80e51e8e042477f8ebb1f4e3cca07cc2b7016a3cdc0958f2f038a01e47a18007022600bc00180e305ee0bc479f8f3906d20e041f780f702fa140427e85b51e923d1426586c30c1d02de1738266816b02d40168c4c816b03e47a380b505e60c040958f2f038a01e47a181130042009c00185091e9603941708753248202da07cc6211e7602d417983010cc604ac79781c5010a01e47a18061000e13e495387730f7a1f6c7a584810dae249c1848f4907a240d205ac0b51e9503de03c8f4302563cbc04281c50226001c2cd927c816b01e47a18021004e000c17a80b509ea13e40728f471dfe043c08487551e6502d617a83010cc604ac79781c5010a01e47a180071e7a09cc3a48eba80f303e449981591d7603e433180f702563cbc017836900f23cfc79e80b5039a06fc0e28f491e663cc428883df0f623ce47ae92370ea60d9203cc02f004e04ac79780f706d23cfc00380f90cc601e40ac8ebb02c2000c79e82591e760f741e28b711e8e01741e688ed1e721ec479880852442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c4be87b11e923cc430b90490f4208c44a2400980020b6c13a8f3a800f0004009810b1e760b6479c82db1e6e03140078ebb00063d0c003875300ee25da003c0210025000e00082d91e720b6c89b8f368003004c065800100060f8477f40038002003c00580130222001c7a28f3300123d0c00180390f69001e0958f2f001e13fc0034003929a003c75d800b1e76004c07380cf00064b5c3a9875b25121ef40068f391f0e00d479f400d8002002489b8f4280170004061812b1e5e004c073800f1d76043c7a384fb00163d2479b8f3d12fa0d9a005c0091e86003c75d84fb1e9219cc05f400982563cbc009800f09f214047a38eff000f00447a4400586760d7a000c12b1e5e00340398013001a011c3a9928902563cbc0e28f310012000479b800500163cec07380cf001e3aec003800300ba3ce401a894c80bb3edc0fc87b0806b083c4bd400d8012000479b800500163cec00980e7001e3aec02f923d006a00f401d80611e8100160038003010e02240428f391e8a3cc41c885c903290006004812b1e5e004c073800f1d76017c00683d100021d4c3ac805d0f323ccc0df81ed0f9202140d240018026039c0078ebb2546011c000800480bb0f7c79e400d801204ac797800d000a073481a8f48808f004c0958f2f037e3ccc010ceff01ce003c02e8eba800b008479d812b1e5e004c07380d1001e3aec02f87c924d248f46278753250a001496c932d08ee114c33180468043002479e83dd001600360438085119d002e0958f2f0026042c79981bf021e3d1c073800f1d76017c3e4875300b900260958f2f0026039c0078ebb1e7e072c01088d90026039c0078ebb02563cbc79f81cb004204ac7978f3f0396003c75d805f0026039c00487c90ea6002c7a0800d006a00ec030cf35042a004c06780cb0192003c75d800704ce198c0198d3b07f63d147a192531e9500360958f2f1e7e072c0078ebb00be004c07380092479002e0078ebb007a0032004cf3f02563cbc000800b00123cd40068753246e0dac4548f36801b004c073800f25463aea004c2f9001e089414080131e7e00247998eff010e3ce43d7800f1d76003400980e725ae1d4c3e881d88013003c75d80851e6202247a28009000204ac79781cb0026039c003800307a601c496b81970ea61d640c684ef0f7e49043cc837f1e92201c0f985f10765017624c92d8804b169c2d68d3c802700947a1801302563cbc0e58f3f038a3cc4046806d039a0c12009c0611e8e01740128f43002601a479b82db001e3aec15b80b51e8200f42478fab027a022418f40b581723ce4047805d004a3d0c036801300d23cdc16d800f1d760adc02f800307f602d493480891e8a142c80640b5804a3d0c05a91dd004a144c7a140b980c23d1c02e80251e86004c0348f3705b6003c75d82b700be021c47692690cc64a0414b8f4107f611c405ac00f1d76004c23b80b880c301740128f4300da004c0348f3705b6003c75d82b700be000c2828f4b008203941788f39010e018493488ed2502198c18786091e8101860128f4300da14140018f4b0082039417b80611e7d01ce0df8f3280bb01747a4801300d23cdc16d82b7001e3aec09580b51e7e00947a1806d1171017600980691e6e0b6c15b800f1d7604ac05a8f3f004a3d0c036800309f613fc7a38f4505ee493a012c007000601740618167004901760078ebb00260adc0348f3705b623d402e8f4a804b01cc7a3801300d23cdc16d800f1d760adc79780250cc63d2c02e92530a023d147a4801100e63d1c2e28212804b3cbc0398f47002601a479b82db001e3aec15b82f900063d2c3328489107e3f3c92992511e8a3d2400880251e7224847ae4025a3f21d043528025122a4d241a44073802601a479b82db001e3aec15b848309f223d414c406985ea01a47a3806b1e96000c020929480d301ac00980031e96010407280690a263d0c07b826680d33d2c0de866309ea003c75d849b00261b5c15b80030a2a143c35e8f491e8a4bcc3ec92670f7a1f9447b90490c223ccc10383d1248e0c2c79c82b5127d004e79d80131e95018e24c806280270fc40098041000619947a182eb1225004e79e801300e601b40078ebb1e8612240348f2f01b6001c001897d07ba3d241e68501124e25e40e6872d0fae1f342fc8611022901ce0078ebb00d63cdc03480731e7e0b8c05a40638ffa1d743f486130a6501762448298802701040078ebb0006004c1758f4701ca017424d85130a1e3d0c7a292f30fb61d744aa800f92163d2c0208067001e3d1c084800300c6141407282b705f205e4799800705ea0bc417b8f371e723cfc1e988af1e6a4444236829106d222aa031c00f1e8e04247a5804102f23ccc03380031e86018c28480e505ea0bc417b8f371e723cfc7ae92850f763e1c49e406382123d2c02080670006199479b82f52529003e0b98007000622ac16d82b71e9605e479981bf001e3d0c27c84812381003e07c80bd02f23ccc0df82db00c63d2c36b82b70082019c24b89651e92003c03e84a1024e13dc7a2876702c63cfc88a87e6824f0b6c031879e817b0b6c7a58089017a002c7a284030a16125c47b87e5250a466499640f982f2186479940f78a1e3d1428a8f4912220fd4044806500ba13d40038003043a3ce416c81c924d2499c4bc845c817f18842888f3b26aa) (ReplayFast.packedGroup 6 0x5c0b140e7802e039a3acc01712cd06f600b81bc80e3005c03841cf802e073a07bc01701ed1d5600b87c28ea7005c827400f802e003a164c01705911d4600b92c48adb005c2b64749802e42ca3a3c01723f11d1600b8d948e83005c70b46d9802e386a365c0171c41149600b8524820f005c08346a1802e41a2337c0171b3519a600b8c9c8cbf005c3b54621802e31d229bc0170a6d0e3e00b838e8c33005c8dc4617802e473a2e5c0170b95184e00b885a8c23005c443460d802e3c62305c0171f650c8e00b8322880b005c20245fb802e471a072c01701c917e600b8e4e8067005c01945f7802e467a118c8910462290a2f9c5d11b59173609f89ce8b8b169c6d145b3970e169c5c245798b4e361a2b8c2fd1305157e1d092028ab739d436c454986720e843838e810b46046c1b84539812606e2204c6c1081114d6058851b00a601e2299cd9d12d636f20aec01702b914c600b8a388a5f341c2d18d048867005c0a58c84822b1a1492c40dd86761202035c5b50985019e11f847c802f0374033801700d62244425406b80d6212c06ec8290b46169c41185d91061036e123845480cf019c41e401780ce005c06e852e802f005c3e089150a620452033c06701b610cc06ec5311035036e033889101b6198c06e86d080cf019c425443388661c8a033c70300ce3fb442240678a66019c40d45338f2e206c41b8531086e1de2036c3a11b32466a033c06d00ce12aa25ec4bd209514c60368067166914be743884a836b1bec1ae406b81ba036c036806b0e2e06d2296c4372365148621b8ee88a1b385c0e44507973e16a45c344ff8d4e0bc480c44f98de217ba27bd0710599066e04690928133066c04c44f5812e0002250c4a126dd13be04180891ed913b685e8fa303364262273d0b91f36066c848430b8e0a0c2a271c087010602247c944df883e1372266c59b0b3244fa25ec5990b3645ba25dc57b0af200ca12bc6bf04ad0ec627883b089471c0c7f6449b8a1e00ea24acea51d7216b471d448f98ba3cb20d8c59b0361123615282d08907168c53143838a1e3a821a0c38306822bda240c3bb072911ee033804b24c511b661a85a3184911965e392131779118e4f789ff0b4627c2230c2b90ffd117e39e800c88bb3344521444f810e020c7c8424f849e08ec42d44258b2a1664823442381a203840ff42238546088a201c7091cad0fd60b8836487e32fa4562817117b90fbe0ee819087db024c84e43e38bda48221f0c17125310f7e121831d0cc21b8418482d4859f08bc167424f849e19621eec37d1fa9093e2b6824f0cc10ece11d888a871b05c4977438595de04fc659438386822b621c0c235048200ca1a0c34115fa0ebc56d436d94b204fc4eb436b94ca26ac09f89e286cf2f7494c8bc886cb0e84977434187460e8457742e985d22a22195cea31b022d1218fcbc506990c5e43d888282374bbc1c2811b245a3d72187c6f50df6087c8b9412d825a064a185c7070e02330a163c98d0e2633ca0e3cd271d19043608682c68197091c06540f381e64b6204cc1c7013105f6033817c8013043c00441a986420b32074c03701d105660d481588613040c276430587823872180c24b17350bfe353851320190bee4318284838b127c3c9411b838a046a17ac4a3101d0b6e16d88f285df0bc4352844a85db0bb4243847f08f23c6a176c2ed0926122c79042eda2fe126478b42e9a25228a2171c43d21050b86195927285bf17c496742dd895e0bfc25642c78a12003a15bc67d0c523f8214dc31922850a660f987af07290a5e2868b68852b08b43c642919d1605c45a3425f812e0b1212ec2431dce11549988e3684b318dc3c38c6084af1a9c126c2f10da1092e12585a914ad092e51982318b4628d210ec4250682296a109c2a9044507ce179826683b7076c1e641f189721a620f6c629123507260e4873c83b348240e8c61507ad073e18b83e8839b0c941f541cb886a19820e4c3e71c320f920e1c06d19d906fe00e802d02a506f60a5814712cd06564d28a5f027e277207fc0ff015d06362ea84cb09e505f6082888682f31c6439e41758a06130a0b9c2a525862ecc8a54167a66233d41ca4163849a30f20b0c121031d057e0288de682b304840e8818e827b0144055407180e21dc41af412f983e31e2095c6a705a6143c27341279a4e3a9a085c2a505a50426120910e820f38f4274856d10b6493207cc3210dc103de357844e81cf31d41af40cb8ee24842062c6350ae1030e18d8280818300bc00f8150817f49fc48e40bd9c8217c473740b980ee02d6546838314c901de4ab85ad20cd01ce19083e480e310c4220858f187901a619f81470e89018621b87810b21017e1988dd908a901761b885992409011e0f1860c80770a94353403989821a9a01ac24b029e0d7a010c1d11aca34fc0908e6c8027349c397401189f6073c3e4400f85ee3ec2006c82b10ce0e9c1d78a028017076c6cf400985d60972003c6c90da2143c353400389c602ba000c00100123cdc0018f3f05ba2362001c0091e6e18840048f37001e3aec0038001018a004c0738f3b02220b640018f391e863d2c3d781070cc63d1417d86a51191002679e800105be3ce41718f3f0026032c12b8f4705b63cec0958f2f001e3aec0038f33018a030407383dd00123cd401d92d70eb21d743cc87e91e96)) (q (ReplayFast.packedGroup 6 0x422c1d2872707f106768868b7716fa2dd425c819d0b810dce00a836d0bb21164198870705ca198c36a847706e61a3c3f5834d026a04ec40f834b0ba62a641fb822713810fde5268a93150a20e453d85ed0e9a15bc8d24373802a095619383310e0e0d3482c8133026a04ec4db834b044a08a4326864b0dde158c2c8875f0dc2145c25284d705020fdc12a83730b26422a22cc6b106da174c2ec8459096f33742d38cc288b3302475f436d85ca0db425b8c1b15921ac45a789df18062f3400a8c25070e2f7c22c8be5074e074428dc54f0fc5116604b8bcd0e0e0c9c28d864d181e0a242b9839907d205b422c4573873e1cc228dcc5b10f1141e63b9203194d12de1b68def06da12dc271d27713dd12de11684b716c10db6271899109c6276c1b682e509c6277c7b589d086db138c2d185ad1856277c17280150c9a01144e88155135e276485680970ba212e41b6800089c7138c172850724ee0b9427184b70a0f2b745738aeb0ef62ac2271d097027e168c55d8cb885cb177c00a8b090d620b944f785db09c607466128be503a23062271c2e513de49dc17289ef096f0cc425b42e585ca168c2d685db162912de3f8834c85cb0b9484b90f885cb168c2d685db196d01c60388c03182a097c2d382f926b63062038c5a30b5a30a4602935b05f2097a022cf8b104500562838045002a1c7445b40458d1600543418507153900562c28015008a1c74020824709d2196c31c8b310f6a01c215dc2210d9501160228507002a092c020890b0fba091c334865b0df20942125c893047e0c743d7896905a9046638287071975005612585d9121a141c00a87850cfe23ca00ac015121a273a00ac24b0bc200541ef879e808b141c51e867b1475005612585d9121a00542e28db2802b243448488f50662092c3cf80ed12221c0c2bf834d101204cc08c8563103e49dc2e98591044a0114264840f0a36196c31d82e509c615e42d98227002a0aec7ff4015897212dc6d480150b4e15ca2bcc5791b1123d612585d9121a23d23cfc9110cf624341258dbb0bbe362c3db879e922324342838a3c921b1a0c3458507121a16a4730490d8496178448583df0fb9242e283890b0bb61a0c2488497134a293c43c89c292171a0c28389090922125c2d88b29175e21e46f249098bbe092a47bc83d059923d664685a7191523b64768c4891e736d42d38da48a0f161428341d1930a0e9c0e845078a0e1c7422e420583ba0812283c24b0bb2141a3e6c4851e1d141e2838e470f9923b608182d09133010444c45078a0e16162ec824a8a0f1f7412586350b0a16c42d4871d10fe103c6308507162a23b46ea48ef96ce21e464c47dd8b521f72476c49710f1239670983ce91b3055400048cf984a49c45ef46d99c52168c72c41cd8392143436c81cc91930e3c00248bb83f6045a45cc4230c4922de7918a40916730bc140489991320392457c09f115b1b0426148ab8246054a414c8290dc122a605f867f1c11226e19492729133171c3ef488b844a1982443c5a31861220e06780e30ab921ee80591ff0ab9219e5b480e10a2a17740ff862482c71ed40b1426184c212a2431cb77012e34ca2b6c0410c2615b432c485b8d5a0a4a012c0251a9e168c6a0485398c602a2425c9a503d62a1a422c349013920f682f82d085cb0ab417280cf189120de217865890630634415c50f09e5172e330842f0b9501ce07c810d00e520a62a6853b01c91ec63d88a6c8093146c02480b10952007c13048238a360124257481b94be168c5374805863a24b23a5c74b1509200e2d38e549003169c53744bb8976173a3ffc5090dbe154c00b83e88ffb17dc37e47f191ca08b442147d5819a1f523f6c5d90ba618123f4c439095e012c2c847e78a7e154c07247e59ace38146ad47b5829e1ed23f1cb0507a91f867ab87df8aaa1b823eeca350d1229b23edc9d30b4627523ecc31d26b51f5e53b85a314cd1f4e53b85a7151d1f362d8868915091f262fc84ae8f8704840c947bf9516169c53947bd9896169c61847b99ad6169c6a947b7897221923dac14900651ec62d18a5c818701f406147ab83fa07323d4c33b23d20dd412291f11a7e1e9e09081528f47197c3a2479f8ba636aa2f9c3af1c290b7e08d85f31b6e08c46e38d0919221c3416f8da68be7046c1188dc71a1232442ee8aff07c217ca297d26f14920dbe0ea92150401046e4f5879f02360dbc50285d307c228da1b8c7071cad0dbe630899682371e7c4f5852f14760ce41d78707023601746c9411b8b460ce41d7870706e20dbc3cb811a8f3f08c4522479984ca0f3a3c9c6bd0d7e03923b2c3bb0d5645843b291bf03ba41443e5479183d6232a3c5d05917111e166d885a71b4103763c28a3a804303740104231912208c422e47858d0a1e0e89387208f0315ac8d14779861a0c6c07243d39e0e0f4c77942318bb208c23b9d17305a11dc646f87408edf472439e476d8bd2186a3b5c26312b91d9e0df835e8ecb45b48b045cd8b9a265a010c3bb06ea008492d91b703120c941004205840a063c1a191668eb707f407240dd8ba200861dd8fc101ba0cec1ba925b236e056c1898020846308c4519419b820202ba00bc0170335143600b850c8977005c25d4381802e0e02127c017049d0bfe00b82fe8767005c1d9410d802e04320e4c0170391171e00b85c682c7) (q (ReplayFast.packedGroup 6 0x152429f88f70ac6184414e87e703c602741be83910ba6417c3ec86b1181213b48af8999133e12e44d34563848217dc0ed83810eb211a4215840d0ba61b6a2a4c31d0e3a0df46c745298cf60182187c31d047e0b54449830f25060d7a28cd24b0f5e0b32052c0a5021113de25684af08d2111a22cd0511c9a45ca205c31d0816224a219c4f72495102e3d7823f11650fde00a80110fb201da1f8c31d05aa0b4411a8db8863f007411a8e6685b320f40d442558786076e017801b0e8a185c14e818501c9073e0208524815b01040e7406190ee2222008c1db015a005402085d9002210dc083889b0d6e1ae48d9840b01ca095416c806102660c7c8f342d9802a076c2ec8011086e46cc8f385a700c227c409981e88023004416c8a850cf62a1a1b9c5a718f10b662d388010cf629b20edc0ad0022005402081db0d6e01dc2a7935b172a041c44d85c7003618042ee82dd0c4a09dc13d81d503a6005c28f8e0d0e7909561a183c3030a0e72128c57b0c06061c2e7418d8a8a072c21a878726924aac31c818c83b700443d8867b103504663818118815b09542ee801504aa0fc42f0825116b2004438e804107ee318c083801b015a10cc42c81db05b2089483583c706fa21741b98d4d07a910ce020851884a309542ee83f104aa005402084590866094428cc2470cd111661f8825516b2004491885d708b220443984459a0d6089438e84590e6a27d493b83af17c102f605e85ed1c9510ce37c833d067e184c32c43f78bc609521f8c2550bc209542ee80110a0d095600a801104aa153c3708c63064e219a1d4c32726b5095612a87d286cf339433d8cea84ab005400880772462010412a85ef020e13a421b80610df246cc33085d30242089466b84330752443493b83f106cd0ea64f483a907ed10ce63189350a7e073e3698cf501be073a12ac01100ee095446984330cf644342e987e48867289c1d3884b07ad0956008801500ee177c12a867b149a2a4c3db85d314f50956469825510063a3a12ac4330bbe277412a89a48a0f02fc33d874a89af062c2d5446d80a6214a22cc5ad1bfd10ce524837524de07541d2807d04010e96193828721a20a120e7c201039d004600885e107490fe621c842b0c410e9600885dd00ed0b66619927721f9076e66e85ad196507461ad836102961882038c4330c420d72012c3271a860fac0ea86b5079d0046358801503b6153c35a8071004a00440e88afd157e2bbc5a18f8d0fc62bdc1cf90310bb20b620e8c01503b6153c038871d074a07420edc02503b62cb42d38b1e83b7076c38e8025017211644c943f786820f5c399861515ca2adc595838715e5076e0388995004b00940ed85d90fad076e01281db002a153c38e83a58fc60e9c2ec846283b7009403881d18e3a17645d840258e3a00440e8833b004a02e43e985df08b20e941cf839702da27d420981a591aa27b2012c07103a227a401287d3034a0e7c1fc9204834b177c008833b00e20e541cb816d034a04cc00286b5089506960d081a510c6169c86e41d180e207440ed83f708b2434c00683d688b326141fcc5d312bd0fde0e88071075300341d2d20313e9076e0e8807103b6198c1b683732406388c2a48d1886e70e8440685ad1a310db6383910883b71c7c0ed92030e6233720edc811101a16b466e41d180e200944f4800d03a248142e98c0883a3340c6438b81112e35fa07dc33b23ae03ec0ed91f081f70cec8eb844b072901c6008801500821ac4524837524de0c9c0ea8071046e091407d85d90bee0804067807d03a10b9606f82ad044d0b66813844b04530cf43b34227877240c20e8c3cf050a0cec05d4135803e02a207dca4924de075435a87a9079d01c613f91d70f31004600a813522021ac443f840f1dce089423b86630daa192434787f7044e00440388ad701f6443456240fb80821ac456b8aaf13be21fc216843b1dce1acc17086b508961e8c1c38ac280e3005409a8e6522021ac443f840f1dce089423b86630daa192434787f7044e004407d81d126b60be4038846d161a2d320e8c6b11cca43dc0e840fb808204d4113801510fe10b421d86b31dce0b8435a844b0f463994358910110fe103c773822508ee198c36a86490d1e1fdc008832726b643dc467401197962b0445188a116962f6c04b870109ba097c60780fb05b23afc0088730844f005409a8ee7044a3994113927715be168c57042278452005423b86630daa04d4324868f0fd63b9c112887f081e1ac48808e6524ee089400a822726b60be48448b6104be3252113d08916c232544668cb3194e089c63b850704be303c28c85290752407a114c1351dce089400a887f081e440473283270dc24d6c28b8229134249dc2d68ade845349dc47785ad044f2d8443c8c94826b04d41b6819d8bb2479a09dcbd30b4e2f3a086c3e50dc204341f54135826a0db42ec894f026a0db42ec89a1027641642d38ab2827704d41b682e515ba2bac2e985d915c62b944a98ae0826b1ac422c836d05ca0dcc19886630daa005423b819d0d1e1fe43f5834d026a04ec1a585d30bb208a4106822720a62de41d38bb884530cc4383881f07ee3ab44ba8df51cfa1d0c25c86310d31067682c89b720b20cc4383834d026604d409d834b0ba608a4326864b0dde158c2ec875f033a2e045da8bc1175a169c90184b90ade) (ReplayFast.packedGroup 6 0x12ac253807d04da220c09441c7838e18362f087890171071e01283ad046e09141ba81c70f3e13ae5fc80b8880f1e7c05c43b987723f0213fc4eb088d02f605e8e830bd2398a0f9c0bd1d39071e0128277075a0d5c122879b005e054c276842b0f1205962558469080e3002094c02f0eb21f8c33b8509097e1572012c37523ae0d6c19e8129064e49bc13f81f30d620092094c37506c20d6c37a83ad02521e6c03e81650c1a14341f581b31021049e6938127038e17a4735460d86ea1edc2f0860c8f6f0dd40b291d706dd05960b285e106ea18361ad86f50e4a02e20b2c37506b60cf418983610dea1be41d6812908f61e6c03d807d0df6147c1fc816503920efc28684670d82174c4a1840c82cb0dd41d6879b02520d6c1b083190dea1be419e847b02ca475c18981d18556001a0b2c469101904a61ba816506ea0a1c3cd8375075a0c4c09481d1092211a425584ad085214248054129864a0c4c1ba835b0dea0eb4248860d06ea0a0c18984910f3604a43678673095504a61ba831309220d6c19e833f0df21bec1d6879b0aea0fe423484a9081a04a428484bf2015135655589fd24e2284a248c35b05060cf413342e585ca127424884971e35133e7ad8f650f6d126626784d5201d0b96172849309163caa172cf1d0932460a113cdc51b22149c6db421f85ca087c49c822702c10b9619d8cd705ca05823d1cf810d4d1a4e0fb83ea80e701cc349479b8f3617643d1481f94ea2a042fa8aac90374aac94d47a397f211763d1845c902347841f5479f8c421e7a3d1ccd10f4506d60da8590901b09c446e480385e20aaa1bbc37707d5200602c88aa8fff188c95d4073851601ca3fec02f003e054a3f8c51f06c11fae19d800519ae01643d347e5819e037c10047e38c7e43bc20644498156033c22442f785ee23923eec28503e60f921b7c3eb06de0f923dbcf5b1ea51e8e54685a514e91e7e3da835c8f372fe4180479981c649ea3c2c2eb0d991b3e36783608ef716a453644fba55a2a3a01bc03700c713ec0314771844a194208cc1190e411dae00883c8826b04d42794767873620ec0b0475f8862188204ed1d3013909f613e824a8ea31f9c370427d87be01a62088069049d01267c5804882c7089416682d50f5e09f2076c41101da08ec330844102c51d2e4d1913b1449076e01381da82371c7408d474587761dc2163c705058d1d0e31c883689df0214277405d8e160172350cfd710e903d68e586a080c703d403142c981160b22182c0df06091cd68e587508e4f206c54f4703a3961d12367c0590a3d1b2e02c84aa8d33281c2d18a088d1f028c8314677881a1bcc33b466990763112159c2d505a60c34159463b880218c602c84468c2b107420d8a468b571c642d5460d8d8a1432082c201020a02ec14246038e3a171688384628b571d643fe45858e3a33442bfc5d9060115de88389f08aeb1ed41c7836087271c648188fc1072605e21e0c3c307821832296c71d0a5a118a298c3c31abe05e2296c011220d13b61ba86fb0aee15d429844db802210ce39087050e0e27c21f8c30b0e41052e00887208197032c2c240159a3e19ec68d401187e2004421985d9002215fc1f840118296005473280108297052c03b40118296004427685e107e219fc0a580be80230054008814b0a5a22a20a5c14b0bba136a0a5c5d9048e3b9c1f8867f1035032e32292110196052c2d542cb85961e6a2c2c6452422032c0df833f0c2507361ba81cc87e316142ec83f08b830f8453f45b398aa2a520e6c7190d8a07322d5c42d0c41136e27684db0b2717643ed45738ae619fc59744db89da176426d4241848217da26dc4db0b2619fc2d58cab032a07a22d5c67f13f2425c4d245938022298c00884db0b262a745818aa28b2700444fe44db89b615be4cd85a31339136e00a84db2202391c06280b102aa164c2b789ee8b2704fc00081e9034916160088482818b092406244db89b615fe34287b08907120c53944eda3ce01dc1f8867f002a16142bf85df086e420c27645858afe005473280768aff10cc1f8456393ea16b42b1457b845e3c7a2bcce930cf63a622b9cb3b0cf62cca276c5d309da2ba466a8c9b16d6339c66484b91d6115be82a8ee68ac7169c651454999c219ec67444ed8662222c1a544db8022136c2768519910e3082276c4ed1626168c58e44eda12e298a26dccaf08b3168c65f44338d0a0fde53685a715090fc600887be863f33642d38cbe85b338942d18e5484ab2a644fb83a714490906150876a846b32bc3428ca88253142436740ad9c121a143a5401187ee178400883f7025202b42ef840a839f4d5426d40ad80220c74370801500221f6409483f70a8a154c29f82350bc20c7402080ad05b20c7c3a08459039d08d61fb85e107ee004438e801502520c742a285190482010411a85f70aa614fc47b933122e6073c12a8381085605442c843918e36048a187c3c704060792094c3f70bbe004418e86e100220fdc00a855302520c3c1c885e1063a0b6418f8db887230fdc2f08129002200542a9871d0722417c1f84391863a10ca094c0150a7e154c008831d07ee01041c885e105b2197c35a831f0ffe158c09482d50df602ac02a813d0b210e4600880150aa60c741fb8391047e0cec01a82d500ce02aa1c8c3f70bc21c74020801507ee00442a9831d063e)))) (q (q (ReplayFast.packedGroup 6 0xee41ae81650e9e0a120b2c7b50bee10ac0b240f182ba1aa4600403d801e080c0108245048e08fc11b81cd007a01f413680f106ba05241db874f0f6a17dc2ef842b0ba601c406f80e10e5603ec2ae815d094e1bf4234871a876f003c0108245046e0f1c1db85f70082454483c8816876f003c1e381cd004208fc1238203007a09b4078835d04ee01f49498237026e02340209151068221ac83c84e711f60bf4475413782921d5c1e382030ba6181439582010f8607941db40f1844a0cec1ab83c7036a103c1fc80410caa1a8201ec021046e073400783b906ba052401e874f0f6a177c21585d300e203340708136807b052410183c7050a1ed421585d30f861d5c302800d181245ac85090c51e26412c86980f1007a48143d043b986760d5c14283f903690ede3da86430f2630021d6ca8d03d628b2010c5d900410dd61ba9150871b1a143df437588662182142c5d305090dbe19d8d3f0f4e11ba0e6c72b039a0c02192d147099d07362ec81cc8627136c17942f7890e45c2142c815106a215440b85f3105d080626d8a1513fe0ce426d800d138e28548158aa4839b1cac22e41c98ba601c2065c0df019a0cb2038c18f08dd00964258a268043003c8eb85d3078e00343028c09229d003e01285dd004a176c012800f06ea0eb40e687ab0f360a1410080710bfe14f40e48247047e008412280cb0bb218841ae85d10266165c31281e705e615bc5d4920b0d310bce5528a81142a2a5c5299023138d08060078375075a00943d581cd0392091c12280cb071e1764310835d05e61ce4360820085e7143445586c123f50726065800f06ea0eb401281cd06c247a437a86f9067a072423d83bd0921032e00783750f360eb401287ab050a07342cb802f003e17640a980cb02de0d7437d86f50df217440e4850d06260ef41df84671286103421482f300222aa493c872685e72e3c17b8a65152e0bcc55242f794c2120c2e187b085e748e452940718e821e141f24025875a003c2cb8375004a08dc1228071080d0a166a186b70e8101c60078597038e00bc1ba800f00e21bd41ae8719004a09141d6879b05ee054c1d2842b0bbe12bc1c684aa80e3003c1ba802505e608dc1228247075a1e6c0e483bd077e0dbc019879f00e2188417b835d115604948fd83b70a6e12b423580230e820c9414243b790ae13dc25587e7071b141443d436f86de003c2cb81c686df0dbc27543778b2e02e21b7c3750f36003c1d6802505e60bdc0e483bd09da10ac1b7835d0bbe174c37c838d06ee20441d286cc86ef0c94286846706ed0e36234837789521b6c206436f8f3610ac1ab805709550c4e360850c85ef01f413b88110e820f92179c00f06ea0bcc37a835d05ee1ce43ca42f7801e165c05c8025001e0dd4179879b075a04342ef87190e720f9c1f291e104ee402c16e42f3801e165c05c8375075a009411b82450f361e7c276842b0c861bf41ab859082eb2634398410d864e0432082cdfd181e2d22007c00f0f360c9c9ad8104801f0dd4082879b001e19141b0835d1a7e0eb412286f50bb21884392817505ee177417942f788d2237417b826907c905d61ba800f020a0d841228d3f06ba17743cd86f50e4a19141d685d90c4205d4179c5d106260bcc1f2820104ee119c29e84ac862708941b742f3873e06ca100c7ab07ca47ac18981f701c905d63d5846911ba1e4c1348692801f04142ee810504020eb42ec8245048e08fc11283750f561e6c0a9881b02ea09dc1f283eb0e560e7c0ea800f076e197c2ed85f90ba2215c253851108d60dbc1798464801f04141ba820102ea09dc1f283eb0f560eb43cc800e854f263439941758402091c08283ad0bb20d5c11f81750f52176c3cd824502a604841cd82a7077217e442b84af0f350bce4d5881f22d2294a0bac201048a041411b85d902a6048411f837506ae05d41f283eb2342075476982f305090dbe39384830f1a1ec20bac201048a04141d685d902a600bc1ba82470f360c4c7cc8175005e0dbc0fb85f9095e176c223436f87ce1e6498e417586ea04143cd8313075a1eac17d81f707ce078c2e8817485f703942fc846b095905d6189810506ea0f9c31287990bb605d428e4201820a1e6c8f486f50df217642ee88ab00f60bec18c820085f70dd414342018f3647a437c8105067a0dd48eb85d90dea1774455807b003e20041898d5104021e642e885db09861472100c31325ca0f9c0fb87c8836726ac54089ff071a2852082c375020a0d7469f86f50e4a06cc0e3852e836706cc1ba81051a7e1e643cd8025047e0d7447f82450c4208dc8d0931d0f321be437a84692432237435f812904da0f3c3d180cd07fa476a0e3c5e10171070e13b82dc83670dd4082879b06ba1bd43928025047e23fc12286210df60f940d981c30b2202e20d9c277095610ac05c4129897e1a9a082c375025216dc0d983750252350c2db81d5064e009411f88ff06ae091411b879b020a1bcc37b85f71155041610087e5020a01f417d412986ea04a40e381b307d5087e3c68a96825304a410f802506ae071c1228153024202e4012823706ea0ddc1f2836f0fba47840be839a843f04a41ba8729017104a60e383ad004a0d5c11b823f06ea13b40a4857502521e242e9871b06de1bf4321821e825305241d68025046e0dd42ba879b08d210ac27682450bbe) (ReplayFast.packedGroup 6 0x136c54b8133017207cc140877902be0e7c0c48e270ec2176c111917d14c907ce03d807d05ea054c07281db1abe4754312415f801e00841bc80a1047e0a0417c80ca825b0e6c41d87a70ef2039a082c74b19c63abc2dd8d74814300841bc80090142136c21440a1804202841a98009001e119c07ec44b0cd10286007802106f20024050820081cf01ec14040a180122d640078009067600f4002848b01420524059ce1303910286002833b001e06fc3f58cd70f4e01ec25780b3050100f6132893f0cd1002601080090bc20de408740098012122c007803d047e12d418d835f078e0cfc35e80fd07f2177c2ec87570ba61fb4101812d03ca1de416a92b5045e0a7c0728103014212a423480e681fb00f411f848b0042041413782730ce603f416a4105804200f411f800906be0cfc2458379067a003c18d84b511ba11a4019807b05020be418b80cb87aa2ec201ec00f00420de401e800d04c6106a01ec48b001200f42ef863d001e00841bc874f067600141128237048a09e42fb85d90dfa1bfc35f811d0cd20a242e984ab081e032c093872f0209032e3df8f2907ed00f6007803d00420de400680ca807b003c01083790012001413c833b048a1d3c01e80b9044a122c27b85510f2620ec1448b8f1762464c27f4009801200841bc814d021f177405c40098916002408785df02be0bd425285d903e5057e245802106b20d5408783790bbe057c007800d0ba60f1c10985d904062a3430290c284271764109426386161cc43908a990d0a1352109c7bf07ee223c3e9415f82921d3c109832d0bb211fc23481f2821f0084004827b091601ec1aa835906f2003c0df87a7007a08bc16a86bf021e0f1c1558317171e2ec47be83b922260bf4554410f872e0e7c065c3b9083503263988aac807b00841bc80238bb602e2004c02106aa0d6431e848b001e032c01185df007a10ac2c686fd001212d408787b4807b12ac234846b0bb2402c2ae82810192098c3da402381961ff4011805904fd008e065800f00420de42458023007a057c28b8359058e0b4c14484631762466c34c8a14858f0c5c1ba403d8c7a150c2ea8547096a00f425584e105fd032e065858f08f507363df83f70d0a10ca065c00f004600841ac863d06f21ff423d8059088e1754065812b0512118c5d8919b0d320b1a065c0230ffa0164223863d037e13940e6402380420d541ac848b0e9e008c02c8213065a1ff413f80ca865b10ac3da42138c7a084a065c02300b20c6c24587fd088e175406584ac8047122c255848b065a00841aa831b0e9e0d641bc800f08d211ec28b80b30502099401185d90bf2470c0c4839f06eb14345c78bb106ea14463d88685090514365c78bb1233a13fe2418aa888f712bc24540cb80420d541ac800f2386008c14080cb08f50cb618d802106aa0d642458379001e12bc059828104c612ac3a784690f6a02e2111cc9f1a720e9c6fe410f8c7a098c11140b3821e02cc446832c89db440c6be44eb81c61064874448b89161764273421384c6084a18dc33b0e9e08fc49682a5063620ec3c944e780420de418040098ce2002414042c794ea0b1c5568a15145a207c62144bf95523c2c51643ad875a26aa248c1eb1519122e010837908b911fe3a787b5119111ee0b0846e88833d6413b87de87cb11043af4227844e46445544021804217741f24479954a294c54b8f6b14c90ede1db89ff155a0e9c516446781c640842f54429954a285454b8ec1138d106e0ba8aac862f0c5c430441981c644aa206c6790ab5101e123807887d7033c06886d087cf18fc33b41f3894e14240f943e58042178439580b8825f04bc3e741f38aba01f4255412f825e0ebc60f8cf6817b02f40f943bf8e621cbc7138bf10bda443466d436f91c20dbc8c1847f23010dbe2458479231106ce95c82cc81e303c40d98e2a86b72cec68f8e7f07c233a2141d2751c71073e5908588816f0a1c05b8282839b200c35341b3883210746f940f1883610746e94021801e073401080f10e5606cc19d91d71a7e056c11282450f4e0dbc1cb839b01c20e7c14481cf06b62aa44e3919314590d6e007872b0676056c5c78bb11e16120a082c105178d073e19d815b23ae091469f87a723e21ff40a982470a9e176c3548857039d06ce078872b0042003c0d9823f02de1fc4028835b05a60a245d8846323361a621dec247196906ce07881b306b728544ff8aad13560f842e88a80836700840e680f10366153c26d86a90dc2176c2e886ad0e36070c1b0835b0ffa470c37c84c309fd0b9e13b84ae8367003c01082e7044a091c00683b91552271c51689ab03660bf412f85d514a50ee624187b1111e1f5a1dbd1e5153d0dd67858aa8862f2ec423183a70fad0b9e0078021039a1b3c3f8807b003208a407882870506032c17382670bf219cc25440f18e5603c2183c5cf0a1e0c1a187ce31172e464c6a241b58e161c343848cba82cb141c39041378cf22aa207dc6850b6503c601080b8807b1da43e18605061d00862ec8021048a08fc11b81cd001e00f4395816504ee06d41ae8149026e1d3c2fb85d300e2037c07880fa826f0734010803d001e08dc11f82450e56059413b81b506ba01f409b8041062d04de2fb8136862f0f1c1ba42b9958e2a82142d12522720ae47d6426d862e14a443041b586ae06d425286e082cb)) (q (ReplayFast.packedGroup 6 0xc0a082c2230512028418140ed80120354205803502fa0d5411f800f082208ec84080ed23661bc402c81b7189a07cc3d381590186152c1cb83c30bf203942ff8624806b05f406a823f06f2004c007884f020a117405a8355081608fc004803503660a8c3d786c1065a030c09e855d05aa09ec257410582be17640828bb0848309ec6174213a2e602820f9d17301423134140830d234e0f1407086cc82fb0de406a823f000a004c00781f281ab002406a824104ce0d641aa825102fa08a43fe86310d56335c3d3804b060608c4192821282fb003c133813300260de413141598ece108c0ac83970c1605f41404267848203541bc80130012094400282250d5611e419d800523e205b41bc80130ba6294c53a8a810f022a92128c01306f2090406a800f001209442e8820084a31aac1894199833212244094241801203541bc8013048e115432d86610c4e18e435c824100b2163c72881530d6e226c01384c501ca09445298aa503e22a02120c2470cb61be41af40d586f2004c06a80b301aa099c0df876906aa0d641bc80130482003c22a8aa9138e27fc5168a53153e29d45328aa51356073417e862d0aca202404b829907aa4b7c1b18f5084cf0de400980d504ce02ce5548a53153e29940598a9684cf0de4009800f048e115400281cc81ab003c1bc801301aa099609982638bb206b651689c714a626ac3c88a8c81ab176406a800f06f2004c12081ad15520de40099279153d06b610181ad1bf62f0c5a2832b012e3dea120cab903364a4c05780b10502033c00e826681ab091c22a8661000a48bc37a83e501aa237c8d34223952e118c39387110c5225047428d230ec22312109c7fd1ca211c41764201945a2a344d58165240507ce50a80fd1459073650a89c713fe28b47c68aa4834f12440d341c99e16271a0d6ca2d138e4acc8ce41898862101a0bac6c3055505a67858165942a0e844ff41618bbe02e20afd2bd00a2042a0aec1b30d4e007c45640138026091c093c45509b504462008168821f09dc35686df05b9039e670867f19bd004e26d801300d31aac004401382ba004a00ac6850029004e26d80090d561ec4241871d0d0a1712004c10f01ce091c0048455112a004c034824a821f003c01083790026039c12384550401039e00780e700260032082ca1501fb49844ff40e781ce03f40108379155903f6010837901ce456c4ff40e78012136c35480e714020ae454c40e78012136c35492310e6103268cd89fe80f727fc8cd8a1480e3174c05c40138012004c038827d00e2008419d837900f6177403380b880f701c4004801300f6102a05dcd7d168241d474f407b8bbe01c411f800500120c7416a8051039a057c009802106f21ff40a98647072101c603885e100e217740108379017101c6009800f00f6036c038407b8676059c07180e109d603f401681c9045101c619d8009001e1abc33486a300f6003c19d86690552004c3a7802106f201c40028245021d01ee004801300420de400784e700f60014112827526b602ec0648a65153e039c0828629083e194a064d23102c902ee010800909ce01ec0028275269101ee00484e7002600843fe807b0bb64d6c2a7827b0c62098203dc0210ffa139c1bc800f06760024357866905521ab4009874f040602ec0649179155a2a7c3848731077e0e7c0c4873501ee1f9c2e3807b0221032601083790176003c00484e706761abc33486a30d4a15143708e0b09e6016440087a70dfe0e5c1cf80c88177004c05d40718026003c01083790ba601c2073c2231bd62c1c9018d388177158c2839106807b335c0ef81608027008419d800906f205d426d8013007a08fc18e85dd0bae001416a81ad072e049c1cf82a7155900f6009817516b1004e004802106f20cec3a78013007a08fc18e87d9000a0b5402880b9048202ec14085df045d00f60098009112a05d419d802106f2003c01e86b50d6619a4225828901ce177c2ec84db03e6174c26d8127155a263426d8aad0e6613b411186331c4d07ce74a8ce31d5e35d459c8e5a81cf001419d874f0452335c0ef87a70b8e039a009c00906761d3c009823f063a0b54002893100a20a0433880bb0cd609044554013801e0cec00486b50cd205d422582ad04521764007833b02ea00f400486b50cd20ab4018902f0042112c11490b50dfe136c1bc8aad0ba6136c00941df81be0ab441d41758d520022034c247039601a48419081047610ec37b86f1056611240d9400980420de40ef84db155a07cc0ef84db00420de4004817509b62a7a0e6c2a1039907ce007802103be136c1bc8a2c8013225400441df81b600220e6c23f0676003c334830d059905d676d89fe82bf0cec007823f054a24b418686688013003c010800906f20edc0af815d8bb20732038c33b0e9e05240a7807102ba20ec154810e82bf003c010800906f20edc918872101f616cc33f82d8825b1ecc23781df072d043e2fb8c008167107c86440a184f60b3a004c00f00420de400484db0142218420d40a1814208fc0108379067602cc23e810e8167028411f833b001e00240968873016504b601080a1047e001419d800906f2122c09684db155a05d41cf83970f4e01ec365412d814208fc0028021025a09bc33a866d1156014416a412d8012122c2358021014208fc3a7833b000a04b414e800f06f2) (q (ReplayFast.packedGroup 6 0x36a06ac14f000a479a056c14f024e0fdc0b480110cf61a1405680d502be049c0bc86a9035d05e633d836702df41645df415f829e05a4342801102be1efa056c14f02d2004434280ad02de1aa43df416f8cf605ba0bacc5119d241645dd416f829e174c5438e0514f905a61e4814f0fa5057e354815281ab001463286a918bd02b60a7812702be02b406a415f829e049c0b480d581aa057a0b4c0110d52141a0afc0050fb5056e11680971efd053e2ec814f024e14440ad415d8d0a27820adc5d90c05056690e872082a70c64853857b0599053e093814f020b0c9c3708541008215549ad871d020a197c16f85d9251d041619380110dc215043578104829f053c35883f0820b109c08283e8829f0c9c9ad8b99024e08c42d4814d93e229b45638a6e8253190c094414989f21c8a080c1010591051e15291fd1fed04f615292bd0036007c2e9813d0df245142fe413d8076126c261412b868a247a092c19b1f161b8208ecdd70b4e3792088c63710b61a9a082c1f70eb503c621d842d0cdd036e8838b6681ab441c1e483851e9903361dd8637236e07bc1f440cb82e230fa061c2a5025502ee95e80550215028622a801080fb033411e407182ea0ac2034d2bf00ad019e54084b914a5015e36186c101c90146147869a807b014c1654035851212c404f40238d76136a010ca0d0b4e2822007cee9002100261788f80800b00242cb800f0bae008c01080090e320cec002874f001e06f437e8147029a04442be8057006a056c2ee8b311fa212aa01ac0a116b2008a007c00f00271744038400f801e02e4011833b000a1d9c00781bf0042002438c87fd23861bf431e803d053a08fc31a874f0d8a176c298863b01ca0c042fc80c300fa19b4254400f8042008c3a7833b001200140a781490b56162c32040058042002438c802306761d3c69f8005046e08fc35d826b23e2003c0c0838f0eaa015c48f83e6801f004c01180050042002411f800f0d620e4c1cf8aa9039228b2011c02111d2002401a85d7017601a40118013001e019c11f816f0a3e014416a89ab145a2a340b282f907b1019e007801300cd02ee2e98035801201a405c80210d621784007801300d2028401a80cb15f6355405d8d008197008c0b7813302b60cf411f801300d20acc04981a7135502ee6b68e9b1ac5028635d802080d3176c01080090046004c034823f02b605bc723832f02661aec05085d1186e2a5c552862b14ca2c840e786ef08c6107c3898ddc8143008403485d90026008c004800f02de08fc36287f1109e014416a82f90ef218040bc839f0195008e05080b90bc2008a050c5dd0047003c0098023040101a6009800f0012019e03380208047176c00780210012008c1a9833d0026019c35d82130bb20c0403484af0956154405086010d8e213c17d40a182f20e7c33988b305f20f5451640698026008c03480210012003c03386bb067a0d4c10985d9060245cc05083090cae0a3413788dc814313dc02a82b280d3003c01080131c8e036c0e64023801e004c0118200806b00d4554402380260024010800f004608fc03340238bb6174400780130042002401180670d761c641af85d9037e45cc05087fd0c76470c180811d0955019e35d81cc80473b9c010d2c900460084082802101e2002401185d50bbe178c19d806701aa0cec3a78d3f000a08dc13a81df0d7220a2033c0090d56008e078833b004202ec0348067004501a607880bb00d22d6205dc013001e28b4034813d0042176c00780f1047e0014099833b00264994144812507ae0e7c1cb816d017606849158b3c80d301a42f1802080d303c419d802100d204f411f810b0bfa001405387a6827b00842ed800f0026271c4d58a2d155215c45464125909648ac17440f18042178c0784105a542092a078c00f0042176c009820081db0be471740698bbe008201ac9c702d228b2010c035004201a4076837680d3177403440ed8bc201a601a8021006a46ec07685d1001e004c01a80690676056c69f8133035903b607680352376004c09280f10bca0414034833b006a34fc3b3828923ae08dc0ad803d048a089400787a7072e0e7c09e810f821e4d6a09ecbb108ca464c554412581e201a401a91d7046e0cec0ad8d3f007a09143b387a702a60e5c0928232820b0c04078c013006a01a419d815b001e099469f40ed806a0082034c03500d20082059c0f10a6501ee35386c31f0101a62cb806900e21744034c07b00d200d48dd801301d901ee01a91bb0026176403d8069006a02cc0df82f3047e04143f840b3802601ec034803502de0bca03dc035077901a6059803500d20d5c19e833f00f6056205ac8af07fa027a034c035016a46ec03440b5806a0d8203dc5d3006a46ec05986f9016a0d5c09e815d0512003c009807b145904f609e80b5802602cc19e803502de1aac0ba815f06c2089405a415f831222ba0acc153020b012c05b40b3820a036c01a86ab002646ec0594105806a46ec082803502b604f6007801304c9041601a835c80d3091c112801300d202d206ac1bf007902d6554821f153d00d61bc80b5038e00d205ac5dd006b004c1bc80d5016a174c01a40d58ba200d61bc8013006a0354076ca5314ea2a0454689531549035601a817d06aa035411f8379002603b42ec82290ffa0c0431881050532030c09e82d504f6) (ReplayFast.packedGroup 6 0x4a406540a78146136c08d80a70d76192407d40a78236029c08580a3021e1a1426d805d02b204ec31e81690baa05bc0ba829106c905d634285c082df1a141b68d2482d333fc6c183e1075e358401c828923ed04ee08d80a300ba175409d411b89b61aa4087805d01461a24324811b09b61aac0ac80a7021619ec38e826d02d217542ed816f02ea0fd474141758cf60f840ec8e6e82df348468983711a2d05a633d85df1a8a2b442d68b7b0fb235a2085c0a30cf61a14085814e82b3029c051810b0e0e1a1408784db00ba0d040ac8b470baa2c8c8968b1c82b319ec35485df161e168c58c41538d761522085c68513fa0174342867b0d12192408d810b0cf6136c35485df19562b442d68b6b0fb23352085c4db15da1aa457440a7814619ec342810f09b60174085814f02a61aac053415380ba043c05186850cf6053c2ea815317e62f8c6328c3f074244c4618415389b619242ea867b0bb61aa438e826d18be30ec1f18c46829f136c5ec86a917ad042e26d8ad30d522b3a065c3430701029e5f98be30baa032c1b240a3a20e053a02bc2a50216029c05181290116186441d8056829f0fc40ac814f00ba136c2ef8f4d027e1c8435d9244829f01747a681750b0e177c56f4101854a24b408581290116029c30c870308320402011c32f044a008a08ec2a50cd104661548702821f001402e810f0232176c00886890c92010408e838c82771a1433d835b1d69047619080f9269214ec2a686af0236197c15280f48233046402e85df021e1a14704811d0e3a2fd45c1905918390476584805c821f043c08c87210e0e158a08cc5db00b9043e2ef805d8c920172082c2a50d7e19a202ec00500b902b6017818e80bb02b4082805d0d0a043c056810500ba19ec09d811c821f37a42d38dda820b02b402e868502de0462056c105015a043c00a82250ca21a140af813b8d52136a087c015044a1e5c93b8188815b005411280ad020a19443448797021e089409d865107a205f209dc6510d0a1e5c0a7410f89b61aa426d8015044a043c93b8c8e820b02b41e8805d020a04ec0d04105815a0f4402e8797020a05f45c9410589b61aa426d8bd706da05a2056c05d002a02b408281a7044a49dc0a941a7844a19ec0d380110d5205f20d3d2771901053e93b8ce8820b02b402e8685002a0894082814f02bf49dc18f414f80221aa438e9277108d041602e8685015a041400a822524ee27f2056c05d0cf61a1400880ad17e61aa45f740ad80ba02b433d868500221ef435489dc815b0174082815c80bb1dc400ac005029e02b40af81a7024e005443784db0e42169c669833100ba3a5c3558e930cfe1aec747415f824e005405684db029e392458b8cb903d616ec72e920307b60e8417c8d0f125a1aac5d087631cb1053e00a8127029e057c0d381ad0b4606bc0d98a990bb2136c36c867f0d7638920d9c127002a057c43781af220e136c00a812719ca1c8435d80e6835f049c00a84db02be1aac54c41ad824e005465c8331211a176470141a782be049c00a84db17aa316435591070d7631420afc127002a02b488689f6829f049c00a80ad159a00540938ae706622c5c26d805d166e441c0a786bb0ae5053e3558b3680bb0e9c02e40ad815a049c00a8a2481b312c414486a6804711446cb892c802b053c00a815f0d0a294200ac023029e001426d812702be1a140d081a7035a06bc06c90590366271409e81eb0b761a1490183a1002a1aec69241b38d0a2af409e926115e9036605684db024e1a140d081af0e0e1c7406c81b3212e125435d8282836716b458941af8d0a049c2bc836d0d763a920d6c68513f9069e05686850f71068634287bc82bf441c01183c909b612dc3cb81a10d76057a0d0c6bb19a9053e0a7867b015a136c0118127027606840d381ad034e19ec26d90590d561aa426d871d1d3a2cfc5df9203100a09b20d6c0ad0d521aac6bd41a783d249dc3258ff30b06443482c87070cf6136c354872d09b61c746a28d6916f6174c4028d5d04da395a0d0c023029e136c354867b031333540afc5a71975054e1b98c7c827719ec002813b02a6057c3588c470b4e30b20afc0051b99054e1b68beb0b4e2f9a0a7c0230792441c26d86ab096d008e0a7815f00461a1408cc1190bb2374208cc5a31bb5008e0af811900460f240a9415f823200140af8127015a05f62ec8685122e136c28c80d902fa1aec71d417d9352425c22c40d98d0a03646a4910d0469036620f8cbd0796160c57680d902f3192c93b415f8bb2057c0bac7210dc6193a0afc41f0e421c143838ca282330014093871d02321a142a48c510ae6425c2ec8282829f057c0a7416f8d1219ec26d86a9000a303464d8d8d0fb241644db415f89b61aa40af867b09b605a40ba88050d5605bc675417582be1a2433d80ad09b6049c38e82df0d564d6c6bd8061240d05a600286ab18bd057e26d86a90d1219ec05684db02be20140b481750a9e4d6c17c87010e5e179c31281e707b6289a0bac6890cf61e2c6474169800a2fbc5eb8bfb074e146a0afc72d0cf601848ac4153a20e32820a7c4db029b1aa408c40ad824e02b40a783f681ab025c25c8fb8815b02b406a86b1029e0e34056814f01aa115c06dc5a70aed03560a980ad000a049c06a80110d0a19ec355817481ab049c06a85a70299035606a814f24b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2647d241af805a135a0d6d1412216415c86691711f4e3c920d3c217204d06861b588d88073090c01c418f93ba1c2488489ca82ef05dc4ea418d80ae17843ed417782ee274a0c4c2250f19061e2898509094d05fe28a873b19e9056e2da91aa826f14540724105820a4a2c54b41058cf604da07fd19514d103a6243859b255203a205bc2430cc203fc21f90810de208ec86c8e470d1e01fc00280b70e460df207fc31909e20b52076c1eb07b603b486740fb997a03ec84440b385120e7c5c6407584b234c2037d28d044a0f5470391f680c70eec19080f90a12197c67a81030919001e22882a50df2001a029c56706623fcc1a78ffd218100fe2f6872e806f151421a818d00a620aa00bc005006e1c7400b857e806f00dc0bf803e80b71734519403f802e17442ee85d90bb600fc32480b300b6018c5838de3218e374a031c5d90bb6005c01f8649016600dc11285dd06d6018c8be86e90ca5018e6ce8f27056e38d43548e3280b700fc2e885d90bb631046088c2300b6159c8be403f806e17742ed862503ce00fc62b8ad51822016c465824316b5016e2ec85dd06d500fe2ec80370bba0dac1128350806f005c2e885d90bb600dc3bb84550cc2380432d8ee726de00fa01bc0170bb2176c22186e1064e00dc395889104f60b9409440378bba176c31286e1063a03fc00b85d9088617440598037236a05541b590132022126424b8d90807f013c3138ed91b2236b40f88dc0806f0dbc3308bff1b7a364457f8b8b0166056a00bc5dd0bb600dc00a85d10bb218940aa803f020a4d6c3ec8329062a0c9c25384af01fe005c8da827b0e560dac1ee8499200a016c803403f8bba189401f83a90845016e2dc8de2807f17742ec81550bb600dc00a84770c4a4d6c194832705f207fc0e981d5007e12b4037827104f61cac1b59003124a3fbc803900920023f0c2cd8501041a19941b48074807f17749ad83290fb2176c2ec8037002a0fec8e680ae806f17742ec85db0daa18949ad82eb25563d5c0c3805b02aa09dc256851307f6005c42083a9047209d40ff803f03a607542b68617006e383422f403f9e1a45948b1803f00c5061e173935a830329545558527151d05de2cf89d882eb3c2c4d741638b6a18120afc00b0cb5030e0b1878c817707ec8f540798dce1c8201cc63717660a9403c80c3007202ea091cbb3028d047e047927681e717841ef40918486049a039c37b00e5023e1128126809b024484f804d0992130c06880e101ed013602686e10b92023a06dc991135e097c4e8408f81b6196c04780dba13e1bdc31b8349060d023e026909f0a1e131435485d303861df201bcf09229e3e7401b914c80cb18641ce404d8a062c6c31b8ee9052601342a7808e809b036c58d804d0e4618dc2f780b8809b036c58d86370bde3ba422a804d0c9203cc11c849f0d52154c252847707fa140c149869701221d4c2eb83090246319c357815f207e1c6c38e86df023e1b541f48383001a3d9c032415f9c1a1c6c3f7872a8247061c35787e681e708543548c4c81b72c6c7748503052618dc047c5d3096501960328ec51f523e147cb8f8f1f5a19940af821125aa0b6a032c0651e1e3c0478a8ef71dfa19942304065a06e4b84142404d8d5637e201ec065011213f4934400b8bc6002c0ba804d00b6007c0c78217007a153c81386a904c100f60058175031e068400f804d00b61aa4181400b8bba063c3248477032e085c04781a11dd218dc3098113007a1dfc2a9853f093e12940c4837f205203c40c087e70c5e18440dd800b03c6048c2eb86df0daa1aac354871b0e3a036c34a87f90fe648d43ae81771812423c0798eea81b730248a48f2d20c2462c7f181b0807b063c0d08ee9042e023c01e80f101b500f60d0818f0d56023c10b8ee90c2618dc1128289073e1eb435686e105f200f430581b902461bfc39882bf139105ee172817b099d068608b8d46831f17842ee821c8313085c15586af1a8d05fe370817d84ea1caa0bac217000a094a0b7c2fd058905a64e3828f1429057e244869082bb133482085952079056654789f5074e288a0a9c4250979053e86e8a6a818f031c2399155117104ee7e98590825329144f5811da21a2862067c0cf1fe1046e86d8a36823311cc23880d10415043e28486d0821719946f841058a26129a060d287138d02a6060878e80a702a400d80530b950406949819b15720a1a057c0af138d03ee207822500f102be529815506d602bc27a89aa81b732b415740cb8a160bfa05fc2a12475029e06f80e10da5028e02b85dd0146004433d8057014e1aa42f080be814f0e34051c0570bba036c92b405d823219ba02bc005014e136c02e80cb02020414051905500ad028e0828101014603ec34290591389041605180fb02b9040626d80a301f61924065868502a5032e05180fb021e029c26d805d020a032c085811b20aa040208dc68506da05fa085c0cb020a028c34280fb0215032e051864901f6043c34280a70cf6010426d805d029e2bb42a4811b01962db208dc6850c9208b4568815f0bb208d2085c36d18c9041605180fb014e19ec3428041021e136c02e8bf3190635e482c8b7f01970a9408080cb020903ee26d86ab09b61aa405380a30cf6043c32480fb11a60db455040fb8cf6010426d805d19022fbc357905916f60a94080811d0197) (ReplayFast.packedGroup 6 0x2244010ca15000a00640108a0f14121c140ab89e680432854504800500421c142e88a0b0ad600644f383310dde05e48834073818601cc1a385db0bba17642e88615108626e486089bc80e717642ee8649018601cc0808443063a1b842aa87c1018e133c498810900fd040618e90a4818727ac002810d147e030c51d8455044a037693b80188187063406180a31485030e06e8a19018601cc52040dd800a00640bf83d1046229140618a41021a28fc1128005003208b44da8805001a456c4f540c38116030c52180dd020208940bf41018186049c52140c393d604a41bd8fe7147a04744da81010632030c51d411d82523f9c51e879b0032043451f829500be28ea086c177021a2244522410d93d604740bb8697103a48341bd8fe70e2a04343644129846204a20c6c005003226d4116817fa4ee27aa0bbc697148600443c141758d56045a046c08d1089000e081800282d708141f74157a4ee08940ab415fa5ba11520abc0a10e41048e09f9089125e32f2077ccbd081e42541a840e984762edc8b98e36819f335474e83a71ad102de72380f904760c8414580b7019e49cc12780e9176e006a074c23b1c8e02dc067832124e60a2c07c85090e82097200dc01b0a120c8482881db01de1dca067c0f90a120a2c067822124da03a482891f500c60f3a085c3bb0245040618c829b0486416a06ccc0f01b242b207fc42d10fd03de116928c80eb18dc0af85d700e903a619088ed01f1036e2f08b2481ab20841a540c58ba61a5c5408027232d02764ff800503d20062046c5d50139022e002801880b710dc00740198032278c448805b0116485c4ec408b8bb2022a02dc08b00b606744f1405b8f12022c0a4805a8117031404689d10116278406d80f701d21e244f18127001e089412185dd081e03544d740f7939a022c4f089e513960e9c0ba89cd13ca272c7238edb13b9036e04589e101b6273432e89af0486420409386f10e46278a06dc9e501b6277438487890e42278a074c9d313b21e247ee40db93ca036c4e68fe70792278a06dce47135e022c4f082fd13ca2c344e540d59322036c36b8878811b176c0bb408b81aa03dc045808c81ab035407480f793c606344ed800123cd03a60a4808c81ab485c4ec8001018b276c0c689e3011b1e2402d408b800205da032c5d707bd016e4e689db00b627943e0818e80b7016c3e089dc80b722443cb89e280830fb420940198b26479a000c5d10001005e8bb904d1e2a3eb40749170800301943e085d900ca023432d808b002e176c868805b01ee3a440b580c502161c7400c80010c921b54002804101aa03fc34687f70fa2055c2448edd1dbe40e476740ff88a6055a06aca3509123b7476a86650201016e032808d0cb61f04868801700ca022c00c85db01ee3a4402d87c1018a042c51a848901fe29bc3328ef880b7042c02d845300ca1f0400280d480b7005c00285dd00b5055e51b8a3f1462165491940c58216176c07b808b1d22019400b80010f8217640b58157032603140bf918e8327114c54d8a7d149e48cc25c817f8b3a41720b5d1f30ead055e07f8a6f10ca29c2085c5db01ee022c74880650032005c000810b0f823e848c385d923e6031407f87570361042e03287c100ca023432d82250116006400b80010bb606dc07b8fa102ae176408591f3000a18943f088910e4615042ee83b10dea016c0d2819902ce064a0abc00500831774020410b802e3e842ed80f701163a4400085d9202a405c8f987571f8e166407f41019cbe390425c8dd681ab17740ca40c5946e28fc25c8a3081333de47ba859d1e9d02362b08064811701942b0865880cf138c4e94065802e15fa020c5d902a9009e0338aa48033005c2ed84410cb6198431c804f0bb2111200bc0010a9e005a000c0f7000a13a4020935b0fb21454175902700021b4c773887f0f820314112842d037a034c0ee81e300ca136c4f1928d14290006020935b05f20bac28a889b036e176400285db01ee2e8c2f386b10c021cdc29288990e46023400c80270056022c0ab810b02d606e4134822504ea3efc00090fe8083176c07b8ba3037e17fc30088910bba0f7c04c80d50b8e066c13a8127008103562ed80f7174606fc2ee83df0d72224430086e1080a3e2c06a409989d203dc2ed81bf0bba0f7c81385ff0c021ae444c86b1036e04040e186e10aaa05fc10480988387176c07b8ba3037e17741ef81010bfe180444880d50b8d06fe07b81bd037e31843e080a6837f06f40df81c2837b06f406b860e838703dc05341bf92de176c07b83df000a1f0426d85d9015d06f64b793050bf506de30f8623002d035626d80418082227443e8981124603544ac41b1891e44f4243811b8b32462a085c0f70a4a176c093898112462564919894881ef176c08592bf0dc2155407b86370cb24d6c35486ad08e617742e885d90c4618741d88d370362046c0db8300837706ec24e82f6836f47cc35587230dfe1d5c0f2839f0e6216820d2c99324ee264208dc45504f218dc32c91f3044a1aac0c9803b000a168408d81b7034a49dc5d289d28237046c51a41b182164d6c0d841bb8f9a3c520dbc1b71f6a121c76641b7890a127476341b394a644644d5410b8d521ab431b845504ee1b7c0f782dd036100060009009124a4014085900283631cac2bf4099a2a2426c85f911f2266)) (q (ReplayFast.packedGroup 6 0x3144d581b3215a136420780c90002023454683ad0406096c86780b11bda0daa064d223152d031604e802316b1027601180130166009c5528005003201fc0b4809d251a3ffc54b82251dce2a7a059c023154a271c002801901662d6403f833302ca40aa059c005003202cc54b89ab024603ea059c023138e001400c809d16b226ac56880fa813b271c002801901ee01fa022c08f008a2a5c0118aa50026009c911408f813a00140594045800a0064022808f0bc626ac0598351044a03b42ed8a8c8167178c080408f808a008c5528013004e2194062404580462a94022807f02d20322022c9c705fa1b54002801907a20114529808f097e02cc15f408f844a3b9c0e58a9f01861a0432e4045938e008c5528013150212e44328a9f22ba001400c86d507a203fa011c013000a00641e8802301fa00840228aa9011e041422a822506960cbc0b989c7097e1e748c94105953e294c0028aa9152e04143c681ed044a030453285e1027903fe25f80b32325023e35d8aad221a27fa022c6a9008902260478a96808b2a7c07e8021000a00640228805044a0222022c6ab0026008c07f8003138e001400c8a5300260f444248a9701820adc588834b06a2290c20a841f08420cdc19a873f14ca1dd42ec81450bc2011440f8605151a025c0f582031ef103fe4e38a530c6e115432c8225081e044406c800b135503f6002801901fe4a34060822501f9008e011807f0bc605940098a81135605c40029297003104062ef836a8047178c01180fb8bbe2992011c9ab000a006407d8a9715a2271c8468023211103ee0028019027e03ea07fc00502be0062062ce47153d023e1168089a4ee27fa043c2c109a21a72042c0c514e9020e0bd80c2810306b406181bb090e0f4c8434003836e066404180810e0e1c8433f883f0d76000c0438085036e2edc44f40038006443404040878106066400180810e0e1c8433f883f0d0a06dc35d910d12e902160018475010502060418081036e000c04288db007211d44424085810606dc0cc8797111e20fc35d88e6810706dc0cc808311c6021446d87970371021604188e30332000446b85a711a1020e001910d033206dc041883f0f2e021404386ab12e9021e04381b70d5606c2043c11f033102160cc8083107e1e5c0028971023e2782041c1b701061aec4c340838d5206da040c081010623f40db80850d5623e2042c1990102020c46187070e42067447e40838006021c8cd8005204a228a040c081010a021c1c480028103066438e80208007066405188390332023c0028081000622f493b88e28007000c0cb8199126a024407f80830022003c35491ab0c1231a441f90d10325020e0cb89350332024407f80890106021c080877f1f2a0bbc7dc4101832e24d428484e9033202440018089010e1d0c0a684cb204e44ba07fc127033102060cc80a31072066404080a30e421a2c00280ff0202055c4f5410183320204390805b000a028c07f8101023e2342080c1990b46209207fc195116902060cc87050e0e2342001c199000602042e889630b4e251a040c1990102128c41f40818332028c41c81010ba2174c0cc871d1662066409380810492391c88080ff020e18640d7818b0736175c05886a509dd04060028085010e040445188a506720e2a0cac19901420894121819b1101040600280030332028c08081950e0e069481288f8834b0664390819d802219fc35d883e832b0214043844d118504060cc81010e0206740cc8085010e11340ab88c282030214043844d11f9000e0cb81a50bae04040cc80890106021c048893509d206540a690271f2a000c897414d829a06620cac9350332024400880a1001e1aa4868936f18d220fc0c984c1032906960cc80a3020228ec46d8707034a004434181b98d5220fa080c1971612065c0cc80a3020220e20d2c721033104060cc808105c2000409385d720be024449a8239020e00bc0d28011001e18dc3548101038a32c48688194834b022404180871f720e0c7ca419d91e222d2080c63703321c7408080850106021c29a819d213e06940c785c91ec10696352819d83321c740808535024e18dc354883f21a23ba40c9893506224dba046d09f011902de00080b6832f06744638199032e047c48341978332231c38381970756243a0cbc1a5032e177442f41b789b606620d2c199120a065c42f85e10b5a24020cdc083010e0b0a0cbc199032e066c482800100ae241a0cdc1990b4e240a0ccc1a5011206dc0cd819910da21c48cb88688333066440c819b082e20ca0cdc5d9000a0694405819b104906de0458199010a020c0dc81b70ba6116c48041b78372105c0db41b9834a202a0dbc5d1106506c600288c0834b175c2f08085011220b41f98824833b0014453419b810a020c22d801883331e244264195907e02140418087033206547af84c71f05066641f8193010a020c0438f6f098e3e520cac6650d4a113a0c9c08901061f1c7c440ad8e0602b41cc40e78e42039c93b8c50831f34d435340bf817e045a0c6c1f507d104de0eb8136830f061c126417f8e4201e490e4179802201e44ef40e78a921a140734105820a2a745488685153d05de4c789b303d626fa094c6eb0ca5047629084da821b1754302410180ea2d6203fc0210f1200843e08a1100fe285c5018edb13cd031e2d280c280ff) (q (ReplayFast.packedGroup 6 0x22bc26d4009809a00240934043877647aa019c585009a049c124823900c607dc92e81fb0de21bd401e80050cb2176421681550066120403490268067010c0c88e0d006501962ed806380c6136c3788075009a00f4032812680eb1c740b04063809a136c03186f5007a120438c80cd1c9a01a4842874700cf3e8476c80c280c7018c02685e3024e136c378803d00cb01ec004909f115d018e02684db0dea47bc0d580cc809b028c1fb85dd008e0134028c0a309b6014400a82250d7621bc00280e680a3176c023404d8752028c3bd8230808f028c1fb40458296001437187050e0e05e4635805116c500f62e985d100ed002e00288910016000401e8dcb0faa050c2fd403d807a002c0f081dd01a600040a481070c0a175c0aa8e0d0e4500f600580e10f820004086800b052e1bb40008c630ab1002e005817d0eed002e3708509008a000436a87770f821e24391872b1122089413c82491fb21bc432c8c690c12002c0d38cf5014e318c36988bf24ba081c16b803d1892177c10e403d800a1e2444884e90e3a192423b8149020e00f40a98a6f242629da01ec113007a00340338159022e018c2cf814f1812435a01ec6950fee1fd43e892410f7600f402390451eaa05744038ec2808f02647ba8ee51eed00f634a87f50f764b8401e8eed1dde3f8c3e2403d8f76070482280eb1e0a00f4781400b808e002c39186f10d5e1b843e086590c1222447ec87770e5609ac13c8789000201342ef85e10ba6312411082bb16a649740dd8081181205642d28485029e432a026c00b00020872023c0c300171abc44887c11fb21ddc124872b0f120014022934902921d440838047030a01340aa800b2485013639186f50de604c492f8c66808f01141e3804d1911011607980e9008a18dc02340458cb2011c95f804509ca00ea023c0472101018e0c584ba808f0f7c37c80471ae618e411d80a50cdd011e02380b7083218d402386f902cd011e03290810df21bc46b986b7008e1cf41e183c106461b84081907c808f00046af8606808b18dc96182a5013e0ecc3be400380061d3201fc52707fd00de20c804680371cb44488a82802700fc53f8a830d562a0c01f804511223914541803f008a006c11888911cf6004c74280050bbe378c01b8c4100c608941168bab1ce22502031ca8312b21b842a985250a2e17643588a9f00c63454002928d1881018e3878e730c562a0c0028c410bc22c940318d632446250432981eb09a6186c0d18595240649dc1da866680c739344b94037800a310417c831d175608b412f80da802708ac9ad83270025006e00d8a37000201d439180128037018c01b86ab003500de01b92af0d6e0b843a280850a4a0c9c0c64085810a05240104085810a0b840028b09241a02ba042c00100eb1bc438a85ef045500de35b82e10e8a00043558175239600dc2f284f90ec9018e9078dac80371adc170828b01f208ec3a0801b049d014e1dd80ba808b011445884db0d761aac73f929d1cf101160938225000a136c3558c3f24ee333201fc03f008a02440228a830146014a022ca8311222a0201fca83112201140098a83007e26f4031811500a5018e26d86bb023e0212009c0131ac50116541803f112208c4541804500c600841dd8127044a08e412491eb1c9a01d40568069055a49dc363808589463322034ce4d0a4218dc3c385e503fa01a203ad1cb01e23ba445d4063950601140108127044a01e4008800f0c6e01ec21a8d36808b011473d8a8300a7014c008867f0d7639da029d107198d01160518ccf20b22eaa01fc0051122310401f8891000a31040228705184d011600288910e42310201fc005002219fc35d8c3a806b29e42cf8a68804f314c390402180462a340478021154a021405c80238bb217744d580050032299484b89fe8043008454b80050032008c0af807e8047004c51680230bba1832011c013145a009c0108a970046001408580cd1c9a023c52981b30a6a1ffc0d085210bb2030c11390851d96124c26e402780422a5c4ff800500322ab401385dd0ba217645408a6506d6014a013ca8d004e26ac0108a97011e294c0118aa9007211544e381b3044a3ac401a82c2804f2a344ff8aad0e1a175c01f8a808043004c5168005003219240138aad008a27fc03180210776051c060927680c727fc02289ab14ea001400c8063212e2992031c5d90ba62a3474d8a80808b009c55680231552178453285e314a6107c35d90c9153d009e4ff802724e201fa013c0050c92004c5168027044a41cc0604027800a0372011c0050032009c4e380230111009e0098a2d0d520c8402280050032213c07c86af251a0084152806301e9008e31b9081004e004c516802305c214840028075015d008e0118a8d004e294c06185230c6e009c52990810cb201d420781b309b901161128455044a004c516800500322a5c0608321125a34bc0d4807f01260a240228a650bc2174c4d590f1150101160098a2d004e294c07c851709bd009e0098a2d0046177c5848b308047176c0008013145a1aa454f83a914a62a5c15b80c28027004c5408023154a009c54b862b000a006453a856b0dca27fa013c027008a2aa4000808d14a60b8c86c8b30811b004c5408045155200045468023154a12e48cb8a74804f01145548023154a004c00283d1138e02cc5298027013a) (ReplayFast.packedGroup 6 0x17644fa802b0a2e178450089f113d2264c2f890ae800f176400380150cf2177c448878919aa320464d8ceb14de17c401a85e115d1005644880070bb2005421b8cd319ca3fa465c4015800e1b542ec80150aae10f466f40078daa176400380150092155c21e8a90800f1b542ec8517081e177c21b807d110622443c483cd00a219e40298d7b1d3a37dc0028c5f006e001c0308d21254a410c977855f09ba04cc0f3816d0a722cfa01bceb3006e1fea003cd7b0daa17840038b3f177e08b404b816e80a719e488687891ad23fa450f405191221e240288d671aee35c46e78a1e80a32244028910d1d5101464488edb1531012634380c28003060c000404381c6095a01bc4b9008100d60f58eb6804b009413d872a804b46b4002800b00561c8c39587890276174c37a827904e60bd4407804b0ed2252c2ef85d90bc2012429f802f0242130c012839f072e0032012c2030056181401a8051017a00942cd902c806b1814000815d006e010c01a805321d643b42dc907680a7080c15e864d0e963dd2021c2030c0a05dc02190ca80a3014433285950b36418201bd17120ae00dc08d40518b2a3bea026c4a706de030a023c723001d011618180828057224400740218cfa030a007c00f0041006e851917b0b7245da007c00f0bb2003c00d811d008d003e00780910089003e022802b0ac60114296808b0bba013431b800f000a4ac4077404d808a00ae015870102ae022a015c02b0fad003e022802b001e022c08f8cb2801f011404587010ed618dc2ee8127044a176c03c800f02ae103c5b08adf01b23252022c0a30f61010e0008ba70bda24aa020c5d3000100e6036928c806b439c15e8fae8067268c94f89a4804f175c00040238ba2000200dc5d919a1005634080c280232d6403f40018002178452c80010bba00d2004c22d025100060048a2113e60004008802300360052009c41d018500060098000802b44345414001802a00ac5418011000a00245f480571872000461f8bd1074e44147858c3b1c8e2d4200ac057000a004445880131872000461f80270e41004e031811f13e50046008801b13e62a0c0098c091309004600480111ab2358c26d8063001216b400a8a1c8023004473984db002239cc2de8033018616a471f40338a42018a008c02100c6136c00880158a424712008c01109b600542d68b0a802b1aac2d6915324050046008801380122882008c01114f2267c0198a83002616c44488014806707ac8868cef18d9004653c899f006600440048a2103d6480c1cf83a71506004c53f906d0a560252019c99f001200145e88c7b198a33340f58033199615c490183db16ca0e7c17c8039051248ac6648e471282331a01cc39507320cbc0b68041069500ce0028bd1001231ec66681eb240615c41cf8b6508a20f6c19782f901a900460088009133e136c6678d631ce607ac2dd8013002b16947224011801200144cf8011199a3a2400a89e080230024002801117d2358c63d8015823e010a008c011002a0e9c01992031ce500ce00480050086047c00c4015998a333c2b8805716ca00e466340118026004466285b1199d00460098a830012022c00880431cf639cc343852b0dba0be417e8bab0d7624b40c48a9e8023047c73981eb00721d8c5d54009809a0044031800904860052004c06300122a0c01983c90d16003c21a80c2804f1a2c02840118066016c0298063000a019406180270022003c0508637081e10d42168225031e0a2402282bf24ee1b5c5658879180d019634585af220e329202dc00500a62d445b28ab5212e2e42029c06300122a0c2ec80530186016c1e440538116047c029403380660134031c05714f5009e0048026806700cc026c789004100ce0458033002a089493b89f28067022c019811f199900ce004808b016e000402680c30066014e2d88cc480a3016c061404d839615143c39101086a1d0c31b846d106101165718b65181e325a021c04300ae2892021c70709b6010c022872100ae19fc3558a94808b0db402b804506da015c028404386da015c021804d00a339742d185df1c59013602b836d0086011600a8225000a49dc62c404386da00ac02b85d914da169c27d403d874601ba001c20f000500ce93b822520d500ae03b85dd0bb600aa001c09b000500ae00a8225000a00f401584db006605fc002800113c218dc00a8225001e19fc35d840f16ae303406c8ace8067015c26d8015044a00140048b5517da2b34605825f05fa1aac4f0402b802a089402180450b4600ac3838032808b0054112927700ae2be2021c057002a089402192771951010e00484db002a089401e85d1000201e4007871f0d7602d41448157061e19fc657403d89b61aac04880508067049c1128157005742245704009809a024426d8033005601342ed83bb001200f43b780cc80670134093804d005618dc03d84e51dd20132015c009009a00f40028127005600cc31b807b081204ac10d8071115d00ce026802b024e0894022402b809a049c00483bb239645840158033022e1b0c06681f9026d00ce0268127005600241dd9161239600f4002816b23de1f2c10c83430bca1d24774402b80120eec8c691612396013401e80530c020c140b580e50f9607f40664009809a018c38e8009005600bc2ec810706010026019804d00ca049c01e80430012)))) (q (q (ReplayFast.packedGroup 5 0x1bc496d80210036005c00785e10f1217644488723000e1c5c5378a1f0066437437a804107ae0e7c1cb839502da061c2df840f1cba43247344017801e1c8c2f080070bbe1e2444885d90082058c38b86ff0dea005c0168025073e033c1ca818721b62a1420790c91d4900b60078789040617a486a872f0301006e007800711221c8c38b86f30bbe17642f080410de21cac01087e900361e24002820302c60f1c022802d02a21644250802f001a054a017c00f0f120f1c01d402d8d9200b401781d10092010a022c75724ba00b406f81d08077287c537812f218600ce65b8edb1ca5009689890d307ae35ba010c00f1122046402683eb0d3d001e007872b000e1b84010827b00ad008600780070dc21cac13d8020802f262c8694007801e1c8c38b85df0bc200ec092800b0f12176410180411122058c37a800500960094207858f235a001c0ad8017025a00cc0228fcb00a6067c86985f51f75014e866859521ad011650f8a7713e2053c2dd4025801e001401d800b0e461c5c2f080a9008a009400c89bb14da41644f8404b801e195c28280a9239900ee00785e10e461bcc00d872a802f003c4488789002d008600787230e2e007e256851305b9006e00f804b001e1e242ec80410bbe103c39188910de21c5c0b180210cae46b4184815b000e014c18e82d10a124cc401d8017878e005c3d9800d0035014e0078891007b220c0874021801e1c8c37890810e2e1bd44488789000a41940298057095a0b7406880210156006402a805f00b2016c01e82f900fe0b543d2822502522a4a02fca9921922aaa02dc05907aa2c3412a89fd081a27ea02cca1f1b9e288a02acaa1144e44344fc4053845e42ea025c00f0bc2177c002804f0152012c391871704820112027c72b001d012e00782790e461c5c022401f801e007c02787c1087216440258302809f013c2c8804b00a5013e2ec85df00aa013c0848556809f013c02bc00f0e461c5c0334053801e007c02c87c10105005e006801680a3159438586ee8093143c0354037885e10fc337403580be045a010c0e101a2035c06540158f12003a003c00f0f82003c2ec840f002a001c0108035006e443400287890092151428b85e100321e242f88a1b132a137430d819f03d101268868a22806f00ac2ec8a8f0bc200d43c4802b0bb2145c869876d008100d601580150bb229bc53b8a6b0f12287c1d3840300810086003800b005600542ec91ad006a00845368a99144a2ce45424021804229bc0638a86800f176400a80070c12177c3c4889100fa220c1e6814324ba00dc51583a7155500de0a98a72802b001c4fe8015235a00d61bd83a4802b) (q (ReplayFast.packedGroup 4 0x44014802b003a44344d8881513ea3c2c2b8839f001a264c00781171dd200fc01b89ec803b0044014910d1c8e27c44fa85f100390046014802b005e00445db8033004200ec02680070b3e012a010c5db009a00f40114011800a00ac01780290032009400380210096425c93b8041044a11540198387002100f68548044805300a42ee802b007a2a3c0038a670b3e29da01ec007005200f488689ef009341ec4fa403d800e012c2ee803b0b3e0132018c02b155627f4886803c805300140188029000e005c00c813f02aa01240f489f68093005c09f83cb0bb6012484481e90c9a00944fa81eb1fc900c601580308053005c0158029006301044c9910d135900a60028019079604fc2c081e913ee45f44f64017800e005a00ec1b50e5d006e13d804e801f00c4014801d0035002e005800e802b01cc007400d802a0032029c777001d013600a8a1e8097005450e4049802a080a022c0151435010e00a8a24808300544ca403d802a28aa01dc015144500ce00a8a28805f0054517402d802a289a012c01513d1008600a89b2803f1f04007401b80ba02fa000c0010731005e0078891002e32cc0028c250662209c1a6401793de00548868a1c800f003c2ef85d90e46224438b8007007a003c3918717002e007c02b4017801e1c8c39580070e2e) (ReplayFast.packedGroup 3 0x2c000c005005600a4000800714ee299c2b2801914020cc493b822508aa2a9c404801f154100060038003000a0064000822524ee27bc84485dd132500060038005005600a40088031001e007400c8001002e443495880ef0de2011a000c455000201fc0068333221a26c481589fa80031c2c2f1802100460bf4886873113da0e7c86d808705120002011d10d1361008688689fa803b44344f8400f8052090c02940038062001c015800500520044007801d056a214453380190c9228048418e47176e0cc42078aa1154e32f49158809028204e42b4800324ed007600c8a01000e27245338039212e01fc01a89ac801f))) (q (ReplayFast.packedGroup 2 0xc004802b0032299c31480171fe615ac013400b805629dc886804c8007002401580031532443402140098012000c4fb40098012001c4f740098cc600242078013083e002c4f640098002006400482b520ca01242a780148013006400489b0801700049a483290036151495085e30952098487281348007) (q (ReplayFast.packedGroup 1 0x7c01640018006002c00c800920b2000400a80070439002e004800b000618a400c8009066200342cf8051000200ac00c8a8f0fb241644e4400d800e) (ReplayFast.packedGroup 0 0xa007c015800113f2001c8868002800f000455040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35068 : (runProg 6 (evenMask 217) (s35068,get4 s35068 0) p35068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u108 := (R u44 Z2242 44)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7128 u28 28),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4812 u12 12) u76 76) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),Z5362,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,(R Z5754 u107 107),Z2437,Z2437⟩⟩,⟨⟨Z194,Z4191,Z7326,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4881 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,(R Z5438 u91 91),Z1824,Z1824⟩,⟨Z2672,Z5830,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z363 71),Z4431,Z7599,(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5001,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6830,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z631,Z4716,(R Z7801 u116 116),Z631⟩,⟨Z1461,Z5246,Z1461,Z1461⟩,⟨(R u44 Z2138 44),Z5650,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4008 u12 12) u76 76),(R Z7170 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z4830 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨Z2489,Z5772,Z2489,Z2489⟩⟩,⟨⟨Z285,(R Z4253 u91 91),Z7367,Z285⟩,⟨Z1054,(R (R Z4897 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1848,(R Z5463 u91 91),Z1848,Z1848⟩,⟨(R u119 Z2757 119),Z5849,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,Z7652,(R u65 Z418 65)⟩,⟨Z1223,Z5032,Z1223,Z1223⟩,⟨Z2038,Z5580,Z2038,Z2038⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6864,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4744 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R Z5279 u107 107),Z1554,Z1554⟩,⟨(R u44 Z2244 44),(R Z5675 u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4032 u12 12) u76 76),Z7245,(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R (R Z4846 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,Z5395,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z5791 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4311,Z7455,(R u7 Z314 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z4937 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1905,(R (R Z5479 u91 91) u107 107),Z1905,Z1905⟩,⟨(R u119 Z2865 119),Z6719,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z460,(R Z4600 u107 107),(R Z7716 u116 116),Z460⟩,⟨(R u121 Z1279 121),Z5052,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,Z5610,Z2064,Z2064⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4778 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,Z5309,Z1594,Z1594⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5703,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3608,Z7041,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R Z7290 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z4864 u12 12) u76 76),Z943,Z943⟩,⟨Z1789,Z5413,Z1789,Z1789⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5808 u107 107),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4356 u91 91),(R Z7522 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z4957 u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1952 110),(R Z5496 u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6758,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4660,(R (R Z7757 u28 28) u116 116),(R Z515 u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5212 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2082,Z5629,Z2082,Z2082⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4796 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z5333,Z1640,Z1640⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5725,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3689,Z7075,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3914 u91 91),(R (R Z7135 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4817 u12 12) u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),Z5366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u107 107),(R Z5758 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4204,Z7337,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z4885 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1828,(R Z5444 u91 91),Z1828,Z1828⟩,⟨Z2680,Z5835,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z367 71),Z4448,Z7615,(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),Z5011,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5530,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z3029 57),(R Z6839 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,Z4728,(R Z7825 u116 116),Z641⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5253,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5656,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z6965,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7182,(R u65 Z29 65)⟩,⟨Z873,(R (R Z4834 u12 12) u76 76),Z873,Z873⟩,⟨Z1739,(R Z5383 u107 107),Z1739,Z1739⟩,⟨(R u57 Z2509 57),Z5776,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z4268,Z7377,Z294⟩,⟨Z1067,(R (R Z4901 u12 12) u76 76),Z1067,Z1067⟩,⟨(R Z1867 u116 116),(R Z5467 u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 Z2852 119),Z5856,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u65 Z427 65),Z4560,Z7667,(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5037,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2045,(R Z5589 u107 107),Z2045,Z2045⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6871,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z679,(R (R Z4748 u12 12) u76 76),Z679,Z679⟩,⟨Z1563,Z5285,Z1563,Z1563⟩,⟨(R u44 Z2250 44),Z5680,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3505,Z7002,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4041 u12 12) u76 76),Z7259,(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z5399,Z1764,Z1764⟩,⟨Z2560,(R Z5796 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),(R Z4320 u91 91),Z7468,(R u71 Z318 71)⟩,⟨Z1105,Z4942,Z1105,Z1105⟩,⟨Z1922,(R Z5483 u91 91),Z1922,Z1922⟩,⟨(R u119 Z2872 119),Z6725,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z476,(R Z4616 u107 107),(R Z7730 u116 116),Z476⟩,⟨Z1296,Z5056,Z1296,Z1296⟩,⟨Z2070,Z5614,Z2070,Z2070⟩,⟨Z3322,Z6898,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4783 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u91 91),(R Z5314 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u110 Z2330 110),(R Z5708 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3613,Z7047,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),Z7296,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,(R Z5421 u91 91),Z1794,Z1794⟩,⟨(R u119 Z2651 119),(R Z5815 u107 107),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4368 u91 91),Z7540,(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z4961 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 Z1959 110),(R Z5500 u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2945 57),Z6773,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4666,Z7770,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1358,(R Z5216 u91 91),Z1358,Z1358⟩,⟨(R u57 Z2091 57),Z5633,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,Z6924,Z3382,Z3382⟩⟩,⟨⟨Z773,(R (R (R Z4800 u12 12) u76 76) u91 91),Z773,Z773⟩,⟨(R (R Z1656 u94 94) u128 128),Z5344,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2402,Z5735,Z2402,Z2402⟩,⟨Z3696,(R Z7085 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u12 12) u76 76),Z7147,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z4821 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1713,Z5371,Z1713,Z1713⟩,⟨Z2454,Z5763,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4220 u107 107),(R Z7351 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R (R Z4889 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u44 Z1832 44),(R Z5452 u91 91),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2690 u20 20),Z5839,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z386,Z4468,(R Z7621 u116 116),Z386⟩,⟨Z1212,Z5017,Z1212,Z1212⟩,⟨(R u71 Z2021 71),(R Z5558 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6850,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R (R Z4735 u12 12) u76 76),Z649,Z649⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨(R (R Z2186 u108 108) u122 122),Z5661,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3449,Z6975,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u12 12) u76 76),Z7220,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R (R Z4838 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5387 u107 107),Z1746,Z1746⟩,⟨(R u57 Z2524 57),Z5780,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z298,Z4286,Z7405,Z298⟩,⟨Z1074,(R Z4922 u91 91),Z1074,Z1074⟩,⟨Z1871,(R Z5471 u91 91),Z1871,Z1871⟩,⟨(R u119 Z2856 119),Z5864,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z436,Z4564,(R Z7691 u28 28),Z436⟩,⟨(R u57 Z1239 57),Z5043,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,(R Z5599 u107 107),Z2054,Z2054⟩,⟨(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z6885,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z689,(R (R (R Z4769 u12 12) u76 76) u91 91),Z689,Z689⟩,⟨Z1574,Z5294,Z1574,Z1574⟩,⟨(R u44 Z2259 44),Z5688,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3521,Z7010,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4045 u12 12) u76 76),Z7266,(R u65 Z66 65)⟩,⟨Z910,(R (R Z4856 u12 12) u76 76),Z910,Z910⟩,⟨Z1771,Z5403,Z1771,Z1771⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5800 u107 107),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4335 u91 91) u107 107),Z7476,(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4948,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1928,(R Z5487 u91 91),Z1928,Z1928⟩,⟨(R u119 Z2876 119),Z6732,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z487 u76 76),Z4632,(R (R Z7739 u28 28) u116 116),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5200,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2074,(R Z5621 u107 107),Z2074,Z2074⟩,⟨Z3327,Z6904,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4788 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z5319 u91 91),Z1606,Z1606⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5714,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3642,Z7056,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4095,Z7308,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1815 u107 107),(R Z5425 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2657 119),Z5819,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4399,Z7554,(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z4966,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u110 Z1968 110),(R Z5507 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2955 121),Z6787,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,Z4683,(R Z7780 u116 116),Z609⟩,⟨(R (R Z1364 u28 28) u155 155),Z5222,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2102 57),Z5638,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩,⟨⟨Z782,(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),Z782,Z782⟩,⟨(R u1 Z1666 1),Z5348,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z5739,Z2407,Z2407⟩,⟨Z3754,Z7101,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3999 u12 12) u76 76),(R Z7156 u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4826 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5375,Z1723,Z1723⟩,⟨(R u44 Z2472 44),Z5768,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z268,Z4240,(R Z7359 u28 28),Z268⟩,⟨Z1048,(R (R Z4893 u12 12) u76 76),Z1048,Z1048⟩,⟨(R u44 Z1836 44),(R Z5457 u91 91),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z5844,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z396 1),Z4516,(R Z7641 u116 116),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R Z5024 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u121 Z3055 121),Z6857,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z653,(R (R Z4740 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),Z5273,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2196 44),Z5667,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4027 u12 12) u76 76),(R Z7228 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R (R Z4842 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,Z5391,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z5786,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4296,(R Z7442 u116 116),(R u7 Z306 7)⟩,⟨Z1079,Z4931,Z1079,Z1079⟩,⟨Z1879,(R (R Z5475 u91 91) u107 107),Z1879,Z1879⟩,⟨(R u119 Z2860 119),Z5872,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z450,Z4582,(R Z7703 u116 116),Z450⟩,⟨(R u57 Z1248 57),Z5047,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z5606,Z2058,Z2058⟩,⟨(R u119 Z3255 119),Z6889,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4774 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1582,Z5302,Z1582,Z1582⟩,⟨Z2310,Z5692,Z2310,Z2310⟩,⟨Z3546,(R Z7025 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,Z7278,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z4860 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z5407,Z1779,Z1779⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5804 u107 107),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4344 u91 91),Z7495,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z4952 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5491 u91 91),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),Z6740,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨Z491,Z4644,(R Z7751 u28 28),Z491⟩,⟨Z1328,Z5204,Z1328,Z1328⟩,⟨Z2078,Z5625,Z2078,Z2078⟩,⟨Z3355,Z6911,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4792 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5324 u91 91),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5721 u107 107),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4108,Z7314,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z4876 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1820 44),(R (R Z5434 u91 91) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2667,Z5825,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z343 7),Z4411,Z7582,(R u7 Z343 7)⟩,⟨Z1182,Z4985,Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5514,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6812,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4696,Z7788,Z621⟩,⟨(R u84 Z1435 84),Z5241,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2126 121),Z5644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z6943,Z3415,Z3415⟩⟩,⟨⟨Z798,(R (R (R Z4808 u12 12) u76 76) u91 91),Z798,Z798⟩,⟨(R Z1680 u161 161),Z5356,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2426,Z5748,Z2426,Z2426⟩,⟨Z3794,Z7112,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R Z7130 u28 28),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R (R Z4813 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),Z5363,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,(R Z5755 u107 107),Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4192,Z7332,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4882 u12 12) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R Z5440 u91 91),Z1825,Z1825⟩,⟨Z2674,Z5831,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z364 71),(R Z4435 u107 107),Z7605,(R u71 Z364 71)⟩,⟨(R Z1204 u20 20),Z5006,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2007 71),Z5520,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6832,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,Z4720,(R Z7810 u116 116),Z635⟩,⟨Z1464,Z5248,Z1464,Z1464⟩,⟨(R u44 Z2140 44),Z5651,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3428,Z6959,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4010 u12 12) u76 76),Z7173,(R u65 Z26 65)⟩,⟨Z859,(R (R Z4831 u12 12) u76 76),Z859,Z859⟩,⟨Z1735,Z5380,Z1735,Z1735⟩,⟨(R u110 Z2495 110),Z5773,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z289,(R Z4255 u91 91),(R Z7368 u116 116),Z289⟩,⟨Z1056,(R (R Z4898 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1851,(R (R Z5464 u91 91) u107 107),Z1851,Z1851⟩,⟨(R u119 Z2758 119),Z5850,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,Z7654,(R u65 Z421 65)⟩,⟨Z1224,Z5033,Z1224,Z1224⟩,⟨Z2041,Z5582,Z2041,Z2041⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z6866,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4745 u12 12) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1557,(R Z5281 u107 107),Z1557,Z1557⟩,⟨(R u44 Z2245 44),(R Z5676 u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3500,(R Z6998 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4036 u12 12) u76 76),(R Z7251 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R (R Z4847 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,Z5396,Z1759,Z1759⟩,⟨(R u121 Z2550 121),(R Z5792 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4315 u91 91),Z7456,(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z4938,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1919,(R (R Z5480 u91 91) u107 107),Z1919,Z1919⟩,⟨(R u119 Z2866 119),Z6720,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4602 u107 107),Z7718,(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),Z5053,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5611,Z2067,Z2067⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4779 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1595,Z5310,Z1595,Z1595⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5704,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7043 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,Z7293,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4865 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,Z5414,Z1790,Z1790⟩,⟨Z2613,(R Z5810 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),(R Z4359 u91 91),(R Z7525 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z4958 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z5497 u91 91),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4663,(R (R Z7761 u28 28) u116 116),Z519⟩,⟨Z1352,(R (R Z5213 u91 91) u107 107),Z1352,Z1352⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨Z3375,Z6921,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4797 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5337,Z1649,Z1649⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5730,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3690,Z7076,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3975 u12 12) u76 76),Z7139,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4818 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5367,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,(R Z5759 u107 107),Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4213,(R Z7343 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z4886 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u44 Z1829 44),(R (R Z5445 u91 91) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2683,Z5836,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z368 71),Z4452,(R Z7616 u116 116),(R u71 Z368 71)⟩,⟨(R Z1208 u20 20),Z5013,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2016 71),Z5531,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R Z6842 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,Z4730,(R Z7830 u116 116),Z644⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5256,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2169 110),Z5657,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3445,Z6971,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7196,(R u65 Z30 65)⟩,⟨Z881,(R (R Z4835 u12 12) u76 76),Z881,Z881⟩,⟨Z1740,(R Z5384 u107 107),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z5777,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z295,Z4272,Z7383,Z295⟩,⟨Z1070,(R (R Z4902 u12 12) u76 76),Z1070,Z1070⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5468 u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u119 Z2853 119),Z5858,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u65 Z428 65),Z4561,Z7673,(R u65 Z428 65)⟩,⟨Z1228,Z5038,Z1228,Z1228⟩,⟨Z2047,Z5590,Z2047,Z2047⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z6876 u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4749 u12 12) u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1564,Z5290,Z1564,Z1564⟩,⟨(R u44 Z2253 44),Z5681,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3506,Z7003,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u12 12) u76 76),Z7262,(R u65 Z63 65)⟩,⟨Z907,(R (R Z4852 u12 12) u76 76),Z907,Z907⟩,⟨Z1766,Z5400,Z1766,Z1766⟩,⟨Z2564,(R Z5797 u107 107),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z319 71),(R Z4328 u91 91),Z7471,(R u71 Z319 71)⟩,⟨Z1114,Z4944,Z1114,Z1114⟩,⟨Z1923,(R Z5484 u91 91),Z1923,Z1923⟩,⟨(R u119 Z2873 119),Z6726,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z483,(R Z4620 u107 107),(R Z7735 u28 28),Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5193 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2071,Z5616,Z2071,Z2071⟩,⟨Z3323,(R Z6899 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1603,(R Z5316 u91 91),Z1603,Z1603⟩,⟨Z2334,Z5710,Z2334,Z2334⟩,⟨Z3632,(R Z7051 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4088 u107 107),Z7298,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,(R (R Z5422 u91 91) u107 107),Z1797,Z1797⟩,⟨(R u119 Z2652 119),(R Z5816 u107 107),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4372,Z7546,(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z4962 u91 91),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u110 Z1961 110),(R Z5502 u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2946 57),Z6776,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4667,Z7773,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1360,(R Z5217 u91 91),Z1360,Z1360⟩,⟨(R u57 Z2095 57),Z5635,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z6925,Z3384,Z3384⟩⟩,⟨⟨Z774,(R (R (R Z4801 u12 12) u76 76) u91 91),Z774,Z774⟩,⟨(R (R Z1658 u94 94) u128 128),Z5345,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2403,Z5736,Z2403,Z2403⟩,⟨Z3706,Z7089,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7150 u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R (R Z4823 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1717,Z5372,Z1717,Z1717⟩,⟨(R u44 Z2459 44),Z5764,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z247,Z4224,(R Z7354 u28 28),Z247⟩,⟨Z1044,(R (R Z4890 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u44 Z1833 44),(R Z5453 u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2691 u20 20),Z5840,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z387,Z4474,Z7634,Z387⟩,⟨(R u84 Z1213 84),Z5018,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5561,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3034 57),Z6853,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,(R (R (R Z4736 u12 12) u76 76) u91 91),Z650,Z650⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨(R u44 Z2193 44),(R Z5663 u107 107),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4023 u12 12) u76 76),Z7221,(R u65 Z34 65)⟩,⟨(R Z888 u20 20),(R (R Z4839 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1749,(R Z5388 u107 107),Z1749,Z1749⟩,⟨(R u57 Z2525 57),Z5781,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4288,Z7417,(R u7 Z302 7)⟩,⟨Z1075,(R Z4928 u107 107),Z1075,Z1075⟩,⟨Z1873,(R Z5472 u91 91),Z1873,Z1873⟩,⟨(R u119 Z2857 119),Z5865,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z440,Z4572,(R (R Z7695 u28 28) u116 116),Z440⟩,⟨(R u57 Z1242 57),Z5044,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z5601,Z2055,Z2055⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6886,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4771 u12 12) u76 76),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1577,Z5296,Z1577,Z1577⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5689,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3522,Z7016,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4046 u12 12) u76 76),Z7272,(R u65 Z67 65)⟩,⟨Z915,(R (R Z4857 u12 12) u76 76),Z915,Z915⟩,⟨Z1773,Z5404,Z1773,Z1773⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5801 u107 107),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4336 u91 91) u107 107),(R Z7477 u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4949,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1931,(R Z5488 u91 91),Z1931,Z1931⟩,⟨(R u119 Z2877 119),Z6733,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R Z488 u76 76),Z4636,(R Z7742 u28 28),(R Z488 u76 76)⟩,⟨Z1316,Z5201,Z1316,Z1316⟩,⟨Z2075,(R Z5622 u107 107),Z2075,Z2075⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4789 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R Z5320 u91 91),Z1614,Z1614⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5715,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3644,Z7057,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4096,Z7309,(R Z163 u12 12)⟩,⟨(R u84 Z1004 84),(R (R (R Z4873 u12 12) u76 76) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u107 107),(R Z5426 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u119 Z2658 119),Z5821,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4400,(R Z7555 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z4972,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1973 u118 118),(R Z5508 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2956 121),(R Z6791 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z611,Z4688,Z7782,Z611⟩,⟨(R (R Z1365 u28 28) u155 155),Z5234,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2105,Z5639,Z2105,Z2105⟩,⟨Z3390,Z6937,Z3390,Z3390⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1669 1),Z5349,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2412,Z5741,Z2412,Z2412⟩,⟨Z3756,Z7107,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4002 u12 12) u76 76),Z7158,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z4827 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5376,Z1724,Z1724⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z5769,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z269,Z4244,(R (R Z7360 u28 28) u116 116),Z269⟩,⟨Z1049,(R (R Z4894 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1837,(R Z5459 u91 91),Z1837,Z1837⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z5845,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R Z7646 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5025 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2033,Z5574,Z2033,Z2033⟩,⟨(R (R Z3069 u91 91) u107 107),Z6858,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z654,(R (R Z4741 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),Z5275,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2198 44),Z5668,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3489,(R Z6990 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4028 u12 12) u76 76),Z7232,(R u1 Z38 1)⟩,⟨Z897,(R (R Z4843 u12 12) u76 76),Z897,Z897⟩,⟨Z1754,Z5392,Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z5787,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4300,(R Z7447 u28 28),(R u7 Z309 7)⟩,⟨Z1082,Z4933,Z1082,Z1082⟩,⟨Z1894,(R (R Z5476 u91 91) u107 107),Z1894,Z1894⟩,⟨(R u119 Z2862 119),Z6713,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨Z457,Z4584,Z7706,Z457⟩,⟨(R u121 Z1268 121),Z5048,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z5607,Z2059,Z2059⟩,⟨(R u119 Z3257 119),Z6890,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z705,(R (R (R Z4775 u12 12) u76 76) u107 107),Z705,Z705⟩,⟨Z1583,Z5304,Z1583,Z1583⟩,⟨Z2313,Z5694,Z2313,Z2313⟩,⟨Z3547,(R Z7034 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u91 91),Z7280,(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z4861 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z5408,Z1782,Z1782⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5805 u107 107),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4347 u91 91),Z7506,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z4953 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5492 u91 91),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z6741,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R Z492 u76 76),Z4648,(R (R Z7752 u28 28) u116 116),(R Z492 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5206,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2079,Z5626,Z2079,Z2079⟩,⟨Z3357,Z6917,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4793 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5326 u91 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5722 u107 107),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4112,Z7320,(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R (R Z4877 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,(R Z5435 u91 91),Z1821,Z1821⟩,⟨Z2668,Z5826,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),Z4412,(R Z7591 u28 28),(R u7 Z344 7)⟩,⟨Z1196,Z4989,Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z5515,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6818,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4704,(R Z7794 u116 116),Z623⟩,⟨(R u84 Z1438 84),Z5242,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2128 121),Z5646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,(R Z6944 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z800,(R (R (R Z4809 u12 12) u76 76) u91 91),Z800,Z800⟩,⟨(R u65 Z1689 65),Z5358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z5750,Z2427,Z2427⟩,⟨Z3795,(R Z7118 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7131 u28 28),(R u1 Z6 1)⟩,⟨Z808,(R (R Z4814 u12 12) u76 76),Z808,Z808⟩,⟨(R u65 Z1700 65),(R Z5364 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2448 u107 107),(R Z5756 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4195 u91 91),(R Z7333 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4883 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1826 44),(R Z5441 u91 91),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2677,Z5833,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z4443,Z7606,(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z5008,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),Z5522,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z637,Z4724,Z7818,Z637⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5249 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2145,Z5652,Z2145,Z2145⟩,⟨Z3430,Z6962,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4011 u12 12) u76 76),Z7176,(R u65 Z27 65)⟩,⟨Z864,(R (R Z4832 u12 12) u76 76),Z864,Z864⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨(R (R Z2505 u108 108) u128 128),Z5774,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z290,Z4259,Z7370,Z290⟩,⟨Z1058,(R (R Z4899 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1857,(R Z5465 u91 91),Z1857,Z1857⟩,⟨(R u119 Z2761 119),Z5851,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4554 u107 107),(R Z7658 u116 116),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5034,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,Z5585,Z2042,Z2042⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6867 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4746 u12 12) u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R Z5283 u107 107),Z1558,Z1558⟩,⟨(R u44 Z2247 44),(R Z5677 u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3501,(R (R Z6999 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4038 u12 12) u76 76),(R Z7254 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R Z4848 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,Z5397,Z1760,Z1760⟩,⟨(R u121 Z2551 121),(R Z5794 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4316 u91 91),Z7458,(R u7 Z316 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z4939,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1920,(R Z5481 u91 91),Z1920,Z1920⟩,⟨(R u119 Z2868 119),Z6722,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4608 u107 107),Z7720,(R Z462 u12 12)⟩,⟨(R Z1282 u91 91),Z5054,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z5612,Z2068,Z2068⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4781 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u91 91),Z5311,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u110 Z2323 110),Z5705,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3610,Z7044,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4866 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,Z5416,Z1791,Z1791⟩,⟨Z2623,(R Z5812 u107 107),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z333 71),(R Z4364 u91 91),Z7533,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z4959 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1955 110),(R Z5498 u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2940 57),(R Z6762 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4664,(R (R Z7766 u28 28) u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1353,(R Z5214 u91 91),Z1353,Z1353⟩,⟨(R u57 Z2086 57),Z5631,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z6922 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z754,(R (R Z4798 u12 12) u76 76),Z754,Z754⟩,⟨(R (R Z1654 u94 94) u128 128),Z5342,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2396 110),Z5733,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3691,(R Z7080 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3976 u12 12) u76 76),Z7145,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4819 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5368,Z1706,Z1706⟩,⟨(R Z2452 u107 107),(R Z5760 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4215,Z7347,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R (R Z4887 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1830,(R Z5447 u91 91),Z1830,Z1830⟩,⟨(R Z2688 u20 20),Z5837,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z369 71),Z4456,Z7618,(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z5015,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),Z5550,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z646,Z4732,(R Z7835 u116 116),Z646⟩,⟨Z1484,Z5264,Z1484,Z1484⟩,⟨Z2171,Z5658,Z2171,Z2171⟩,⟨Z3446,(R Z6972 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4019 u12 12) u76 76),Z7199,(R u65 Z31 65)⟩,⟨Z882,(R (R Z4836 u12 12) u76 76),Z882,Z882⟩,⟨Z1741,(R Z5385 u107 107),Z1741,Z1741⟩,⟨(R u57 Z2518 57),Z5778,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,Z4276,Z7385,Z296⟩,⟨Z1072,(R (R Z4903 u12 12) u76 76),Z1072,Z1072⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5469 u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u119 Z2854 119),Z5859,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,Z7675,(R u65 Z430 65)⟩,⟨Z1232,Z5041,Z1232,Z1232⟩,⟨Z2052,Z5597,Z2052,Z2052⟩,⟨Z3211,(R Z6881 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z683,(R (R Z4750 u12 12) u76 76),Z683,Z683⟩,⟨Z1565,Z5291,Z1565,Z1565⟩,⟨(R u44 Z2254 44),Z5685,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3517,(R Z7007 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4043 u12 12) u76 76),(R Z7263 u116 116),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4853 u12 12) u76 76),Z908,Z908⟩,⟨Z1768,Z5401,Z1768,Z1768⟩,⟨Z2576,(R Z5798 u107 107),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z320 71),(R Z4329 u91 91),(R Z7472 u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4946,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1924,(R Z5485 u91 91),Z1924,Z1924⟩,⟨(R u119 Z2874 119),(R Z6729 u116 116),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z485,Z4624,(R Z7736 u28 28),Z485⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5195,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2072,(R Z5617 u107 107),Z2072,Z2072⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4786 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u91 91),(R Z5317 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2336,Z5711,Z2336,Z2336⟩,⟨Z3633,Z7054,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,Z7300,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1813 u107 107),(R Z5423 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,Z5817,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z4380,Z7549,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z4963 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z5504 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6781,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4668,Z7776,Z599⟩,⟨Z1361,(R Z5219 u91 91),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z5636,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z5346,Z1659,Z1659⟩,⟨Z2404,Z5737,Z2404,Z2404⟩,⟨Z3732,Z7095,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3992 u12 12) u76 76) u91 91),Z7152,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z4824 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R Z5373 u107 107),Z1718,Z1718⟩,⟨(R u44 Z2461 44),Z5766,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z261,Z4228,(R Z7356 u28 28),Z261⟩,⟨Z1046,(R (R Z4891 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1834,(R Z5454 u91 91),Z1834,Z1834⟩,⟨(R Z2692 u20 20),Z5841,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,Z7636,(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z5022 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5564,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z3045 121),(R Z6854 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z651,(R (R Z4738 u12 12) u76 76),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z5271,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2194 44),Z5665,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3470,(R Z6980 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4024 u12 12) u76 76),Z7224,Z35⟩,⟨(R u84 Z891 84),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1750,(R Z5389 u107 107),Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z5784,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4291,Z7428,(R u7 Z304 7)⟩,⟨Z1076,Z4929,Z1076,Z1076⟩,⟨Z1876,(R (R Z5473 u91 91) u107 107),Z1876,Z1876⟩,⟨(R u119 Z2858 119),Z5867,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z446,Z4576,Z7697,Z446⟩,⟨(R u57 Z1244 57),Z5045,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2056,Z5602,Z2056,Z2056⟩,⟨(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),Z6887,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4772 u12 12) u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1579,Z5297,Z1579,Z1579⟩,⟨Z2295,Z5690,Z2295,Z2295⟩,⟨Z3524,(R Z7020 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4048 u12 12) u76 76),Z7275,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4858 u12 12) u76 76),Z917,Z917⟩,⟨Z1776,Z5405,Z1776,Z1776⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5802 u107 107),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u91 91),Z7480,(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4950,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1937,(R Z5489 u91 91),Z1937,Z1937⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩,⟨⟨(R Z489 u76 76),Z4640,(R Z7743 u28 28),(R Z489 u76 76)⟩,⟨Z1317,Z5202,Z1317,Z1317⟩,⟨Z2076,(R Z5623 u107 107),Z2076,Z2076⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5321 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5718 u107 107),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3645,(R Z7058 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4100,(R Z7310 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1817 u107 107),(R Z5429 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2659,Z5822,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),Z4404,Z7567,(R u7 Z341 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z4976,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1977,Z5511,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6800,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,Z4691,Z7784,Z615⟩,⟨(R u84 Z1431 84),Z5239,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2117 121),Z5641,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z6939,Z3412,Z3412⟩⟩,⟨⟨Z787,(R (R (R Z4806 u12 12) u76 76) u91 91),Z787,Z787⟩,⟨(R u1 Z1672 1),Z5353,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z5742,Z2413,Z2413⟩,⟨Z3757,(R Z7108 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4004 u12 12) u76 76),Z7160,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z4828 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5377,Z1726,Z1726⟩,⟨(R u110 Z2482 110),Z5770,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨Z270,Z4248,Z7363,Z270⟩,⟨Z1051,(R (R Z4895 u12 12) u76 76),Z1051,Z1051⟩,⟨(R u44 Z1838 44),(R Z5460 u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),Z5846,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z405 1),Z4528,(R Z7647 u28 28),(R u1 Z405 1)⟩,⟨(R u84 Z1221 84),(R Z5026 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2035,Z5576,Z2035,Z2035⟩,⟨Z3071,(R Z6861 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z657,(R (R (R Z4742 u12 12) u76 76) u107 107),Z657,Z657⟩,⟨(R Z1499 u125 125),Z5276,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2207,Z5670,Z2207,Z2207⟩,⟨Z3491,(R Z6992 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4030 u12 12) u76 76),Z7241,(R u1 Z39 1)⟩,⟨Z899,(R (R Z4844 u12 12) u76 76),Z899,Z899⟩,⟨Z1755,Z5393,Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z5788,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4303,(R Z7450 u28 28),(R u7 Z310 7)⟩,⟨Z1088,Z4934,Z1088,Z1088⟩,⟨Z1897,(R (R Z5477 u91 91) u107 107),Z1897,Z1897⟩,⟨(R u119 Z2863 119),Z6715,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z458,(R Z4592 u107 107),Z7712,Z458⟩,⟨(R u121 Z1270 121),Z5049,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,(R Z5608 u107 107),Z2061,Z2061⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4776 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,Z5305,Z1588,Z1588⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5696,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z4068,(R Z7281 u116 116),Z88⟩,⟨(R Z941 u20 20),(R (R Z4862 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5409,Z1787,Z1787⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5806 u107 107),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4348 u91 91),Z7513,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z4955 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5493 u91 91),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6742,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z493,Z4652,(R Z7754 u28 28),Z493⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5208 u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2080,Z5627,Z2080,Z2080⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4794 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z5327,Z1637,Z1637⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5723 u107 107),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3663,Z7070,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4116,(R Z7322 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R (R Z4878 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,(R Z5436 u91 91),Z1822,Z1822⟩,⟨Z2669,Z5827,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z361 71),Z4419,(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨Z1197,Z4990,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z5516,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6820,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z625,Z4708,Z7797,Z625⟩,⟨(R (R Z1443 u76 76) u91 91),Z5243,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2131 u107 107),Z5648,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3422,Z6950,Z3422,Z3422⟩⟩,⟨⟨Z804,(R (R (R Z4810 u12 12) u76 76) u91 91),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5359,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,Z5752,Z2430,Z2430⟩,⟨Z3799,Z7119,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z7134 u28 28),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),(R (R Z4816 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5365,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2449 u107 107),(R Z5757 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4196 u91 91),Z7334,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4884 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1827 44),(R Z5442 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,Z5834,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),Z4447,Z7612,(R u71 Z366 71)⟩,⟨Z1206,Z5010,Z1206,Z1206⟩,⟨(R u71 Z2012 71),(R Z5523 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6837 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,Z4727,(R Z7821 u116 116),Z638⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5251,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u44 Z2151 44),(R Z5654 u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3441,Z6964,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u12 12) u76 76),(R Z7178 u28 28),(R u65 Z28 65)⟩,⟨Z869,(R (R Z4833 u12 12) u76 76),Z869,Z869⟩,⟨Z1738,(R Z5382 u107 107),Z1738,Z1738⟩,⟨Z2507,Z5775,Z2507,Z2507⟩⟩,⟨⟨Z292,Z4263,Z7371,Z292⟩,⟨Z1064,(R (R Z4900 u12 12) u76 76),Z1064,Z1064⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5466 u91 91),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5852,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4556 u107 107),Z7661,(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5036,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,Z5586,Z2044,Z2044⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6869,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4747 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z5284 u107 107),Z1560,Z1560⟩,⟨(R u44 Z2248 44),(R Z5678 u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3503,Z7001,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4040 u12 12) u76 76),Z7258,(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R Z4849 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,Z5398,Z1763,Z1763⟩,⟨Z2556,(R Z5795 u107 107),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),(R Z4319 u91 91),Z7462,(R u7 Z317 7)⟩,⟨Z1103,Z4941,Z1103,Z1103⟩,⟨Z1921,(R Z5482 u91 91),Z1921,Z1921⟩,⟨(R u119 Z2869 119),Z6724,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z472,(R Z4611 u107 107),(R Z7721 u116 116),Z472⟩,⟨Z1288,Z5055,Z1288,Z1288⟩,⟨Z2069,Z5613,Z2069,Z2069⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4782 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u91 91),Z5312,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u110 Z2326 110),Z5707,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3611,Z7046,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,Z7295,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z4867 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1792,Z5417,Z1792,Z1792⟩,⟨(R (R Z2639 u55 55) u179 179),(R Z5813 u107 107),(R (R Z2639 u55 55) u179 179),(R (R Z2639 u55 55) u179 179)⟩⟩,⟨⟨Z334,(R Z4367 u91 91),Z7539,Z334⟩,⟨(R u71 Z1161 71),(R Z4960 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z5499 u91 91),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6764,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4665,Z7769,(R (R Z541 u76 76) u107 107)⟩,⟨Z1355,(R Z5215 u91 91),Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z5632,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z6923,Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R (R Z4799 u12 12) u76 76) u91 91),Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5343 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2401,Z5734,Z2401,Z2401⟩,⟨Z3694,Z7083,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3984 u12 12) u76 76),Z7146,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4820 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5369,Z1712,Z1712⟩,⟨(R Z2453 u107 107),Z5761,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4216,Z7350,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z4888 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1831,(R Z5449 u91 91),Z1831,Z1831⟩,⟨(R Z2689 u20 20),Z5838,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4459,Z7620,(R u71 Z370 71)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5553 u107 107),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3032 57),Z6849,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R (R Z4734 u12 12) u76 76),(R Z7840 u116 116),Z647⟩,⟨Z1485,(R Z5268 u107 107),Z1485,Z1485⟩,⟨(R u110 Z2180 110),Z5659,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3447,Z6973,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u12 12) u76 76),Z7209,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z4837 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,(R Z5386 u107 107),Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z5779,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z297,Z4284,(R Z7386 u116 116),Z297⟩,⟨Z1073,Z4921,Z1073,Z1073⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5470 u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u119 Z2855 119),Z5862,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4563,(R Z7676 u116 116),(R u65 Z431 65)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2053,Z5598,Z2053,Z2053⟩,⟨(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z6884,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4768 u12 12) u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1566,Z5293,Z1566,Z1566⟩,⟨(R u44 Z2256 44),Z5686,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3519,Z7009,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u12 12) u76 76),Z7265,(R u65 Z65 65)⟩,⟨Z909,(R (R Z4854 u12 12) u76 76),Z909,Z909⟩,⟨Z1770,Z5402,Z1770,Z1770⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5799 u107 107),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4332 u91 91),Z7474,(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z4947,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,(R Z5486 u91 91),Z1925,Z1925⟩,⟨(R u119 Z2875 119),Z6731,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z486,Z4628,(R Z7738 u28 28),Z486⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5198,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2073,(R Z5618 u107 107),Z2073,Z2073⟩,⟨Z3326,Z6902,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4787 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u91 91),(R (R Z5318 u91 91) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2347 u125 125),Z5713,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3635,Z7055,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4092,Z7301,Z141⟩,⟨(R u84 Z1001 84),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,(R Z5424 u91 91),Z1814,Z1814⟩,⟨(R u119 Z2656 119),Z5818,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,Z7552,(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z4965 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 Z1965 110),(R Z5505 u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6782,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z602,Z4672,Z7779,Z602⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5221 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2100 57),Z5637,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3386,(R Z6930 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z5347,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2406,Z5738,Z2406,Z2406⟩,⟨Z3750,(R Z7097 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3996 u12 12) u76 76),Z7155,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z4825 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z5374,Z1720,Z1720⟩,⟨Z2463,Z5767,Z2463,Z2463⟩⟩,⟨⟨Z267,Z4236,(R Z7357 u28 28),Z267⟩,⟨Z1047,(R (R Z4892 u12 12) u76 76),Z1047,Z1047⟩,⟨(R u44 Z1835 44),(R Z5456 u91 91),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2719,Z5842,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),Z4508,Z7637,(R u1 Z392 1)⟩,⟨Z1217,(R Z5023 u107 107),Z1217,Z1217⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6856,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R (R Z4739 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z5272,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2195 44),Z5666,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3471,Z6983,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4026 u12 12) u76 76),Z7227,(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R (R Z4841 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1752,Z5390,Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z5785,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4292,Z7438,(R u7 Z305 7)⟩,⟨Z1077,Z4930,Z1077,Z1077⟩,⟨Z1877,(R (R Z5474 u91 91) u107 107),Z1877,Z1877⟩,⟨(R u119 Z2859 119),Z5871,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z447,Z4580,Z7699,Z447⟩,⟨(R u57 Z1245 57),Z5046,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,Z5604,Z2057,Z2057⟩,⟨(R u119 Z3254 119),Z6888,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4773 u12 12) u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1581,Z5299,Z1581,Z1581⟩,⟨Z2308,Z5691,Z2308,Z2308⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7276 u116 116),(R u65 Z69 65)⟩,⟨Z935,(R (R (R Z4859 u12 12) u76 76) u107 107),Z935,Z935⟩,⟨Z1777,Z5406,Z1777,Z1777⟩,⟨Z2596,(R Z5803 u107 107),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),(R Z4343 u91 91),(R Z7486 u116 116),(R u71 Z326 71)⟩,⟨Z1129,Z4951,Z1129,Z1129⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5490 u91 91),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2897,(R Z6738 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R Z490 u76 76),Z4642,(R Z7748 u28 28),(R Z490 u76 76)⟩,⟨Z1322,Z5203,Z1322,Z1322⟩,⟨Z2077,(R Z5624 u107 107),Z2077,Z2077⟩,⟨Z3353,Z6910,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4791 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5322 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5720 u107 107),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3647,Z7059,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4104,Z7313,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5433 u91 91),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z5823,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4408,Z7572,(R u7 Z342 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z4978,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u7 Z1981 7),(R Z5512 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4692,(R Z7785 u116 116),Z620⟩,⟨Z1433,Z5240,Z1433,Z1433⟩,⟨(R u121 Z2119 121),Z5642,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z6940,Z3413,Z3413⟩⟩,⟨⟨Z794,(R (R (R Z4807 u12 12) u76 76) u91 91),Z794,Z794⟩,⟨(R u1 Z1677 1),Z5355,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2425,Z5746,Z2425,Z2425⟩,⟨Z3793,Z7109,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4006 u12 12) u76 76),(R Z7161 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5378,Z1729,Z1729⟩,⟨(R u110 Z2484 110),Z5771,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z271,Z4251,Z7364,Z271⟩,⟨Z1053,(R (R Z4896 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1845,(R Z5462 u91 91),Z1845,Z1845⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z5848,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z415 65),Z4540,(R (R Z7650 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1222,(R Z5028 u107 107),Z1222,Z1222⟩,⟨Z2036,Z5578,Z2036,Z2036⟩,⟨(R u44 Z3079 44),Z6863,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z663,(R (R Z4743 u12 12) u76 76),Z663,Z663⟩,⟨Z1553,(R Z5278 u107 107),Z1553,Z1553⟩,⟨(R u44 Z2243 44),(R Z5673 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3495,(R Z6993 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4031 u12 12) u76 76),Z7242,(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R (R Z4845 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z5394,Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R Z5789 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4304,(R (R Z7451 u28 28) u116 116),(R u7 Z312 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z4936,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1903,(R (R Z5478 u91 91) u107 107),Z1903,Z1903⟩,⟨(R u119 Z2864 119),Z6716,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z459,(R Z4594 u107 107),Z7715,Z459⟩,⟨(R u121 Z1271 121),Z5050,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z5609,Z2062,Z2062⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4777 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,Z5306,Z1589,Z1589⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5701,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3606,Z7038,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,Z7284,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4863 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5807 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4352 u91 91),Z7516,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z4956 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z5494 u91 91),Z1951,Z1951⟩,⟨(R u119 Z2914 119),Z6745,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z514 u12 12),Z4658,(R Z7756 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5209 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2081,Z5628,Z2081,Z2081⟩,⟨Z3372,Z6919,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4795 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z5330,Z1638,Z1638⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5724 u107 107),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3670,Z7073,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4120,Z7323,(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4880 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1823 44),(R Z5437 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2671,Z5829,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z4420,(R (R Z7595 u28 28) u116 116),(R u71 Z362 71)⟩,⟨Z1202,Z5000,Z1202,Z1202⟩,⟨(R u7 Z1992 7),Z5518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4712,Z7798,Z628⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z3425,Z6951,Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),Z5361,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,(R Z5753 u107 107),Z2435,Z2435⟩,⟨Z3800,Z7122,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35068 ok35068)
