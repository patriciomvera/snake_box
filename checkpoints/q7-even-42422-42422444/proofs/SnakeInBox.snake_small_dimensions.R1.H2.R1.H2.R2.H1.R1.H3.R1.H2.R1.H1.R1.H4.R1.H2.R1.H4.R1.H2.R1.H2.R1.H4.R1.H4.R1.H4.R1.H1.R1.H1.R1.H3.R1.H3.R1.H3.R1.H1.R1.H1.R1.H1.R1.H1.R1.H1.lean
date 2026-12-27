import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913685262712860) (lf 107759119417412) (lf 57349)) (node (lf 123708011454621) (lf 8043744272225569259548) (lf 123708011454621) (lf 123708011454621)) (node (lf 125357748953220) (lf 1026930674659786824) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507124990128) (lf 138000521297968) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13490004101) (lf 9060384844) (lf 13490004101) (lf 13490004101)) (node (lf 11812520072) (lf 12080627764) (lf 11812520072) (lf 11812520072)) (node (lf 101553310987325458780586000) (lf 1117015860944044116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640382) (lf 855758702970912776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422724115) (lf 774702707247513624) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672337) (lf 981884780365316150) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826911) (lf 1117024657439916144) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 6125012669280108625942) (lf 3178789) (lf 3178789))) (node (node (lf 88520954912905) (lf 6715389547731715719196) (lf 88520954912905) (lf 88520954912905)) (node (lf 12684992669) (lf 1032276) (lf 12684992669) (lf 12684992669)) (node (lf 130857387704486) (lf 1130493676758532122) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375461) (lf 7231979450987862016036) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597573) (lf 864791193073483830) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1080949680932519964) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 136347495596108) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 1130511271360757822) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 125353654517844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1026919677798481972) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704818709) (lf 136347898544212) (lf 5704818709) (lf 5704818709)) (node (lf 3293443) (lf 5903651734897633214476) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 9150548930943806783542) (lf 12953460881) (lf 12953460881)) (node (lf 123160269373654) (lf 137997836746760) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260721) (lf 111060741341206) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 12819284142) (lf 15301689444) (lf 12819284142) (lf 12819284142)) (node (lf 13282196226605860028488) (lf 1130500274231050272) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408241) (lf 91266445082662) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 688139) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 11543593004) (lf 12148121765) (lf 12148121765)) (node (lf 113263322349706) (lf 1026943867054456908) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800663) (lf 138004682096710) (lf 8523800663) (lf 8523800663))) (node (node (lf 647199) (lf 1080987065200279648) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 8855464075059188760628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430052505) (lf 1008926170412744794) (lf 14430052505) (lf 14430052505)) (node (lf 3195149) (lf 104463000387596) (lf 3195149) (lf 3195149))) (node (node (lf 810733705035423890) (lf 1026904284635693080) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 7181492323) (lf 137998105182220) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 720660609754202138) (lf 3195205) (lf 3195205))) (node (node (lf 846764701413228692) (lf 126454307012636) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595480224) (lf 1008911876090331200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856897071) (lf 137999715713060) (lf 62129856897071) (lf 62129856897071)) (node (lf 3187075) (lf 107764890763326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 105558753935367) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8855473077860397006892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1117024657037197388) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 7010483398720960593928) (lf 25233924200) (lf 25233924200))) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 8855473106447699329120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7010483405318030360596) (lf 3227927) (lf 3227927))) (node (node (lf 7896026202252887867526) (lf 9150566928849641881624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512780695877238806) (lf 14630469708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1099008066820260004) (lf 1130488178931875862) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260753) (lf 855771894828744736) (lf 3260753) (lf 3260753))) (node (node (lf 35736342732825) (lf 1008892084881031196) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 981894675969966152) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957436039342) (lf 1130500274902138922) (lf 131957436039342) (lf 131957436039342)) (node (lf 83571944030232) (lf 13556645962) (lf 83571944030232) (lf 83571944030232))))) (node (node (node (node (lf 548869) (lf 963864887317676076) (lf 111057654333510) (lf 548869)) (node (lf 1008894837687255184) (lf 981870489130188828) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217785703672605851654) (lf 1035937873914544200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 16443277380) (lf 974947) (lf 974947))) (node (node (lf 13490135177) (lf 123154362794060) (lf 13490135177) (lf 13490135177)) (node (lf 58826892337187) (lf 8265006135112823734324) (lf 58826892337187) (lf 58826892337187)) (node (lf 5839167571) (lf 1080989262411497556) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 74773770665992) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 8486313005409049673752) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 100062672289846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690001951) (lf 1130488177992351752) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 6125039690877872898070) (lf 3211559) (lf 3211559))) (node (node (lf 720660063086346376) (lf 98966515908636) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 14362329174) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129454243941) (lf 16442933274) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539301) (lf 96768163708966) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 963870384875814966) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 810742499382820908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1026938369496236108) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136196747268) (lf 136348502523988) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510409228) (lf 98964502839348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12618104422856248672278) (lf 981902373625217110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 7010483400919983849484) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 864774696976515096) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 8486529194683838267446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 130851950936086) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 7896026204447548293148) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 15435907174) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545428901930) (lf 137999447277600) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391859) (lf 11409080362) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 15033524320) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 94563637755948) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 1117015860944044108) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 9150620987438333214772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950489) (lf 1026940568922259546) (lf 16711950489) (lf 16711950489)) (node (lf 3326221) (lf 9395896332) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 83571340050456) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 131954281152576) (lf 103915996995749) (lf 103915996995749)) (node (lf 15369789603) (lf 1130491477332590612) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 10335617050) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 864776895999770652) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1035933474257272896) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833839) (lf 1130534359360454692) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 122058542137406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 9150666019036560490540) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 1035945568885194836) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 91268592222216) (lf 2105595) (lf 2105595))) (node (node (lf 3288604689) (lf 702645110390882328) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 12214845494) (lf 11745452199) (lf 11745452199)) (node (lf 1126021967331803290) (lf 1080987064327864416) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 93468420816916) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768341) (lf 1008889887871205400) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 868428) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 87967910117408) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293657) (lf 1080949679992700956) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128261) (lf 981894675970031688) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129856913489) (lf 1130514568553513002) (lf 62129856913489) (lf 62129856913489)) (node (lf 1026904286984699928) (lf 15972810832) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 286739) (lf 98965106819124) (lf 130849266532422) (lf 286739)) (node (lf 1335331) (lf 8855446047466539712540) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1080973870188331080) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 16845979722) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 136348502523980) (lf 352267) (lf 352267)) (node (lf 10994736874783047434250) (lf 900818887158333492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1080990361923141716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248821441) (lf 5903633720499123699724) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 981884780365381686) (lf 12953460911) (lf 12953460911)) (node (lf 105784551419033653416149022) (lf 1130496974085505032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 720658409120333846) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 810733700471226396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672815) (lf 131956025983066) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243913) (lf 137999044624410) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309929) (lf 111061815083046) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 1080963975187660854) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 819749695819005996) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 117656200593484) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 134703328313412) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 1035945571099918422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119232770189) (lf 1080962874132299828) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716439) (lf 8486511197877514797142) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 720652913172807692) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190675) (lf 900803493458673688) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405347) (lf 1035927978309894198) (lf 3691405347) (lf 3691405347)) (node (lf 6510223393) (lf 1130494775330652172) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 855766399552307222) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397517) (lf 819740901202378780) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 16643981418) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676909) (lf 137999447556128) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 882798992432857130) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 1138794) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 94566456328236) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 1080989262411497548) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781975) (lf 138003608305758) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433735) (lf 1080990361923141639) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 136354475983000) (lf 1035947769519194202) (lf 136354475983000) (lf 136354475983000)) (node (lf 3260687) (lf 855760899712466956) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 1080947480969510936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574676) (lf 13422461000) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876069) (lf 16442884116) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 765699902952259616) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 8043681221830785957916) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 69826438291503) (lf 16845684774) (lf 69826438291503) (lf 69826438291503)) (node (lf 100064618266635) (lf 111063828348996) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1368199) (lf 963880280480464968) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 8412535051706494795828) (lf 11879637157) (lf 11879637157)) (node (lf 130856783569098) (lf 1035947767908483156) (lf 130856783569098) (lf 130856783569098)) (node (lf 2105581) (lf 111059801817096) (lf 2105581) (lf 2105581))) (node (node (lf 10805715085) (lf 8855139800492854706200) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8043645207327418089526) (lf 16040452263) (lf 16040452263)) (node (lf 745549) (lf 1080989262411546724) (lf 745549) (lf 745549)) (node (lf 3277083) (lf 9932685332) (lf 3277083) (lf 3277083))) (node (node (lf 1261025489527685140) (lf 9150611964845915668504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1107986125593821334) (lf 14362001492) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61029808365639) (lf 1130507970141470742) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490135) (lf 7010510435711887654948) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972919820304) (lf 981870486714220572) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115941660810297348) (lf 109959619182664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1657386792662138960) (lf 1130534359763107882) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 83571944439832) (lf 882809985267433534) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1106053) (lf 1026919677798285319) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 125351037141068) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 2007144) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 123154362794068) (lf 1400971) (lf 1400971)) (node (lf 94569476931722) (lf 900818889976905780) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569923) (lf 136347495776340) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 10201169944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 100062672355382) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 93468555034646) (lf 3522861) (lf 3522861))) (node (node (lf 85772310036618) (lf 8855247889082935050268) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 15033253984) (lf 105565935550638) (lf 105565935550638)) (node (lf 66527500738633) (lf 137999044902938) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 130853024677926) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 622599) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 11543347244) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 119853881704524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 16442327110) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 119856096428122) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 981883681927544884) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101255881) (lf 1035945570495938646) (lf 15101255881) (lf 15101255881)) (node (lf 3260681) (lf 93467883945996) (lf 3260681) (lf 3260681))) (node (node (lf 99516071190661) (lf 900803496814116888) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 12885524544) (lf 12148170899) (lf 12148170899)) (node (lf 140752589668512) (lf 16845471756) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440961) (lf 909809593470238742) (lf 3440961) (lf 3440961))) (node (node (lf 88521223348365) (lf 10469605404) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 900825483691229248) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826572574827) (lf 1130500274499485732) (lf 69826572574827) (lf 69826572574827)) (node (lf 3449251) (lf 11811733552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 981879285223211052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 1080990361923141708) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 82472499068936) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 126452293746699) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 6376087627) (lf 8855464099248444571744) (lf 6376087627) (lf 6376087627)) (node (lf 3227925) (lf 82473304375316) (lf 3227925) (lf 3227925))) (node (node (lf 118209782161559) (lf 8265105198911463276568) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 1603336999258325028) (lf 1130514567077117972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 10738073632) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 900805695837372444) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1035933475868033088) (lf 15235375299) (lf 15235375299)) (node (lf 132507192058031) (lf 137999850012710) (lf 132507192058031) (lf 132507192058031)) (node (lf 774702707851493400) (lf 655430) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 9740205138888510980100) (lf 1035937874518523976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 12080283700) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192781) (lf 1026943867054456916) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941693) (lf 130851011411976) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 900819986669961270) (lf 35737416622125) (lf 35737416622125)) (node (lf 794653) (lf 9150666050922397696102) (lf 794653) (lf 794653)) (node (lf 3211553) (lf 9932963860) (lf 3211553) (lf 3211553))) (node (node (lf 10268893333) (lf 1035911485635477528) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 15435874388) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 1130525562327777302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 104464611000356) (lf 3277151) (lf 3277151))) (node (node (lf 106113677893785) (lf 85769021194268) (lf 106113677893785) (lf 106113677893785)) (node (lf 109964384813188) (lf 8412724213885960978504) (lf 109964384813188) (lf 109964384813188)) (node (lf 132507192107185) (lf 138000521019440) (lf 132507192107185) (lf 132507192107185)) (node (lf 900805696441352220) (lf 104458973921342) (lf 900805696441352220) (lf 900805696441352220)))))) (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 909834883848290372) (lf 90117)) (node (lf 123708011454617) (lf 8855401011470265925660) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 1035937872572366920) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011731837104) (lf 1130534360165761072) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268844169) (lf 9328820300) (lf 10268844169) (lf 10268844169)) (node (lf 11812503688) (lf 864790089602433076) (lf 11812503688) (lf 11812503688)) (node (lf 101553901283135817486237712) (lf 123153758814292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884563509310) (lf 882780300735184904) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5570207763) (lf 7379508360984463310872) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446929) (lf 1008906378532192310) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 84672461881366) (lf 3227941) (lf 3227941))) (node (node (lf 10805780629) (lf 774704902915325980) (lf 10805780629) (lf 10805780629)) (node (lf 864795044384964764) (lf 119861129461846) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135255434215590) (lf 1130494776270176282) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391845) (lf 855774093852000292) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138823) (lf 900819990092513334) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1116978477951549468) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 8456405068) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056403) (lf 138001460543550) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 126452897726548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1035926877187440692) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 8265123247394833252438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 131951596797976) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 963870384271835190) (lf 16174817457) (lf 16174817457)) (node (lf 123160269373646) (lf 137997836943368) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309873) (lf 10066984982) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 7379517370382741323804) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 131956697071716) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 16442982432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 1071947978162110502) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 1138772) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 11543756844) (lf 11611185285) (lf 11611185285)) (node (lf 119860593516682) (lf 1035951066443415628) (lf 119860593516682) (lf 119860593516682)) (node (lf 8523800631) (lf 138002265931850) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 123154631475296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 9150611980239078457396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711868569) (lf 8855446081551400173658) (lf 16711868569) (lf 16711868569)) (node (lf 3244301) (lf 107761535320076) (lf 3244301) (lf 3244301))) (node (node (lf 810731505810817156) (lf 1035911484024651800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856932) (lf 125357211287616) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181459523) (lf 1130525561656688652) (lf 7181459523) (lf 7181459523)) (node (lf 3227973) (lf 91269800181786) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413228684) (lf 10469851164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231053472) (lf 1026926274868248640) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 69826572574767) (lf 1130514568150859812) (lf 69826572574767) (lf 69826572574767)) (node (lf 3219847) (lf 12751257662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 105562176651328) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 9150620983040286703660) (lf 12282290339) (lf 12282290339)) (node (lf 7449731147) (lf 131949851967564) (lf 7449731147) (lf 7449731147)) (node (lf 17249018103) (lf 720650711867850760) (lf 17249018103) (lf 17249018103))) (node (node (lf 2214731785) (lf 7084252369413516525592) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 12214681654) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 1035951068054077536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 720657311219318804) (lf 3277079) (lf 3277079))) (node (node (lf 963870386017198214) (lf 981868290106933272) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841255) (lf 15033172044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1099004218327990436) (lf 1130491477466808342) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293521) (lf 7453340377673756033056) (lf 3293521) (lf 3293521))) (node (node (lf 53328528777241) (lf 1026906483658948636) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 1008916274136842312) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080995317645164718) (lf 16845717546) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83571944095768) (lf 13556842570) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 155659) (lf 1116987274648551468) (lf 122052099571782) (lf 155659)) (node (lf 1008911880453062808) (lf 8412724189696705167388) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848774) (lf 1080973869248757832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 2007110) (lf 811059) (lf 811059))) (node (node (lf 7379382255801213173892) (lf 125351037075463) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 8412580087702768582708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933443) (lf 1117018059967332436) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 999873891047030792) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 8855247886883911794712) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 1080963973643862070) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825364451415) (lf 1130491476527284232) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 87970996813846) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 123159932829786) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 16845586458) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 104464745218086) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1035945568885194828) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 138001460822078) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 9060728916) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1026919677798547508) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419007622332438) (lf 8855419057754612645974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 720652910891106316) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 8043645190834743672856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 8855464076158700388406) (lf 1466419) (lf 1466419)) (node (lf 6510338129) (lf 1130488178260787212) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 7453340372176197894166) (lf 3522869) (lf 3522869))) (node (node (lf 2214830101) (lf 8264961085922410414108) (lf 2214830101) (lf 2214830101)) (node (lf 1441187619047604256) (lf 131956831289446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630361895557480490) (lf 1130514567882424352) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424627) (lf 111062083518506) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 981879282807177260) (lf 15369281669) (lf 15369281669)) (node (lf 5436448843) (lf 123153758814284) (lf 5436448843) (lf 5436448843)) (node (lf 16712130791) (lf 138003608223824) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1035926878798266420) (lf 1433647) (lf 1433647)) (node (lf 16711753881) (lf 1026940570264436826) (lf 16711753881) (lf 16711753881)) (node (lf 3162383) (lf 9396092940) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 981868287690965016) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 136352327729216) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504007363) (lf 1130494775867523092) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 8191210137324945391642) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 7896071240443822080028) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1080969471202066496) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324303) (lf 1130496976098770982) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 12751536190) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 109960223096904) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 1080958477025542188) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 1080981565829988436) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 104462731952136) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 8264843990133075312664) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 7379562420672666271798) (lf 12819226795) (lf 12819226795)) (node (lf 1126020317460381850) (lf 8855473108646722584676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162395) (lf 96766955749396) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 8486529178191163850776) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 16107044940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029942616135) (lf 1130500273559961622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 8781559994178788212768) (lf 3391829) (lf 3391829))) (node (node (lf 87045020344130017658339344) (lf 1116978477548535836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 1008916274136907848) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856913457) (lf 138000118448170) (lf 62129856913457) (lf 62129856913457)) (node (lf 1035911486239457304) (lf 14899019870) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 548883) (lf 98965375254580) (lf 111057654382666) (lf 548883)) (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1117002667207360584) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 2007120) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 9329164364) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8412616116499787612212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 1117019159478976596) (lf 14698602707) (lf 14698602707)) (node (lf 1157561459784024256) (lf 7010438364923710062604) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14161207443) (lf 8412535036313332006936) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1008906378532257846) (lf 16174686383) (lf 16174686383)) (node (lf 105785658228184424664121374) (lf 1130500272620437512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 8191075027137100775446) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033204142090) (lf 8264952078723155656732) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 69823216672799) (lf 136354072559706) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755017) (lf 1130514567479771162) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 11140726822) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 1116992772206690358) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 819749697295401004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 1008926169741606988) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 138001863196740) (lf 2007221) (lf 2007221))) (node (node (lf 774698310208405636) (lf 1035945568885194763) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 1116991671688134708) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967038103) (lf 8855446079352376918102) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 8781370831999322030092) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 900803493995544600) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 100064014712886) (lf 3691405331) (lf 3691405331)) (node (lf 17248821471) (lf 1130496974353940492) (lf 17248821471) (lf 17248821471)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119))) (node (node (lf 103914654638235) (lf 8855256896282189807644) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 1032298) (lf 106115691323553) (lf 106115691323553)) (node (lf 131957302001836) (lf 1130534359092019232) (lf 131957302001836) (lf 131957302001836)) (node (lf 3375481) (lf 93465468256298) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 16107044871) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1008900880974118956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448781) (lf 1117018059967332428) (lf 5436448781) (lf 5436448781)) (node (lf 16577781943) (lf 1130534363252768862) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1080990363466727526) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 136353804779672) (lf 1080983764853407834) (lf 136353804779672) (lf 136353804779672)) (node (lf 3293455) (lf 855760901994168332) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546404981246148614) (lf 1116976278525345816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 125357748158536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57731139018789) (lf 16845537300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 104464342564896) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 8265042150715703230492) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1026926275271098432) (lf 14161584323) (lf 14161584323)) (node (lf 110620845065368920025317422) (lf 1130507971215212582) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9060384779) (lf 13153992772) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 1122313) (lf 981894678989979720) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 105565196386356) (lf 11208532105) (lf 11208532105)) (node (lf 62127843434569) (lf 1080983764853276756) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105533) (lf 9127460872) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 9150287705672744402968) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8265006136212335362102) (lf 16040583343) (lf 16040583343)) (node (lf 745501) (lf 9150666049822886068324) (lf 745501) (lf 745501)) (node (lf 3293467) (lf 111060607123476) (lf 3293467) (lf 3293467))) (node (node (lf 1261021641035644936) (lf 1026904286380720152) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1107989974220062870) (lf 14630469716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61029808136231) (lf 137998776188950) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 93469494558756) (lf 3162463) (lf 3162463))) (node (node (lf 87046201075363972919787536) (lf 1008892084881096732) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 8486484168583169130568) (lf 125907571876035) (lf 125907571876035)) (node (lf 1657386792662138928) (lf 16443113520) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 810733703893778460) (lf 882809985938522174) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 1138821) (lf 1026919677798285323) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1035913684658733084) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 126450682986572) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 2056296) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 125351037140999) (lf 1663115) (lf 1663115)) (node (lf 95668988559498) (lf 98961684267060) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 8456585300) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 675616915288408076) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 10201235480) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 1080963973643927606) (lf 16174686381) (lf 16174686381)) (node (lf 123710025162959) (lf 137997836664840) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 104463671476246) (lf 3178801) (lf 3178801))) (node (node (lf 119857237680266) (lf 9150395794262824747036) (lf 119857237680266) (lf 119857237680266)) (node (lf 12886466742) (lf 131956428636256) (lf 12886466742) (lf 12886466742)) (node (lf 66528037642313) (lf 1130534358689366042) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162479) (lf 882796793409601574) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 622603) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 11543412780) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 1080983764853276748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 16844980294) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1026943869671735392) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 8412724202890844700724) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950551) (lf 1080981566769725526) (lf 16711950551) (lf 16711950551)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626117) (lf 83568521478168) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 12885590080) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 6125039693076896153626) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638229) (lf 10469670940) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305052832) (lf 900825484228100160) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129856929871) (lf 16443015204) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 11812012080) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 900825483422728203) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 1117019159478976588) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 8191029983444245594120) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 131948912394251) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 6376087579) (lf 9150612004428334268512) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 84672327663636) (lf 3277077) (lf 3277077))) (node (node (lf 118209782145171) (lf 8412679151501408124952) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 13422805064) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727093284) (lf 137998642053140) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178833) (lf 122056528871456) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 85767544733724) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 105561572851776) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131957436235982) (lf 1130525563401519142) (lf 131957436235982) (lf 131957436235982)) (node (lf 810731504870522904) (lf 14898937926) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9740205143287027277830) (lf 1080973870792310856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11812520100) (lf 123157382692916) (lf 11812520100) (lf 11812520100)) (node (lf 62128917192777) (lf 1035951066443415636) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153058959936815292) (lf 7231979435594699227144) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1204243) (lf 774702704428941336) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 900819989488533558) (lf 62125695688749) (lf 62125695688749)) (node (lf 696397) (lf 1117019159881777254) (lf 696397) (lf 696397)) (node (lf 3244321) (lf 130851816718356) (lf 3244321) (lf 3244321))) (node (node (lf 88520954929289) (lf 9150666008041444212760) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559197) (lf 868436) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941351) (lf 137998776467478) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 11006427172) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938201) (lf 1080949679992766492) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026930679425286276) (lf 8486529204579442917448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419363505) (lf 1130514568956166192) (lf 141303419363505) (lf 141303419363505)) (node (lf 85770967351324) (lf 104460584534078) (lf 85770967351324) (lf 85770967351324)))))) (node (node (node (node (node (lf 155653) (lf 819749699241558060) (lf 107759119499332) (lf 155653)) (node (lf 123708011454609) (lf 8486484144393913319452) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687883331) (lf 8855473093253559795784) (lf 56630687883331) (lf 56630687883331)) (node (lf 140753663541424) (lf 16443228222) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 110511187435657) (lf 117656804573260) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 864790090139303988) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 1035953265466703956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 14093884494345342271550) (lf 999873890375745544) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1812127763) (lf 810731501447970840) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1026920777310109750) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701915) (lf 1130484879457419272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7010456384819777716246) (lf 3309861) (lf 3309861))) (node (node (lf 10268876937) (lf 774704903452196892) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 135255904018598) (lf 1130496975293464602) (lf 135255904018598) (lf 135255904018598)) (node (lf 3457381) (lf 8781505953182282924068) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 100064618446902) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 810742496027377708) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 981902372551442508) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 126450682986507) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 98963160662068) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 6272613637970259607564) (lf 3326211) (lf 3326211))) (node (node (lf 29138736029701) (lf 136349643374616) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686353) (lf 8486484158687564480566) (lf 16174686353) (lf 16174686353)) (node (lf 123160269340878) (lf 1130534357481406472) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326257) (lf 122055857782806) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 819740899189112860) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 136354743648356) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098570) (lf 16845635616) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 96768432144426) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 14362402902) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 864785692092792876) (lf 15369347237) (lf 15369347237)) (node (lf 119860392116362) (lf 123152416637004) (lf 119860392116362) (lf 119860392116362)) (node (lf 7986798679) (lf 1130525565817438282) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 1035953267681312868) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1026919679543509044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950537) (lf 9150593986731289870426) (lf 16711950537) (lf 16711950537)) (node (lf 3260685) (lf 9395814412) (lf 3260685) (lf 3260685))) (node (node (lf 810733704834072708) (lf 83569997873176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856916) (lf 126456722931776) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504023779) (lf 1130534357749841932) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 104463939911706) (lf 3342661) (lf 3342661))) (node (node (lf 846763051944411276) (lf 131951865233436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620096835744) (lf 1116998268757835840) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 69826438324327) (lf 137999715794980) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 111063425695806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 963875882433953856) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 1080958476085968940) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 136347898544204) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477940) (lf 8191075019440519381000) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3288473609) (lf 7379400274593406222360) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 1126021967331868874) (lf 1080987063388291168) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 90169885884436) (lf 3293463) (lf 3293463))) (node (node (lf 963870385950048390) (lf 8412724187497681911832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 15301640268) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003074083391570215076) (lf 1130493676490096662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 855771895499833376) (lf 3342673) (lf 3342673))) (node (node (lf 35736342700049) (lf 1035913683047907356) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 1080973869248512072) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407076245678) (lf 1130507971483648042) (lf 131407076245678) (lf 131407076245678)) (node (lf 963853892201398296) (lf 130855440597066) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286731) (lf 819754097288069172) (lf 6979977286) (lf 286731)) (node (lf 1008911880453062800) (lf 8486511165991677591580) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 109959619362888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 2056262) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 125351037075467) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8486367063997741006900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 125352782102612) (lf 5839151171) (lf 5839151171)) (node (lf 17248952545) (lf 81373255860236) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161191059) (lf 9150395792063801491480) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 100064014467126) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 69825364418639) (lf 1130493675550572552) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 7010483406417541988374) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 7379508363183486566428) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956079) (lf 126458467762266) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273498697) (lf 1130507970409906202) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 107763280150566) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 1026920779659116598) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 7084369473998944649260) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 117654858416204) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 1103512763341062206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 9329164372) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1035926877187506228) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038163) (lf 981902374967394390) (lf 14967038163) (lf 14967038163)) (node (lf 3514795) (lf 7453205258689818394636) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 8265006119719660945432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 1026920779055136822) (lf 3691421747) (lf 3691421747)) (node (lf 6510338081) (lf 1130491476795719692) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 855766397941694486) (lf 3359031) (lf 3359031))) (node (node (lf 2214830093) (lf 8412535038512355262492) (lf 2214830093) (lf 2214830093)) (node (lf 175926222913568) (lf 15436071014) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 137999447359520) (lf 16175177957) (lf 16175177957)) (node (lf 3473779) (lf 11409358890) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630814725) (lf 15301640203) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 1008900880974053420) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 1035953265466703948) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 16845176912) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 136354475983048) (lf 1035947768177016922) (lf 136354475983048) (lf 136354475983048)) (node (lf 3211535) (lf 130851279847436) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 1026904284635758616) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 12885934144) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 91270202834976) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 900805692481929244) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1116998268757901376) (lf 5570601027) (lf 5570601027)) (node (lf 69826438324271) (lf 1130500274633703462) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473791) (lf 130854635290686) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 109960491532360) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 1116987274044571692) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 1008926169741606996) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 107761266884616) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 8412417942723020161048) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 864791189114060854) (lf 16040452267) (lf 16040452267)) (node (lf 794715) (lf 9150621013826612281444) (lf 794715) (lf 794715)) (node (lf 3195163) (lf 104463537258516) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 1026904285038542872) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161190) (lf 16643981388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 61029942616103) (lf 16442900502) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 1071944679627030560) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 85770363306012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 1035937872303784008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856716849) (lf 1130525563669954602) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080947482513244184) (lf 130856782774366) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 548899) (lf 98965106884660) (lf 122052770775120) (lf 548899)) (node (lf 2885984291) (lf 1026906484061798428) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 119852807913548) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 2056272) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 117656804573268) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 8855337974269622157364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 126452293746772) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 1026920777310175286) (lf 132504104607919) (lf 132504104607919)) (node (lf 105785658228184424395685918) (lf 16442785800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 90170020102166) (lf 3309867) (lf 3309867))) (node (node (lf 10404368998033136959498) (lf 8412526031313100505116) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 14630764634) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66528037642341) (lf 137999044706330) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391851) (lf 122056931524646) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 100064618856502) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 819749698637578284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1026940568519524428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 134703328395332) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 1117010364392734806) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 98964502904884) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577650839) (lf 1026938371241181270) (lf 16577650839) (lf 16577650839)) (node (lf 3211529) (lf 738667311682322444) (lf 3211529) (lf 3211529))) (node (node (lf 86321931657349) (lf 8412616101106624823320) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 1080963974583681078) (lf 12282405043) (lf 12282405043)) (node (lf 15101321377) (lf 1130500272888872972) (lf 15101321377) (lf 15101321377)) (node (lf 3309887) (lf 882787995705966614) (lf 3309887) (lf 3309887))) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 16107159664) (lf 141300197744801) (lf 141300197744801)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 1071950177185366058) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 94565114216492) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 125352782102604) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 138004682096744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 12214435894) (lf 3154468903) (lf 3154468903)) (node (lf 136354475868312) (lf 119855224012890) (lf 136354475868312) (lf 136354475868312)) (node (lf 3326223) (lf 76972793839628) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 83571340115992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 126457259802696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1603338648727339076) (lf 1130507970007253012) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 10737991712) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 8855337961075482624028) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8855464081656258527296) (lf 15235326147) (lf 15235326147)) (node (lf 110621361578709332567638062) (lf 137999849930790) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 702645113813434392) (lf 13154189380) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 9739988966106397196292) (lf 1008916276754251848) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 109963242962996) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192783) (lf 1117012562409111636) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007277) (lf 122054918258696) (lf 2007277) (lf 2007277))) (node (node (lf 10805715081) (lf 702645113209454616) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 8412580088802280210486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794709) (lf 1117019159479009382) (lf 794709) (lf 794709)) (node (lf 3326235) (lf 9932767252) (lf 3326235) (lf 3326235))) (node (node (lf 88520954929301) (lf 8855473066865280729112) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 15033172052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798918) (lf 1130514567211335702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 765702103586127908) (lf 3211615) (lf 3211615))) (node (node (lf 87046201075363972785569808) (lf 1026906483659014172) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907571875973) (lf 981894677043822664) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792661942320) (lf 16845766704) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 10469212167) (lf 882809987549134910) (lf 10469212167) (lf 10469212167))))) (node (node (node (node (lf 1204357) (lf 1116991672695062580) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 85770363551772) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 7114227788) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 16443621486) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 125353386082388) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 981883680853688372) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 1117024657037197396) (lf 5704933445) (lf 5704933445)) (node (lf 3252619) (lf 675616916899020812) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029715) (lf 119856968712216) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 100064014532662) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245099727) (lf 1130514566271811592) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 107762206408726) (lf 3211569) (lf 3211569))) (node (node (lf 981870491076804746) (lf 810733703289798684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466734) (lf 15033417824) (lf 12886466734) (lf 12886466734)) (node (lf 13282160193960349040712) (lf 1130494776672829472) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3285391) (lf 91266445000742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 1138764) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1117012562409111628) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147447) (lf 138003608223814) (lf 8121147447) (lf 8121147447))) (node (node (lf 253959) (lf 1035951068658057312) (lf 253959) (lf 253959)) (node (lf 130303739076749) (lf 8855446060660679245876) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255833) (lf 8412724223781565628506) (lf 15101255833) (lf 15101255833)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 6641530511650192507012) (lf 981868287690899480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 137998105100300) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 119857237147676) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151792) (lf 105558754033728) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 62129856929839) (lf 16845668388) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506553) (lf 96764003139632) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 105558217064455) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 9150593961442522431532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 126452293746764) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 6125039683181291503624) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 6107586635) (lf 1026943868799320160) (lf 6107586635) (lf 6107586635)) (node (lf 3162391) (lf 7010456383720266088468) (lf 3162391) (lf 3162391))) (node (node (lf 819738705199775878) (lf 963853891597418520) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 688204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909316706469) (lf 1130525562193559572) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 10738270240) (lf 3211601) (lf 3211601))) (node (node (lf 1318945) (lf 963856087936237596) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 109956800544840) (lf 1613893) (lf 1613893)) (node (lf 131957436235950) (lf 137999850209318) (lf 131957436235950) (lf 131957436235950)) (node (lf 819738704125280280) (lf 852038) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 9731907717) (lf 1117002667811340360) (lf 9731907717) (lf 9731907717)) (node (lf 96768164659336) (lf 125356405981236) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750363153) (lf 123152416637012) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438225983) (lf 855758700689211400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 8412490000317058220056) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 100061195894838) (lf 62126769446959) (lf 62126769446959)) (node (lf 696349) (lf 1117024657037197418) (lf 696349) (lf 696349)) (node (lf 3277089) (lf 1071938082557460500) (lf 3277089) (lf 3277089))) (node (node (lf 10805780631) (lf 1116976278928293912) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 16107044948) (lf 12685058221) (lf 12685058221)) (node (lf 135255904018658) (lf 1130534358420930582) (lf 135255904018658) (lf 135255904018658)) (node (lf 3342687) (lf 11006509092) (lf 3342687) (lf 3342687))) (node (node (lf 106113677893777) (lf 1116978477548601372) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026930679425286276) (lf 8855464086054305038408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140753663541484) (lf 138000521101360) (lf 140753663541484) (lf 140753663541484)) (node (lf 963856091224653852) (lf 104460584615998) (lf 963856091224653852) (lf 963856091224653852)))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 1071964470836527172) (lf 286725)) (node (lf 864779649611399312) (lf 9150566931048665137180) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 98530627489893313900199942) (lf 9150620998433449492552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140753663525040) (lf 16845881406) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 13490069641) (lf 119856096297036) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 8043645206227906461748) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553901350691461164236816) (lf 125351439925332) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17249018097) (lf 74773770584072) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659219) (lf 8412526029114077249560) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 1035927976699068470) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825498701911) (lf 1130485978969063432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 8191048005539336503318) (lf 3162407) (lf 3162407))) (node (node (lf 10805780617) (lf 8043555121041219354652) (lf 10805780617) (lf 10805780617)) (node (lf 35738356211759) (lf 125358687682646) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 1130500273828397082) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 93469628776486) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 100064618512438) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 810742496564248620) (lf 15235113123) (lf 15235113123)) (node (lf 13490487432) (lf 1008923970718318668) (lf 13490487432) (lf 13490487432)) (node (lf 1859795) (lf 138001460625470) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 131950455947348) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 1080962874132234292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641372183) (lf 8486484176279750525014) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 87970325725196) (lf 3350935) (lf 3350935))) (node (node (lf 46730922074117) (lf 10201579544) (lf 46730922074117) (lf 46730922074117)) (node (lf 132504104607889) (lf 8412724203990356328502) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610177982670) (lf 1130484879725854732) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391797) (lf 10067181590) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 819740899725983772) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 15301853284) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 1130507970812559392) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 792726999885283370) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 14630871130) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 900814491930394668) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 1080987063388209228) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 138002266128458) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1080989263955099748) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 8855473082258443518004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101141145) (lf 1008926171754922074) (lf 15101141145) (lf 15101141145)) (node (lf 3293453) (lf 111060070252556) (lf 3293453) (lf 3293453))) (node (node (lf 810733705035423876) (lf 1116976278525280280) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 169328347742228) (lf 12885770304) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 111061009776666) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413179532) (lf 7379562406379015110684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1597507) (lf 1026926274868314176) (lf 1597507) (lf 1597507)) (node (lf 61030076833871) (lf 1130525563267301412) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 12751339582) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 94566456573996) (lf 12282355879) (lf 12282355879)) (node (lf 7449731143) (lf 1026938369496236116) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 720650714149552136) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 702645109854011416) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 1126021967331868826) (lf 123153758896224) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 91269397528596) (lf 3326231) (lf 3326231))) (node (node (lf 1253401) (lf 8855446045267516456984) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 15435874380) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820014244) (lf 1130494776001740822) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277139) (lf 855771897110446112) (lf 3277139) (lf 3277139))) (node (node (lf 53328528744465) (lf 85769021128732) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042086981) (lf 963880277192114248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974385) (lf 138000118366250) (lf 1974385) (lf 1974385)) (node (lf 1008889888475185176) (lf 852048) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548875) (lf 900818890580885556) (lf 122052770775110) (lf 548875)) (node (lf 1008911880453030032) (lf 1008892085552283676) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 16443326538) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 221195) (lf 126450682920971) (lf 221195) (lf 221195)) (node (lf 10994736874783114616842) (lf 900818886621462580) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839151123) (lf 126450951569492) (lf 5839151123) (lf 5839151123)) (node (lf 17248952513) (lf 7010429357724455305228) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403111059) (lf 810731504266543128) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 963870381587464246) (lf 11879702701) (lf 11879702701)) (node (lf 69825364418591) (lf 1130494775062216712) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 7453205264187376533526) (lf 3309863) (lf 3309863))) (node (node (lf 10404098780955983101962) (lf 810733699934355484) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956063) (lf 14630600794) (lf 69823350956063) (lf 69823350956063)) (node (lf 66528037642343) (lf 1130511268944838682) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178857) (lf 11140644902) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 819749695282135084) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 1080981565829988428) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 98963160727604) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134423) (lf 8412724221582542372950) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 720652911562194956) (lf 3547567) (lf 3547567))) (node (node (lf 86321931657363) (lf 8412580072309605793816) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 1035927976967716918) (lf 3557187603) (lf 3557187603)) (node (lf 53332689952801) (lf 1130493675819008012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 8191210135125922136086) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397525) (lf 8486322014807327686684) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 16107044970) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175177901) (lf 1130525562998865952) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 7231979454286396899370) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9463472261) (lf 15436177510) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1116987273641558060) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 125351439925324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 138004682096720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 126453166194790) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 1080962875072053300) (lf 3288719399) (lf 3288719399)) (node (lf 123159665246360) (lf 8855473103149164445786) (lf 123159665246360) (lf 123159665246360)) (node (lf 3244303) (lf 7231979437793722482700) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 1035911484024717336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319574692) (lf 13422395464) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1035953273856082082) (lf 1130500273425743892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 747685504442744864) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 7896107269240841109532) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 105561572671552) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291535) (lf 16443031590) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539327) (lf 13153910852) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 109960223162440) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 819754093328646196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1026940568519524436) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 9127378952) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 8486204919017992585240) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 864791189650931766) (lf 12819226791) (lf 12819226791)) (node (lf 745557) (lf 1035953267077333092) (lf 745557) (lf 745557)) (node (lf 3244315) (lf 107762072190996) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 8855464059666025971736) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 1032268) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 57731273252903) (lf 16845553686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 91270471270436) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919820312) (lf 963856087936303132) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 97926681079912863791333380) (lf 1080973869248577608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454063665) (lf 138000118644778) (lf 62129454063665) (lf 62129454063665)) (node (lf 1116976279532273688) (lf 15972810856) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285364187188) (lf 130849266532432) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 1026906485403975708) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874311) (lf 123151745450060) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007219) (lf 16846143582) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 119856096297044) (lf 1269899) (lf 1269899)) (node (lf 95669055742090) (lf 9150485879449511854132) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134419) (lf 131948912394324) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 675616914617319436) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 1035927976699134006) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195735) (lf 16845438984) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 91269531746326) (lf 3391789) (lf 3391789))) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 125359358771296) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129454227529) (lf 1130525562596212762) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441003) (lf 11140923430) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 12885426183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 105564659515436) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 1035947767908483148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 138002265882694) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 1008926172627337306) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 8265123228703135580212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951382) (lf 9150621006130030886998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 91268860657676) (lf 3227913) (lf 3227913))) (node (node (lf 99516339658901) (lf 8855337958876459368472) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 109964048269376) (lf 12148170915) (lf 12148170915)) (node (lf 17248821409) (lf 16442818572) (lf 17248821409) (lf 17248821409)) (node (lf 3350935) (lf 82470351978518) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 109961632350236) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 16644030584) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929895) (lf 1130496975964553252) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 104465416306736) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 1106046) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 94566456393772) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 126450951569484) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 81372987424776) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 927837190414745734) (lf 126452897923174) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228243499) (lf 12214501430) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1080983765792981082) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1071933684510949388) (lf 3195157) (lf 3195157))) (node (node (lf 100615582834835) (lf 8043744270026546003992) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319459988) (lf 13422641224) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1603338648727339044) (lf 137998641971220) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 111061412429856) (lf 3244363) (lf 3244363))) (node (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1026926276613275712) (lf 14161633475) (lf 14161633475)) (node (lf 132507192058063) (lf 1130514568285077542) (lf 132507192058063) (lf 132507192058063)) (node (lf 702645114081869848) (lf 13556596806) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 79791760533807327459983364) (lf 1026930675263766600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 12080218164) (lf 11879620745) (lf 11879620745)) (node (lf 62127843418185) (lf 119855223881812) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007229) (lf 9127657480) (lf 2007229) (lf 2007229))) (node (node (lf 11879456905) (lf 6641602569237720039448) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 900819986133090358) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 126452293779558) (lf 794701) (lf 794701)) (node (lf 3178785) (lf 122055723565076) (lf 3178785) (lf 3178785))) (node (node (lf 84122774184073) (lf 9150620972045170425880) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 15301640276) (lf 12953559221) (lf 12953559221)) (node (lf 108203214782563847118798886) (lf 137998776270870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244383) (lf 792723701350400036) (lf 3244383) (lf 3244383))) (node (node (lf 88521223381137) (lf 1035913683047972892) (lf 88521223381137) (lf 88521223381137)) (node (lf 125357748953282) (lf 981894678385999944) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657386792259289136) (lf 1130507971886301232) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 10470121500) (lf 8781532989073698357310) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 9150666010240467468316) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 131948912214092) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 16846274670) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 125351037141003) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1008905279020564532) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933397) (lf 131949851967572) (lf 5704933397) (lf 5704933397)) (node (lf 3260675) (lf 8781325796003048243212) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 123155503644696) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 8043744286519220420662) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008928926708973774) (lf 134699301863432) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244337) (lf 10066903062) (lf 3244337) (lf 3244337))) (node (node (lf 119857170497674) (lf 100066027552796) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 126459138850916) (lf 105565935550638) (lf 105565935550638)) (node (lf 13282196226605860044872) (lf 1130496975696117792) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309935) (lf 999890383050244134) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 688135) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593516738) (lf 119855223881804) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523800679) (lf 16845176902) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 1035951068926492768) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 8486529193584326639668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711868617) (lf 8486511200076538052698) (lf 16711868617) (lf 16711868617)) (node (lf 3178765) (lf 792710507210866700) (lf 3178765) (lf 3178765))) (node (node (lf 702645114753925252) (lf 1008889885857775640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 819754100241744018) (lf 119859653066816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7181475939) (lf 1130514566540247052) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 720660608143589402) (lf 3178821) (lf 3178821))) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231151776) (lf 963875879145537600) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 69826572574823) (lf 1130507971080994852) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 1071953475720249392) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 105562176585792) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 9150611975841031946284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 131948912394316) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 87970057289736) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473613) (lf 6346382606463792283672) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 6107521051) (lf 1035951066711900256) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 87970862596116) (lf 3211543) (lf 3211543))) (node (node (lf 963853893275631750) (lf 8265123213309972791320) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512784544503578646) (lf 14362001484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1099008066820260036) (lf 1130534358286712852) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244369) (lf 130852622024736) (lf 3244369) (lf 3244369))) (node (node (lf 35736342749209) (lf 981870486714155036) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021443) (lf 963880277192048712) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080995317645164718) (lf 1130534359494672422) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 900803497418096664) (lf 15972810822) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 10268778629) (lf 109960223506504) (lf 10268778629) (lf 10268778629)) (node (lf 11141415048) (lf 131953475846196) (lf 11141415048) (lf 11141415048)) (node (lf 62127843385361) (lf 1080987063388209236) (lf 62127843385361) (lf 62127843385361)) (node (lf 1720444884563640414) (lf 855758701360300040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812111379) (lf 9150359763266782461976) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 963870381587398710) (lf 62126769446957) (lf 62126769446957)) (node (lf 630813) (lf 136347898544234) (lf 630813) (lf 630813)) (node (lf 3326241) (lf 5903651740395191353366) (lf 3326241) (lf 3326241))) (node (node (lf 10268893321) (lf 6641602571436743295004) (lf 10268893321) (lf 10268893321)) (node (lf 12685058205) (lf 16643981396) (lf 12685058205) (lf 12685058205)) (node (lf 1108016365720846502) (lf 1130491477735243802) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 11006705700) (lf 3514795) (lf 3514795))) (node (node (lf 123705863938193) (lf 85770363371548) (lf 123705863938193) (lf 123705863938193)) (node (lf 125357547602052) (lf 9150611991234194735176) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153054011731837104) (lf 1130525564072607792) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 1026906486007955484) (lf 999903577860980798) (lf 1026906486007955484) (lf 1026906486007955484)))))))
set_option maxRecDepth 524288 in
private def p33611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35840e48d628f37367c0e481cb1b0a422c6b445cf8f3601a4368870d0186173c1304db79b6e450c69950cb81320bac14b829b053a0844865516781864596868908ca2c71ec438551619ad23534688915f82d6053a8aec0e501be340a6dbc2a5054236da8adc6fb22b31ec435b514180d245028abc5a31bad45560b681eaa2a7019c06190db02a9454633384a5094e149c6ed514f81da030a8a6c2eb0739452e3339122a29341a432e5147839607446bf51458e221c741835143853e34ba825c0512095450601e8074a27b189430c8371074144ee6eb85731c6d29ae535913b227944fe3e186c0a10f421c183513d8ba6387c6eecdd50ad6377289dca6b1c3e44e62b9856d1c7d44de1ac908ca26b360c2b68d98a26740843c050a38c1e428c3c0513180b202ba897c09100d2086487f828d0e1244b63e18710a1a34344385512b84020f12894c06921fd449e88b8603175544962dc8cd0a247026c22151218392069406180a3223f1b2c3e086bea23b016c059511b812a013c05751198b72286a88bcbad0b722ea288ac06f0cda4454045817b02ee070288ac66d2227013c02881c48d2f00ec351807904b61acc00a86970e8e1022877c46308ce38da353c75101861a9c36a46a38e0e1c3c34b86a30d661d3c87751118d9e030a34ec0c30d961b3c34b869d0d661d2c877d0ef00f129ae2e986190c42161c70f8df50cd619a43018a6b1755443e06184090d9e44363d8874aa2170ac414b51098e1e1dec3a7510780d201ac6ea510588d6149a881c25b2203084414d50ff8432096a87ec3cf094e103287dc031053543e60348259211a08446f082eb053536868638da0a117025c8454a658a6a148a2e9ce1f05de174c85f90f9074209ac6fa8d39054219ac334860314ca29ae2f685eb1c9929965308a650b8a29aa87cc5d3217e42446f150f781f6041483a8d84a1eb01d4002814ea1db168c70850e381420c14360871d8f861c7283cd0790185437e3d886e0a1bb129c6b750db8dc243463d886cea0f31b443cdd047029d174e177907921b6025486880711c3e19b4334839d0742035c1d183c506ce431c871829d0ba51c8e35187228ba71154335866921da02e405f90dd21be0c1438d86970f3643cc23586030ba607446bb8d750bda168c5d745d39b2a364c6c885ed0b46174c2b58d98a1e743c46cb81d91ac143c60e881d51af143b68768df4a1df002420450eda1ce1154876827321c943b6169908900ce43ae0358d72a1d3168c6ba50e7811e02446c250e581da039469050e380b2438604a80b2a1b70bbc04a90d100e2387c336866b0cd20b041ce83a107460d9c83c83c501ae431c86d8de31ade37d46c582d903a2023c22a809500ce4224072909f1a2d437e6c381d11ad543766c281d11ad1436e6fa90d9a1b236f2840c0950372420286cc29f1bc5435e3e086dca1ab01d40619085a10a1aca869c4a702a91bc63ce86f0a0f319b433480f120f14346111829aa19f0d641d190c4a19b0b9418b839ca1970b3c03480c321121b3c1d1869d07361c2c1ac8258a193025405850c7836242b2862c305209e0962861c7c10e0d43063e186eca17f19b433582c50592026417590bd843a0a6a85dc7c10e8d42e60c880c3216f1bb43e186cca16b0b941d9839ca1671bdc0f650b18cda025404b81c30fed42be1ce80d7074611540f580c3210a1bda856c6672157025c0cd5083a106069404a8d44a0fb189430c806f00e20dc483e50a98d2e1acc03a50a7820e0572852c14f00ea1b743e086b28daf1f0c36b50a38f921e9a848c0992121428604a909f809e02ca84ec6e50432096484dc6a30e1d42661008538a12f1f2c3cac7c50f29425607581eaa1271c3c06186a30da5422e333908aa1230bac14b508f812e422a05ec0bf017a423610c8258a117043c0cf5089860a421e061871b210b1f0436550838342068c0d28d5f1a8a420602b80aea0ff1194720507d81a20e823d1c0c907411aae35587a2a0f7140429c5079878a0e72811d0230cb541de1249052a0eb199c839c097033d409e31b9026a0e30bcc1ce472f8cd619a419186068d5f1abc39746ad8d5a1ef2358c6b10f8d41be0ac8370a0db18e42c9865a8d0718dc341506b8cbe0d14834c7b50e4f1f1439350678c66419a354c7b70d521ce41d346b18d621ecc32f5067866a0d42832c62f0d0e1992831c6370cbd41861108036a0bf190c341472d8f921cb2394c72907521aa439c505d865a0d123d5c14d06bd1dbe3d5860e8dd31ab437443278f921dba18ac327062a035a149c2eb0525416e18181e5075941661748294a0af190c1c5835ca0ab007401983f8a0a718cc1bb834ea0a305d4083813c98c3414463085890b2a316a630cc610b163162828cc5318a2163c626504f8e0e1f0438d504d86f219ea825c06d01ea060404550498e9a411e3ce86e2a08b033c06980368443087c110862ca08703d40bd8206a08311bc06b503f81ea05ec104503d81ea01b40c3842501151dce3e08772a077041c09f503981f20ca281bc481206b1d1c819c7c10eb540c617385e28c2b18cc1248566847f125424b862b0c2a0d3c128823f006d40be1bd867aa05b0bb414b502b8cba155c814c7b50f071f143c150278cba409634090238f6640863e487c6a03f18ec32f501d8c7a197a80dc2ff0bed406611182e904dd) (ReplayFast.packedGroup 6 0x440a933c66708de149c2528065243a0f3c20684070ad210642f282ed1bd5499623792638c421864930c2e722e9497e082835b22a5136e26d8e16a4bb086492dc5732125491e92d808f03a6491a92dc0e71c954966334866b0bda180c5da85c5175d491e7298e3d08ce0b6403280c30d9e1ec43a58e4b248e48e42b58e50a48f026c3339246a4af059c0b152558b0e492e2b98ba8a3870b848e1442da48a0284216818d831a005a2ead24b0bda1754929c09b00ca199c20c92510b6e494a928c09b0cce4942929c4850a064922928d2472471493e85a8daca497019420c924aa49b15bc72a524b8136199c2859249880e491e1e38444a48b00ec05252438ad6391a920c065211948fe236914a8d3b039422f869ca47b136c26f8e44a09f0c2c827908ca46f115c03283cf246d48ee2f2856908ae039c047806505ae030c36686cf0f861ec437687110e9647dc71e923980ca48de20c8408a46b423438386a324471f042b4871b2446177288ec29d223948ce03282e90536376c10e82db241a371a918c0e501b634d2917c0e508ca15bc34e522d8eb6120a915d07d062948a622d80e700ca106424285030815489e2038077244b12940b3815ea447179c18551679c96023c22b92231bda0b548b352239c96115c0478099052e432c18b8dfea4430264176829b006a199c2368446a43f15a4849521d80ca37a4721809905d20bb4073829b0832375c10e82db1b864836061803f2419486e72984a71af948668dd8de2a10736cc841829d032a004414552178daa030a90acd7909c235d2909d21305ae388a909d1bb1bcd48463d8869a9c5f474c6f282d91c5d47fe22391ff07a238828ccd0e70cce2e540ca81052331483e061920d8d961f043598078a41710640b58076a41305ac0a8520780ca05b40a8403980ca00e403c5205894e35d2901cb9922f6366a900c5a30875474e16b91d2a3ff1b2c3e086b300ca010420a8078a3fb199c3af87650f621cdc3a586d50812030c1e383cf05ae111c6f451fb8a5e40ca8fcd1590ebd47de16b8013002a065421982908d3b106c032869ca3eb129c8a951a582da4692877d0ef1c82117c72451f38d96030a8f8d1d505a237928f7c219212547b620c8484a3d747ac16e82df1ba547ae6ef82db1c5d424e849825a8f531f143d4860ea3d3086414e828aa39b199c8e6838b1729479e3338b3ea3bb01948ee51e5a2b21c7a8f1c0e323c3019403d51df894a14a429051dd807e01d28edc5690bc947666f891b71b91475e03290d4a3ab0b5c1668df6970b14bc2538b84a1530194854517f807600f4698917f1a95474e16f8df0a3a30e9418551cf8a5e1212852c06521ea1dec38782590022001c85250f580ca1aec37290f4a0ff11a483f50d1a1a2097a8e6c66715b51cce3ce8732a15342a436551cb9bee0d6c6b545c7839642b43368667012e067c08481dd038e03cc07d81a105aa0864048814f0dba1b8c3e0879d0dee1b4438681ed018609842948667012e067c01284550b8e035c29182e720fe394a85ec2e507411bbe86f86ee8e2b1dec38a4db99b72378404c90bca3930b9c2f251b7843a46da8e3c06f0966057a8e0c1d3011e47023a1c7b10e85471639b8750a38702541568296a3830e540c787350ef61bca88fd11f018546fe36680c2a16f030c85b818ea067030c24290330d9546f617385fca377026417451b98e720eb28dbc09905560a628dac6210c32160a8d8c06501b646c28d9c16b1aa546c60508077235f456436151ad85ca0e728d5c091051546a6170829aa34f422c8b48188a34b019407181cb03d6053c8d1d0df0df5066e33680970cce066c83a8109038e027484587c71a8e05bc6b151a18eca467e39b86c8a33b1c543bd86c6a263025407982b52261466e85a8d868e731edc39c42e984460ba414d51999af219f46be50858186421403b46ad8d5a1db28cbc6370cb91ede3dc87b6a32b1b4c06151939b1a422c6b851919ade46368458d8a8ed71f143b5518782d20d12880c069211a09648808d84a10345f41ce4b998c4a18645d9918d173245f46c5908b230e0e741b8832304d62ebc5d485dd21012e668c68d8b1766189430c908b06de2b8c5cc9191168d2e6642886670cda19a41df8323175e066c1008b991c2a11e45b4518da31a464c6c55069a0d20d0a8c9d08b176619b431286190cd20ef41b78b4715c646461c58e06a31f179c2ee518d9b161cbc6fa518ba29638928c4ce2508c638ba8c2c0972309461e8be83a0a30b0a640189074a307349c1e2517f812e199c8bf5181812e199c01d803d1a7635548bfc109036a06728bec2f305ca29aa840c5bf1c3d1cbe84586250c320bdc53582f307420e7439783709a4f03c484047c782da05ac6a490c71a4d1a0e3e487c70d0545ee6c285a31b2545e623c842f1c8545c6334866b08de439287bc10522a5427e17b8a6b05e60e8484890f705ee29ac1798359073a0e8c84f50e58c0e178284fd17322e2036406f80ed22ee033c872909f1a8145de310861922eb160c2f25173859a0b3c6e55171a20e0c1438f87b10e1645c48468dd0a2e3441c6e58de704be15bc6f7516f88de148a87bc2f714d60bcc83883a10e5f09ac39785dca1a7019c6f68de721ee0764869516da29638da8b5c4651ba9446e077911aa2d3042483a51479b56072c6ba5143a28e)) (q (ReplayFast.packedGroup 6 0x62c0e491431b4e43de1b383a096af46ec6f5443f887e0b8c33384db031a148c8a591bb0a52149c2528039011e019422c841924ee387c5ab8e251bd242d41d082d91b560d641b381c921ee35d25abc065031a136c3338527094a148c294841908b20f3c20387470f821d6c240842f09722d5a93bc4590bc217942f390358ad240d221fc18d0072136c047806524c6387c233843f24ee49cc3a587b10d9e030c0e4927d249e369a93ed0b51c4d49ce23386670a4e12940329273078e0f3c93d913b0682102a93dc66724f3026c223527785ba3762939c4670cce149c2528065081a15cc6ec443f807206349318e1f08ce199c26d8527094a023c032841924e610fc93c857324ee374c16c90b5018607246ce527980ca063426d86670a4e1294291852924c6387c20c86190c42161c93a52778cce44ec2b9809b088e372c01a91a8a4eb119c88b9035881640d4242443f88ce199c36787b10e96101c20583c7087e44ea939c419031a498c70f84670c3218842c3866709b6148c2948527094a01941e784070e8e1f043ad8485090210bc938c5e7176616fc934418d9c1a063470a48518d9e1ec43a586cb0f821d6c20c80650cce0f3c91b84070ae612946e685210bda21420c6c4db08d6384426d846f1c3e0634334866b0b462ecc9378ba90b7e17f45d7526f8c4218642be418d89b611bc01c818d24de46ec2e98de4a4df136c23786690cd606343018e1f0c4218642c3926924db15cc92c8dcca4d3445c5d5525f85a60b746e6418da43200e426d846f1c3e11ac22a80d5019e023c03286210c32161c92f9261031a470c6f28dcb216a0b74936879b0d4d063601c8d3b031a42d40e48d2ca4c3113492b525f9bd244ec7128297222e0e7418e8baaa4af2da45b785c516cd063626d846f1c3e11ac22a8d331a620b740c6521f80760f3c22680a30d861b043d887c30e961d7488140398072039c71d803901b6039c6a0809501ca37f492a80d90cce487c92d844324ad496e03882e301ad487e26d846b243d495e9318d2f9c86393c2d18d2ea4ab35048e18deaa48737c48e18d44a43f00e407384df1c8534be310861924aa376201cc4db0cce372401c442b883e120201cc03924d238dc01c842b08622da201cc0391a5d45c633385230a520bc48b88e3f85c638ec2f085e7090a108c71f51ef80ca487a8f6c1d3011e497a8e8c46f1c810d0620c8e4280730d0416b803909be390c20c808f03a6019406186cf0f621d2c36587c10d66442c9219238a2170194004807890a314a4242428fa27647ba01cc4db0cd219ac1478851007239242378e4785e2439201cc34105ae023c0e9806501861b3c3d8874b0d9a1f0c38886ed09b6199c8fb803901aa0bc429384a52216101a428c28f06820b5c04781d300ca030c36787b10e1621446eb90ff0ade391a428c34105ae023c0e9806501861b3c3d8874b0d9a1f0c38886ed0d961f043ad871b050a0e1426d866723ee496c8ef92570a4e148c17a84a5081a15a42ed85e71bfa14d48e88dac851f0d0416b808f03a6019406186cb0f821d6c26d866724c20b8c01c8e4908de178429185e71c8614a48f6403986820b5c04781d300ca030c36787b10e961b343e187110dda1b2c3e0875b0d66136c33391f724ae10648818407085e1134252803910a20a3c293829d019611bc0598d44a4c3136c310861924de39242379260a4df0d0416b808f03a6019406186cf0f621d2c36687c30e221bb436587c10eb6136c8fb925b24ae0b9c727525b80ca199c20c9103080e10bc25282910a4e08642378ddea4af019433391df0a4e129420685690bca393a8efc46f1c9d440e03286670832101c8ef84808683136c33383411b93026c6e0c46b0885271e1d289c68683136c88190ef1b920b7c0e9808f00ca030c36787b10e960d048dd8de91bce46ec6f592370ad637ba1a0cdc909b649bc1a08d2f89be38da1a0c09905be023c0e9806501861b3c3d8870b0e961b2c3e086b30682375c89d825b04be084400a800706b20d6c14d840d00ea35d406884a524ad0d06047806501861b3c3d8874b0cce0f3c216834101aa149c2528407083237621a0c0990d9a1f0c34c86cb0f821c04359808f00ca0a5c14d829d003e00c4108821d1b6a00fc00b8075046603fc0b383410286352a216c3cf0132019406186cf0f621d2c3338573081a129429380d505360844849418d8132023c03280c305c246dc8e1829705360a74108818d1c6e1b343e186990d961f0435f808f00ca370469e803f08590636047806501861b343e186990d961f0435f8d2f007e370c6eb8d31079e06326e1c06524b534be36687c30d321b2c3e086bf011e01946e18d2f079e00ec0c6c18d014149be16f808f03a6019406186cf0f621d2c6f48dcb1bce49b62b992371bd5372626d91031c923724933c4571c9d37266f8809905d20e148f581d3011e019406186cb0d9e1f043d886b30e9639041e78dc9221710647274dc981320194333840700f2129401d803f0a4e35146e480d52215440e0e9808f0cce11bc2918529220646ec17885e11bce49ac2f392671bde1d1c20d87c10eb612146f55103a4ca476c881926ba4d238dc22b8e3aa4d3117c22c8e42a3b70b4416d8dcca20711bc0e9808f00ca030c36787b10e961c2c9338de722060bb48ed510380ca37546f3809905da) (ReplayFast.packedGroup 6 0x36c41308e0c9b6307540e48dae84c3374423782611c2d1d4616a908c84c3101423680cf05ca0e74047826105aa36c470883cf0ea248da6d8c5690ade177418e82971bdd1d4601c808f0e921f0c3aa8435089a378c8e18d3884c3106417283a106b2019406186cb0d9e1f043d8875b0e961c2c3a89239002a09823a8d0b505ca15a42b785dd1b62179c8e74405880a389c3a8845524c6199c22a912321dd1d463a8840523d2074c047806524c647ac06186cf0f621d2c72792731c7547a601c86670c42186423791df1c7637642c391ec8ea310146ec875124c6101401c86670c4218642c391e91c9e47b62b98b8c8ea3101401c86670ea2392c8cc8e4ea20747dc0c984ff08691d460e98405011e01942368e431bb238ec1e782db01861b3c3d8874b0872102420d8e4c887315bc72644058ea210e46e984050072199c88185270a46498c25285291c3e388c33386210c32106421d85730b0e1d1c6688ccd0f82442e2dc875b0909440e01c808f08de11ac7118e1f1c4a15cc1e7923724661d24719c7c30ea910e621c875188aa116422e92631c8110e6202843924c647ac3338527094a498c04781d300ca030c36787b10e9610ec6ea91ed096635ca21dc0650832487221cc1d3080a00e4047806508de11ac8f580c30d961b3436787c10f861ec43ad87550e9610e46ea8dd71bbe0f3c94191028873023c0e9806501861b343e187550e221b2c3e086bf08d6035406780391c6610648e88e37087610e421a85a300121d42719c08f03a6019406186cd0f861d5438886cb0f821acc30c846f0c42161c23580d3007238cc71b843b221610d2719c08f03a6019406186cf0f621d2c36687c30dda1b2c3e086b30072199c0ca8b8d01f6004c00281050ae6101c03b92251af910162028e331c454a2622d8e3c9c6738cc202803924c647a2943c0f901ad49de03280c30d961f043598079000e424a18fc099052e0c7c06b4e33880a38cc7115233a40210d46f2844d238634ea719c40500720194719803923d3199c71e8e41233319f45ca4e3383a6115406a80cf011e11b471b8dd505b6030c36586cd0f821f0c35f86ed0e221d5421d8435001247dc3a8cde723860a5c69e829d014910ee16d80cb019e023c224844d1c6634f48e1805b1bce47a405944058072023c03286670c42186422c84190ea2498c8f58587080a38a46e98e1f03aa15cc0618cd1199a1b2c36785b90f821ec43ad874b090a141c90e44058ea2498c8f5841908b200e4047818b00ca199c312861903a6030c36686cf0f861ec4376874b243a129421d80f9080a026c22380290066035c17092772331101636787b10e961b343e187550c3218842c384590072023c2029239246644ec2b98435250748042268d319b96470c69852338d9e1ec43a58459007218643108587080a48e49268dde880b199c1e784051c8a392433e8cd08877019422c841924c61b3c3d8874b243a1b343e187550dda1b2c3e0875b0d66074c30c86210b0e199c93691230cd214e420c84590072023c9199239227615cc21d8ddb1b3a16dc8e7526d8cd214e401c86671ca636cc2978b8aa46700e404780650cce002400983cf080a01dc0c88dab03c632fa90ec40708160f1c1e7927b227639223a8c41908b200e404780650cce188430c87511c52374c0ea921d1c3e47ac2c385730186334466686cb0d9e16e43e087b10eb61d2c24285070815487622c8039011e01942368e25079e487491b8e2b8ade38aa90ec7490e961f0c3d887550d9e10d4061844d05aa370e69d91c31bc91d4620c8459011e01940e9875123d611c406186cd0f861bb490e84a52466370a924c033088948ce069803924d9370e04781d300ca030c36687c30dda035406780390316466490d92330536129c1088dc31acd487636787b10e96033c20c845900ca199c924475183a6035406980cf08b2023c03292830ea2129490e80c305ae0b6c6ed8dcb094e0a6c6b3803102fa057a90ec751094a4a0c22c86cd0d9e1f0c3d886ed0e96493c91c8d7b02fa034c8cfc6250c320db40b1475188da074c06a80cf083211640478065250a030c16b82db243a372c1e791c3052e101c698829d0ea211348cf9244a50b019436686cf0f861ec4376874b249e101a941c46d03a6116401c808f00ca199c33485392506030c16b82db243a376c6e58d9d238614bc698844d18654a0e20c84590072019436686cf0f861ec4376874b249e101c91c84a5250235ee6bd856f1bb6129c6b34d7b9ca2129c6bd528181a649b6312861924da49de1b68164a4db074c04780fb0329493e0e98039011e06360098194807300e40c680e301ca039c713924f1bf906360c68e0ca2eb199c29386250c320b941d084b306e1136e06190db02a110fe17990e4831b063401c843f09b645d472385d31c4d391e334866b1c8d45d626d843f007245d45358e26a2eb136c0c680390c42186471382f322e9136e21f866709b6063429185290a4e129401c806508b2106493692751c3e174c6fb85ed090a1d7c3d8874b24b2102a93ac2f124ed49b620c843f0cce136c0c685230a52149c252803900ca49fc70f86190c42161c9369274a4ff106422c806524ee0b2c17982ed1bca374c10c927f080e0f1c1e7927b1c4949fe3a3874f0f821dec3ad870f090a096c2f385690bb510fe21f8e14a4fb))) (q (q (ReplayFast.packedGroup 6 0x1d2c3708ca91c2e1d1c9024bf79bfe129c6b548519bda37a46b483cf21a6129c37391c5080d101623680d5031a023c03286690cd621448ea840490a311b435b91bb01aa063404780650cd219ac6f28de105a2101235bc419031a00e431086190cd219ac35b86030b0e2fdc42881d31c3e36d42f68ca31bed36d63338cd719a617146674ca380ca373486e85730d4521460c686b714d6063435b8bf7011e019406186190c42161c334866b0c0610646da8ca31bb6377c2358851227649a26dac18d17ee00e46518dd3249e377a651c08f24ee15cc70f4bf7a4be387a35bc0d508320634032846f0d6e02fc0ea91f71bb637fc1ce83a107460d645fb92351bd92fde06a80cf05360a5c108829d21891ade23780d5031a023c0328bf707420d6435b8ddb1bfe0b3c061916521f11ade0c686b7050a328c8b982d51b99328e35b80d517ee0e841ac846d011e019406186cf0f621c2c3a392411bad1d1e047806501861b3c3d8874b0d961f043ad841900720f3c91b84070ad212942ee85e7090a14a491946b781aa2fdc1ce83a308da033c20c818d011e0194651829b052e00c4108821d053a43e46dc82cf1bae36d401f80790d661adc3e087b10e8e1c7c91b830d0ad2463a6dcc0d501a6063404780651bf636e41e7803f00f21acc3e087470d2a101c00b84a5094e03fc6b58d4f02f2057a87cc0d5019e10641ce83a319460a5c14e806501861b3c3d8870b2112437606a83a106b2033c87c8dcc994701946f08dcb059e030c93b92230d952fde2378419011e2fdc6ed8e2905b649dc2b78e5097ef11b406a80cf08320634047806519462fdc14d821d1bde374c6fb8dbf059e48326f7c18d011e0194334866b23b6101606184050ad2331e30385dc994711b406580d5019e10640c6808f00ca475406186cb080a1f042b4875b0bba179c242848322ea38946fb844d0892421c69d911d1c412fde0c68039011e01946f08de505a2030c36692850f86129425386ed250235a20c6c18d116e38ec45b8bf588aa117c8a58e42916f115422c845722d906360c68e1484c311bc725418d84c20b8c03880390cce328c0c681d31bde49f20c6ce0d04c2328c01c808f00ca199c20c91ed031a22dc70f8e1705b2149c29180c30a521b2c25c87c117ea442c5fb48b7a3d2385a0c6c18d04c20b8c1d08367216a00e430c86690c46140429c84b7246506366518261011e01940c6921301861b2c3e0875b116e331c8dd80390cce39048a58de7171e38fe2d18e36998f45c471e48b7811e0194130818d2426030c36587c10eb622dc6638e22916f328c13082e300e200e43338e3f0a5e37bc6d4418d994609848dd8039011e019420c88b7233238bc06186cd0f861d540c68de51c3e43748c5418d8d9e1ec43a586cd0f861d543768261237600e404780650cce47fc29384a5031a101a8ffc039011e394c6f6924721ba39128ccc26105c646ec8f491991c5147a620c80650cce149c29184a50a5249d28ccc0390cce37b491d91e91c8922de6518261237600e404780650cce22dc71780c30d9a1f0c3aa8cc71bca387c86e8e25013647fa663cca304c20b8c03880390cce37bc28080390cce466493648b79946098417180710072199c45b8cc71b4e03e406b8095013634ec71291fd889a221a663c501198d22de13082e3194617942b485e10bce46ec03880390cce22dc6f7c0f9108e035a45bc501083200e404780650cce19a429c88b71bde030c20291e9908e110a45bc6670a5e473c45b91fc9947328c70651a3a34607ca651d1e904c20b8c1d0836706b20e741d18385216a49f48dd8039011e0194333841924e6387c6518e1708d647b416c80c30d961b3436787c10f861ec437b87550e961b8465484a50a4214a486e8dab1aea05b40f950dd879e4802654c40700260f3c0aa8d749947106401c808f00ca18643118501194612dc16c80c30d9e1ec43a590dd0cce32a2939c46f1c2e188c8f4826105c60e841b3861908de12dc85a86690a7200e4919c667172a2e2c2838b829947188c30c84b70cd214e43338d9f1ad214bc2538ca2a3d347a491980390cce19a43358e41171e2e542dc85fd1721493e3339198a46748cc0e98e06a46709848dd91e9244b38bc90ec08f00ca030c36687c30dda1b2c3e086b3083232b601c8195000a01e2654cca908161714656452b8a56144a8f4c261237600e4047806508de11b48fb91e91c46379c71b82d701861b343e186ed0e221d5488151f783a6075471451e9811e01948f480c323da0b5c70351eda4320982663c66903ba14bc29c8cc6a3d31064236846f04c20b8c36584050f8215a43ad85dd0bce121470b84191c0e45d601c8667250a141c5ca4def9b4e0b5c6cf4cc78cce2e2a202c6cf0f621d2c36687c30dda48dc91c924f1c490986202826108aa331c9318e1f08ce38ea663c45508b245d494442619c2a098420282e5073a42d401c86670cd245d429c8def1b3a376c2978cc7198222dc91585e1198616e470f4defa16a36c4172839d1bde434670f83230bc109861308e0c9bdf434417283a106b242d433485391bde385a868d0b51b4937be047806505ba00e4333852f198e33042e28dee84c3101485a826103923692130c2611c3e374420282e507420d64047806505ba15cc6f7426184c238526f7d0d10185098620290b508de) (ReplayFast.packedGroup 6 0x4246aa816b2302019422a846d08de38947148e23079e333a059c2e7007219b433380b31b7202cc21980391af60b9c2f08cad24c535ee3338097012a026c69591fd1b2532b6192925a816710cc01c86670c32188c2378d7b01663654130908b195a35da6bdc03908de1d1c22a80cf05160b9c0328ca901220b5c06186cb0f821acc70640b3807211bc23684330cce186431180b31b2639148458d75195b12dc2538b82816732b48dd803908de1d1c22a80d3019e0a2c17380650cce02cc845819f006203ec08486a70ad248dc202874d05ae1e746f68d691a9a1b8c669c4a724111a9e312861906de09ba059ccad237600e4237874708aa032c067828b05ce361416b86a7080a112422685691b1e34ac2ee805b063602ca656c03908de1d1c2368455019e0a2c173866719a6375c5fa8d931c8a0b6c0488cac99a700e4237874708aa033c173866719a6422c0cf8031053635ec16b8e2f85b6372a6bdc3cf012610641458065080a030c36787b10e9635ec2034cd3807211bc3a384550516360c16d8405087315bc6cc443385160b9c01c866d0cce10e46c68e27012e42b40cf80250212110c01c91931b1a199c04b819f021235540b591811732019422a846d08de389471484331c4510e614582e7007219b43338cd3087236e66ca8b57812e42b40cf80250212110e6dc80d688730a2c66980390cda199c21c84431b22025c856819f24b604246dc44438516334c931443985ce0a2c66985e10bce17942b4843905ae024401c80650cce116493191e90e8e030c5ab86cb0d9e1f043d8875b0e9648a46cb8e45012e110a669c03908de1d1c2368455019e10e416b809105ce019433380c30d961b3c3e087b10d661b847068cd31b2a0984845819f1aee03ec08484a72412356a706c03900ca199c6c8908b033e35cc0848d571bdf00f46e2c16b00e9334e01c80650cce2d5c6c98e452116067c6ba80fb0212129c9048d58995b422c0cf8d7501f622de1ad91f488730b9c01c866d0cce32b421c91bb1bd6361445b8097215a067c0848cd324b636e607980f9038d334e01c8d85211635a43338097033e04246a6816b007a2e64032846d08de2fd46f68ca9086710cc667c419094e01dc2038ca3a1761aca5c8c0390cce36346f28097172110e69318cad05ce00e4067846d08de328c6548bf50e8e0b6c21c4cad81b6039c92a443981261154173803900ca030c36787b10e962d5c6ca82610872422c87e8d76995300e43338d911722379a651c0390cce360c5c88dca97eb00e43338d931bd22e4687d819e96af00e45cc842f0d4d1d1e0eb81db1af2422c6cb46a7812610640328405018615a436585dd0f82179c916440580ca024c353923685d3377c9268e40807300e4145c0e71c290656032904e80f719b4334807b0c4a18641b6407b877a063201cc07b1c7600e403d8bf4831b47348f34039831a00e45358039172201ec0c682f307420654166828b06b2023c6ec83671c8e35dc71d8261020a07448fa428b97220654166803905e60e841ac839d074601ec0478065211a1c3c383877b0f821b4c38d80c3061607542f382610bc1065601c82f3172201ec1d08359073a0e8c0328deb01320ba4848829b1bb20a7410882cf218900e60ca807b031a00e43338b95171e19a433586030e8e393a0cac07b1946023c0328b91031a10148dd91f101861b343e187110dda2d5c03d818d0072023c3338847032a064c00880ff03420a2c14e82a1053e356c6a08dc51c8e017406580ae880b101403d8e3a90a3455c6ef440580f621440c680390c3218842c386670cd219ac6ec86031c9e15cc2028cce90a301ec4288e3a9947074c713485190a206348ea807b011e01946ec8e270432074c21c909290a32e4403d8dd91bd6389c16d809905da0a6c14b81d304220a744284b91831a37d203dc8b700f52146047806501861b3c3d8870b0072422412c835923991ade33385ed0cfa335a03dc07b1c1910fe30385da80f7063401c86670c421864334866b087e180c03d85d31c3e161c5c88db51b9a15cc202d125199901ee0c686690cd610fc3018405083200e4032866710a201ec8fb8e1f0a4e148c2f68b91094a14a481a407b887e01ec8dd922480f70634334866b087e180c2028039011e0194310861923d6161c03d80c303a6387c5c88df680f71864310858723d619a433586030832199c36586cf0f821ec4359874b0e1610ec25285270d6e2e4490d806f00f52e462f68db480f712940328ddf243601e403d800702ce09641ac81628d6f186431085870cce37dc6e68e031bfe19f42b98cd0887f10140c686690cd610fc0c684051c8e199c35b81d323ee149c29184a50a5249fa35bc419031a023c03286b723aa2e4235bc18d0d6e48748ed82cf1ba52e4606186cd0f861bb436587c10d6632b235bc18d1bee378491082ed1bdd10160c680390cce19a433586b7237610142e9860310a22e440e991f71c3e379423585ed1c4a168c6694b918072063435b91bb080a174c334866b0c0621447178419011e019406186cb0f821d6c70f85ed090a13dc24148518cce380c5c78b950e8f16e45c844058d6e0354237840523ee43dc878440588da11bc35b91bb01aa10640c6803900ca199c30c8623080a0e841ac8367096e21443a382cd17ee2e0a3a3c419011e019406186cf0f62)) (q (ReplayFast.packedGroup 6 0x25c8458cc70cce067c0848d5b05da476c0328d5d1b9645fc6b38d4b1bb602440b5916b21a93576059869d15d640d404b908b198e199c0cf81091ab60bb48ed8da11be235746c04df18bb619a433586069abb086404880650ad247bc87f84610e1e35e46ae877b06b605ac87a4d5b8cd219ac8724d579ae6356c6ab4da19a9a356c6b44aeb8d3a02cc723869d15d6422c53280b3198e199c04b819f0212476c8bb82ed088636666eb8d819aea35646adc35b02d64292532c0390cce075c0e6874714ca358a663c0e301ca36849184443879e117c04991db0cce025c0cf810901f6422c03280c30d961b3436787c10f861ec435986990dc21c2c2218cc71a8f359c6a591512411331e3338097033e042407d908b00ca086400b803d1a8e0d6c84644438cce025c0cf8109211635346b484431b952bae34e80b30072364c72380b30072361c33686670c4a18643348d83198e149c29184b3097214d46b083751b2a0f046bf835b08320e945754cc78072360c04982d10e8e365c9178d988d3b02cc01c80650cce033c06a845508de0a2c3a384052116067c01881090536351434e8e371ae6355c049803d02d6435234ec0b301aa033c3338405033e00c414d8d450212422c01c846f0e8e331c2b4869c9a8b47548f88de08d3b38347268deb1c8637f4048869c998f19a43358cc699530a2c0328d4d1ad237ac01e920a97230a2c6ec8d771ab6110e0b59140880b00e46c540b380722e640328667016610146c691931c3e025c0cf9181006604246aa816b0886024416c85a31c4a111c711845508d60a2c7138e29083207648424443880a2e441708de4880b02cc3338443080a46ec1718b5722461a9a202c4430072199c2028ca90136111c6c88033033d32a620280b323d6110c01c8b990cce40d404b908b033e2d5c07d810905c2236471f908b1bd235a40eb85c691b301946be8df11bbe075c1ad909d2189171e3338097033e042407d908b00722e64032809308c6168c6e58d4d1ad205ac1ad814f0dc61e7436880c301c6036c6cf90c71a6510ee01c87470cce025c0cf810901f6422c0328df11ca64314048907f0dc61e74368843b0185101605991eb088600e40328667080a149c25285c70136111c01a8033078e41d46cd8d83226a119c206874f0ef61c3c8d4803900ca43fc6c245c78886199c2028527094a148c05991eb00722e6446c8b5705c212f425c85350516066c2e3891708320d042d18dea8b8f066c8458039173201946be8df11bbe36cc1ad85c691b343bc01c80651b36360c6c986a70ae60f3c8db840d1b021d3c109877b0e1e096a202c619016618842c391eb088600e403286670e8e101404d844700660f1c1e890751b1e366c6cb9135082a119c33e840911b21d2c3d886cf0516030a202c619016618842c391eb088600e45cc86250c4643bc20290d321162d5c1ba84b705c214ac0488cad0b4644ec7228d750cfa32a2656c667012e067c07d908b00721d1c6be921b1bbe0d6c8a9843b81c6036c6674405816643bc01c874723d6110c5cc80650cce189430c80e7080a025c845819f16ae0dd407d810905c214ac656809101861b3c3d8874b0dc210ec86284a721d1101607390ef0072366c6c18d930ae610125abc66d0cce2d5a353c0392405110e2218d4501aa034c05990d32116199c067819f006249bc35350db9ad246946cf50d3807236526a2c44320f2351471d507981aa033c01c8b990cce477c2358d951c86067c2d18031053637aa6a2c619016618842c384430072188c7278d951bb2392c2b9908b0cfa35dc25b8ca9894e32e2295c6190c42161c6f686970a55110e06a80d3019e02cc33386210c32110c65490352116067c0188d44995300e42218ca90e8e02cc8f59078995303540678039173247442358e3f195141e6073845501aa033c0328667206a422c0cf803101f6042414d8de71baa35cc6ab809106b605ac83c504f88aa00e45cc8065209e024406186cf0f621b8486285a31bae35d46bd8d58a18b01946be8d5f1af6377a827c45501aa033c032807317ea372c6b4809306b6030c86d9160a06b00e46c84e0d8832039c22a80d5019e01942028bf51aea3564048803d02d64212221c6190166110c84585cf01a6199c067819f0062188406a8d458afa1a9a2e7c0d5019e199c0cf80310536042407d908b00722e64312861906ea351423585cf1b73075c6be8d7510a3168c6b445cfa3a6039c22a8039173201942e786970122030c36787b10dc2214403285731afa357c6bdc35b22bd173e30c86210b0e039c22a80d5019e01942028e491bae2fd46ba8d59043202442e74d45819e199c0cf8033088a11c2667cdb3218e3512656c0390e8e1864310858723a601947298ded1bb635e46ae80910ae608642e7c35b02d6173c59846979be215cc6e5452b9be2372c6b4867d06b62cc2221c0e708aa00e45cc80651b360b7c22191bb21ce45ec23587471b2e030c33e86cb0d9e1b443e087b10f3a1d6c3a5877924a614aa221c0391b360b7c20c80e708aa2e646c18573088645ec2358432888700e403291c30d2e34aa219c0391b36360c2b986190c42161c16f80e708aa01943a384711b2e19f446c80c30d9e1ec43a59250816700e4336866705ce0a2c0598d8d1c4e025c856819f004a04242218039232636343338097033e) (q (ReplayFast.packedGroup 6 0x42b40d0800d07420d641ce83a300722e640398669216a2d5c0cd91a721b60b641438e1f123a23e4237831d0a7224644919179123d171e006839d00722e643538d85059a0a1c6c390b50b8e1784915831d100d171e6ca8d7f1ac21864334862308de365c25b8539170a3642295c00d01ca0bbc1ce807100ca19b43338669080a025c856819f22d203ec0aa83c503fa035c22a852b018602440498bf48a57003417783a106b2019436787b10dc214ac8d9814e8a5700e48c841558cce025c0cf80fb215a0684006916905de0e841b38359073a0e8c8dd807100ca42d45ab819b21b6032c22a8091215e030c6a4803d2151039600686250c320554072908b198e10ee1b890bc81cb0394071800d0072466c6bf4155801a189430c815505960e84202908b06e10556006815522fa0d06845913d0019055605980391b0e364c6c1815508ae36520aac0391b26024c00680650186432c36786a71b0a1ec4179870b226e0e82059c00d0072189430c82e5074246341b8400d8072199c0068d8d012e067c01980b3088a3892059c039001a464c6c68667012e067c0848d5502d602cc66391811732024c0aa8dd3237637946a285a31c3e0d048eb81d91c5210ce2378e468683117c7114155812600e400691931b1a199c04b819f021235540b590ad034202cc663918122821ad43e186c102aa072c6d38e27218e34ec22680a282ab02cc0068df70072464c6c68667012e067c0848d5502d6331c8a086b30f821b7436582cf012603ec03280c302a2115423084a50a4e38a2006c0b30072199c0aa809b001a01c48dd8d45247e0d046e087468683199c04d8039068210ec6c843418cce026c2198341087749240cf44398bda120a1a0c03900ca199c6c38d6121ce366c072846701861b2c36786d30f821ec43bd875b0e961e7c1a0927b078e0f446c78415080e129425385271b2d10ce01c80652116361c8738d9b01ca119c06186cb0d9e1b4c3e087b10ef61acc3ad874b0f3e0d0493d8033078e0f446c78041082a489a1a0c0391b36119c6c380e50cd219ac2358d950c06365c2ea86b6801b199c0aa8039001a1d1c235852709662992006c0b323b6199c0aa809b007200346fc8d911baa0394845819f0212355a006c0b302aa476c14786670136189430c8623001a422c0cf83750066111c2e7846b1aee37647278e4b096e0d6c33e84a7164500368ed828f007201946cd8d871b0644d423380e5068249ec1e88d8f082a49dc351800d04b50d0601c846b08663652147c03900ca11b4910927b00660f4483a8d8f1b0e36446c18d850082105407280790d661f04383843921fd055601c8b9902aa0d048dd86a7211636e41478e3702aa0d048dd86a70cce025c0cf81090166331c84591d300ca024c21d90ef018510ee01c8b99237610fc03286cb0f821acc21d85a31bde353221dc6cb0f821acc0328def1abd0d06147903521160d040eb8d72868302cc0aa828f23d640d43338097033e0424663908b1b3205548f580b3051e40d484586250c320dd41a0843b08c6499a21dd1850126199c04b819f021203ec663908b00ca030c36586cf0f821ec435986e1218a10ec295917f1ace37146a5452b8126019406186cf0f621c2c36587c10e361afc14e803917320c1c84485b7239a424c12f842f000e084c1ad80a51aca0ac4694443b80ca35ac6a78d7b1b990d063338097033e042407d908b0b8e2362147c155016600e45cc828f23761a9c8458cc7085a36e43538667012e067c084908b23a643bc032843b0a5637a46ba8d59012200f40b580c30d961f04359834100ed14ae3338097033e03ec84591d300722e640328093087e030c36787b10dc214ac2938523094a14d40cd81508a57474c032809301861b2c3e086f70d6600e45cc908b087e199c04b819f021242b40d090791952487c2d187c7199e110e1d281ea88771a9c3338097033e042407d908b21de00e45cc80650876024c06186cf0f621b8421f84430b46486c9048d5e888701946a68cd31bd910fe4288d7c887701946f48d751ab23914048816b094e136a216cdfb1bc2168c701428f82aa02cc01c843f21160a3c3a38a650b9e41e2147c0b302aa47ac21f8667012e067c08480fb0062422c66390ef0d3a0a3c29385230a6a12e425e819b122e10641a08e4f1bb2024c21685c6851f05548f580b3087e025c8458cc70cce067c01880fb02121a7487780650a56030c36787b10dc2351c0aa80b323d610fc845852b0cce025c0cf80fb0c4a18641ba8cc721de0a3c21d9185053a110a295c6230c3212dc3108587012639246ba8e452276129c45944438c3218842c38065195a421c2b99116887737ec8e58d6b17ee024c8a9428f887e025c8458cc70cce067c01880fb02121a748778065088614ac21d8091051d1a7606a829b209d10fe30c86210b0e00e4334866b1b36360c2b9912682ab02cc34e8e4715d61a7481a908b14ca02cc34e8aeb206a025c8458cc70cce067c0848d5b05da03ec8ed80651aba149c25281551b96359c6a58dd7012205ac0a886dd0dc61f043ce86b30da22e4406141558d3a02cc334866b087e1a743338d5d0a4e12940598aeb206a025c8458cc7033e04246ad82ed01f6476c03285691b4243fc04882190e1e47bc3bd86bb0dca2e446ba835b02a92e4622b8b909abb02cc34e8aeb206a) (ReplayFast.packedGroup 6 0x393c92191d91c82041414340278c3202ec877910700720264170829b0062009c14b829d238646dc31281e301c902ee01c809905c20a6c8e1800d0c4a1864311826108de02ec6cb8d911b1a364c6848d831b2a34ac0f3844d06ea358425b835b094e2bfa05dc03904c211bc04c82e105360a1400686670c32188c05d8d191c4a389c6e18e291c46079c22684e11ae212dc2538c2484c30264170829b004e0c7c2f040bb811e02ec01c809905c20a5c14e829b238646dc883926524d603940f382611bae35d471b8e431a7e391416d835b020a129c070915284c3499430c862506ea441c04791c301320b8414d8211052e0a748db8261020a0a2c270831703190a2e7258e3d1b8e350c143c3cf008a113407080a5002e484436142618cce48546bb8d29089a2d82072c00d01ca34720f3c031004e189430c81e386da05fc0ae40e5801a343c6908d0d1a060b6c022844d01c202f688f80a48073188430c80390176480c0e98e251ba6379470f85a30b0e492c71140bb817636349328746817749948fb40399c0e186405d86210b0e189401c8375017a375c6ba8e4922760d6c57040bd817a02ec312861900720dd407286190c42161c6e8835b1ae635f421f924a81cb1864310858715c62b842d182e8817b02ec90186250c3200e41ba8de51bd2372c6b4835b0cce188430c8de70b0e1a5c26f8b248177189430c803906ea02ec6c68d931b0635841ad86670c32188c9328d91096e365c25384d9163d02ee01c86250c320dd405d90e71c0e188c30c9265096e498c05e80e5242a078c6eb8e371c8a0d6c2538ad881cb199c0c68adb17060394101891d029a35ba0f1d21509c2376c1ad8ae3033f10bc56a40bd8c46186425b8455220e19a429c80e5242a02f40828dd71c6e39140cf88b681cb199c56d92331bb60d6c6bc40bd88aa138490a8ddb1b5e0984082835b01d62b7406186cd0d9e1f0c3d886ed0dc2063c0f1814e8073378c01c920301ca02f20aac31101ad02f605e86190c42161c07b806f02aa375c71b8e490ae649a442781958626035a0aac6190c42161c0aa85a3175244e46ee41558c3218842c386671bbe390472a856f171a2ea42178b6681cb00e46f180e5017a05540bd80cb08e2146c10783231c22186431085871c3e168c0c9d271175d03966f1803908aa02ec873910701ca375c71b819f24ba3922072c03921ce378c05d910708aa032c33380e509be2e3c2d18db301d6030c36687c30dda1c44841819281cb34bc71d40bd801a188430c8d0f1a3a34942d185872496346a01cd263007203e4173800d0c42186405e8d0902aa065407240bd88de384405e8e1681cb05ec10790430972445205ed10708aa00e407c82e71bc602ec87386210c32138405e87c30d9a1d243848775018603940bd8155094a1444294820f032b0c8c2c185dc82ab05ec037919e81cb1384883845500de00343338d0f1a42346c1e78b9501ca1444252817d226e058a072c507032902f627084550eaa02f40728e271c460f3c21a844d089234ec710804f2079039622a80e4817b1d5438886ed09c200348818d18807302ec05e8d951afe03ac01c9262817b498c6f180bb21ce1154237803902aa067c05e8daf01d609820cfce4301d636aa05ec0bd220e19a429c866709c203945ca8b8b0f86141c3a4817f123a079c6d48dad079e065623e840682ab389c0758da681cb1d5438886ed09c2440a05ec00d1a1603ac69040bb81760b5c16a8dd2817738bc6f24039a20e11bc22a90e7018600e405d80bd1b16115488380c30d9e1ec4385846f01ca374c7118e2b21fd03961ac923d031902f622a910701861b3c3d8870b019e0b9c05e91011b0502f622a910701861b3c3d8870b08de189430c836d211a374c6eb8ddb09c2063205dc2e7064602ce8da85dc80731b443ce87790d9a1f0c37684551bca37a46c28deb1bda367c270852f0a221294940400d801a02ec05982ef073a0e841d1835906ce00e405e90b5228605542358b56817b00e40598287001900e600680bd0e5e02cc00680390ba602f404b82ef00e242b41ce86690cda0e841e281fd01ae11bc1b380bb1ad607646ff4039817a003405982ef07420d9c1ac839d074646ec85a8b57007205542378e1e817b003405982ef07420d9c8dd80bb228643cc35390b5086502ce00686670166026c05e908b033e00cc22380d5227902f607280b3817a02cc006819514d5066e3ce86da807302ec01c8b990f36168c8a34195801a422c179913c82ab199c04b819f01f642b40d0908b017605548d281d91b5d05566b181cf1af102f605980bb017202fc006803900ca360c6c380bd01324244175829b053a0e741d08211219d02f601c8d93017602e405f800d0d4e3614179839d07420e8c1ac8195017a179c38785dd0ef615a43a78d95246e364205dc00d0176066c0aa8287a47e174a0aac00d01760a2c0cd82ef07420d9c1ac839d074646ec04d8667216a1014856819f02aa2d5c0d080fb08da436c16c8e1e833702ec04d86670336067c019844701aa0d020cdc0bb01cb02cc00680391b06361c167828f14d502ee145800d01ca0bbc1d08367073a46ec33686690a56171c85691690342066c1e290c70b9e1cbc05d80391732353c6f08d351bf237f401e816b050e10648d845cf9ad60b346b4419b8cce171c04b819f01f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c33c82be851b0b348a2828c8e831d6c240473d80b203c415d81bd015d1cee07890e08e6f00c4088835104a51b4617980d68c1f1b443074735a2b24782398d15900e91cbe1ea83d30c591cae0ea86e08e3b016415e90e08e370bcc1cf470f81be0114152870e8e331c4c8b185c68163015c058437382be19541b6436b86d6187c1b9471784be1c4688484088e1f023487140bd811a02f2385c06921251c1e06e91208d4701ac351442b81ce10aa382c45b239d1c0e0e592068dfb116491c46ed811a491203cc06500f101d6032807480ef019403b418f811e063a12cc06904b1029604680a481530234054428d81220a320c8c08f032110260358408814302340504437812610da203c06b080d1036035840c881701ac205425d80d2097212fc06904bd0546033815082a7019c0a9414f80ce053a21ac0930869028e04680a2814f0234053429181220a42375c7b90edd1b963e287168bab1ec42ea46e38f621c0a36cc7b10db11b863e091f28b9f1f042e746dd8f821d4a36dc73d0e751b5639e872a8da71cf438c46d18efe1dc2367c77f0ed91b363d287988d971e943c646c18f4a1e12332c7c90cc91aee3e4878a8d6f1cdc3c946a78e6e1df2352c7370ec91a8639b87448d3f1dec3c8469d8ef61c12248c79d09211a6e3ce87788d331e7437e45d38f86174a34bc7c30e81183e3d7860e8d2b1eb430746658f4e183a248c7670921005e35280168c471a8400b46038d3e005a2eac69b002d174e34c80168b9f1a5400b45c780d21d422b3c09920b10a4e04c8292816f025405b45618c6215821a9c63306a50d5631983548883026c220444581361112137c07104dd0a6e04c829a852b026414a429781320a5a14cc0990531139e33384e689d3199c27444eb8cce13aa272c66709c9058e037816282cb01bc0b2408b80da022a057c095015d02d604a80b482c301bc0b0415f80de057a2afc6310abd159631885668ac718c42b1452b8c6215921a8c63306a10d5e3198356869f18cc1a744df8c5e19920ccc0970331067604b819c816710a4059447d80aa40f2223c071203100360068d1c887f0034689443b801a3442219c00d1a0510c60068d18885b003469140b1837202c2202c06f02ea429a1e1c10702bb01bc0ae43bb80ae43221a0c37905810c7e38e8710851f013c07790c88163025407880b0850f14d410441e38a46149424984ea83271dec39a418d85b601a40e98395211a1c2c3d8873081870f0c33983ba8167009c31286190166422c21d40b3804e0b941d0802705ca0e740598317212102ce145802705ca18641ce8621031a030c05992650b0e387c191819281672e64172839d05ca199c3108619064609dc059857f1c3e078c2708cd51b6a16fc66641e39bb637b46a18dc71ca20b54151856d225d063607b90a1219a009a061c0270c3242d433686670c42070c06192650b0e387c90185a31b96367c6998de7034a15cc502842f13c9030e01390b50cd2030c6bf8d971a56365429c852f089a2d8a061c027216a0b941ce80c3019e06346cf85a321a10636333818d09c2211a0c6c18d1a85030e01390b51b620a2c07b907d05ca024c06b845503c636746d78d9f1a5a01a416a84e1050e36b46d480c3089a0f3c36a843504c31cdc3ac41e3804e0b9430c839d06b2199c31081e3064602cc2bf8e1f1b6a16e413041e385ca42d46d8839d09c2376c6a1806901ba459a0c6c1a5216100e63e086ea804f3844703831f004e42b40d790c70126062c312861921160dbc5cc8669051e19b41de81e3031a10c42178039237635146b7806703ae0d041398db71b7a354c69c804901be02f21a0c28f1be90c7e7038027051e0a2c049818b0c4a1864845836f173219a433683bd031a10c401c91bb04e6351418f8d451bea36940eb806701d20e9486c9088863f024c84590eb063d00e601386250c32422c1b78038863f422c6b18d6b1aca073407483a521120a7414f91851ad1078e04990ad035e0684863908b001a344c683915d1a063414168806703ae010c18f80a10d821f0c36681e31a410c7e006829d05424614688428f801a0a3c13a8d1685d300cc1ff428f9c0e009c84586250c320dd4708908b007335bc01c835b1ba1009e6c58027237619b4334866b051e0ba414582730582384418f860708660d04334866b0c0e1864310857d1c3e385492c9268868338042168e031bfa17a45d7431f8cce37d470b84e1147a0a7c6de42e9a432009a147c02704ea0a2e0068d16850f0a1c6d680e11a590a1e07580dd1a81009e0138d8a80f7026481640279c0e384401384df00f509862db8cd084b701a412d419f80da067a0f3c6d10185078e22b914e833f12f425c808a81cb0a7405dc04f01de438201cc66715c6067c56d40279b1600e414280271b8646dc6df80451ba601a405d91891c4a023c8f5809905c20a6c1088e23079e03946b8810503a2005c34c87c30d9a030c0708e2681cb003468c803901320b840f3829a804f074c04780bb0072199c31286210c32161c013837501ca375c6ba8e4922760d6c59284f1160d03968e1809905c20a5c14e829b0c3218842c3910704220a1407281e31ba20d6c6bb92611a51078e8e1828503c60a1c69882611bb1078e33381e316490a1e2b98e3b1a7a09862268b090b8a2c320f1cb2f085e2c1a072c08f1afa) (ReplayFast.packedGroup 6 0x344038806f06d6193c6d8839c8f9f0e9c36d87ce904320ac0f488209c7b1c9c1a2487590ea1f7c0f488589bef22bc0f488649beb37d46fb4e3b8fc622640f488629c6f01bc0368f1f1cde05b47aa4e2f80e201bc19a83709c5721bc27a88749c5301bc0368f231ce605b47ac47e78fce13d43f14e27905613d44134e2580e2388e2a285829c431ae43a68419080e002403b46a38d46096a70bc2131c2b0b7412d474b89021d2c3af4e11809e03bc0454d5585de43da379c3d124f1083629a820c831f0a84379818f000a00446aa46f38de61bc438a86c52356001c0504d55859a3552706c0f1036202ba703c4951c070f64316417582ea057a302c05f07fd180630086710c09380639c86609bff2df46fec4fb16d537ee23683d9088130ee61d84f109de307a61dcc7309f630ea6fccdf91bf623b409489f49bf70484095894c9bf3241c4ca8123155537de3ea87e302561f6a6facdf50fe604a43fd4df58246048440a4df18f6a1e0c2aa4def8c72196a6f6c6550c5937ae348904c9bd30f946f3c53f0aa9379624984b69bc30f8c2cc85548f3319e40e187990381377e2a2855e9bbb15842af80611a2d376e2db85410b4937661f983f5006d0ba600e82e89baf016c05b4dd5877a0bdc2f94dd39cd23e3420a8f8e9b9b3e1c7c885a31f31372e3258db09a2714fc2ab8d130f11371e04a80990b6209341634dc584820afa6d6c24106ad21266e288491b3e1fde6d687f69b8b13d44214dc39f5a3b2c1508fba9b83171479447698ed20c9c2544dbf854a3ae26dec4770be136e604d809709d136de6db8e9b08923a526dbc44d089e3cd26dac64b09bd36ce0a68f249b631a2c26f4daf84060f126d6c4fd09fe220a6d5c5ad0cf536a6094906a9b4f0cb409083449b4b025404b81c49b3f0dec04a80971b3d368629f85569b3f08040e147ab8c921eaa6c7c6ab0be1248e22f89229b1b36346c7435f8c7a0d7a6c6cd8d1dc2069c7544d8f9b1e3cf21afc35f0d5f197c35787be9b3b09dc1e24cd58c6633526cdc09b012e366624984ea9b2f0dec0fc81c29b2b07e41df4d93812a025c0fd81c29b23025404b81c29b1700ac0ae8d8b0fee025404b817902fa06fa6c5c02b02ba059425e8d8a9b1f3b740d48ea29b1b068c0d28e8e9b1713e44244d87844a089c3164d8581220b348ca4d838a6a14926c0c463079e15cc2064d7f812611843704d7d85b6076c8884d7b82720d5a156c0f3055a43826bcc63f0d010aae1558b849aef0b941d983989aeb014c0454d738b3216546024bfd8b1e164c2c58bfc8d071a0c3d94d718a7e40aa6b7c5950ab635ae814865c98cb13ec6324d698a7e15626b3c4fb187935962f98d638d561eea6b0c7392039236646c84069abf116420c891d0815357601d8d5b889a028a6acc4e1086935561508d549aaf01740a14d55814246748d54d4f8de21b140514d4d83a204140c74d4b85ca0e626a4c11520e5351e2e986b489b7019c26d46ef81fa069c0e8818f0dde05426a2c2a1043246aa6a1c061006d350607a8187011534fe2a586530c590c7e1668305063e46aa69ec4670ad6102269dc10f02c934e619a837f06a134d625c83f89a670ae4698c0f321c134be29a84e69a5b11bc8184d2b8a7a155a694c13706a13496120834e9a47193c8324d218926139a0a3c109033105060a3801d028134762dc86809a371a1c33d44018b5a181a1fbc3f70042100268cc05b1a2f0f441fc4d138daa0d0a153c08d01220a9a688c24d06a9343e0ac8d0d8caa12da685c65506dd34261bb824906ad341e346867a9a0b0cb41c5835e9a07189c2b0855f00c20f4c1fc4cd586ee19ea669c33506a5333e1bb83508b5316e42d44ccd84020efa663c6790ce617f2656c68f06460f12654c7b50cbd2fde347867a97eb15242a380369723024c04885a8971b229429c4b8b8cbe1ce639c83a8914b07fc06b42a785fe0a9a447c88f09f622925c2c21d05292e0e04980910b551ede3db879696af0c5c1de45ab8a7e16aa597c2eb07412c9604984630dc12c7e04a80f101ad2bae02d90c894cb2bac0e88a6495d72bac78281d91e952bae0eb81d303b63c1a532c1d503a63cba51ed13f0e91248e1e7841b123f102448ecca300f123e602084150812236665180768a3b147445bc49309c922ce087819890a3032c06485e0909f04540cc48478c5a088401b854704a5201e0eb835b029d1f26249851709c91f1e25981648f8b04240d781988f870384023845101491f060cc90ab022e13923d8c05b21c10ade69381b900ae0adc3d847b98766083a3d8c2b50ef51ebe04882d7216d1eb609f87a786fe0d3a3d2c05b0f3f1cbc1fc43b787720edc33d47678c36137a12ec76704b91e7619a834e85230a447d5479b88b61b823ccc05721c11e4e01d841f08a201dc3a3d1af01450a467c882d504320a4438991630e8e44a23c8c31722351e3603780d68f170b64888478581e6016415a90e08eff074c0c7477d870216bc163477b827e051c085834e8ef30f242034775820e059237cc1ed014644fc37c47718e5e0ff23b7c25b002a10223b6c2f320811d9e884840a8ecb456c0f642bd88a2028a15dc2bd057619ea3acc6e121651d5617985e28ea704cc11c80368ea312cc0b1419b825a066c301474ba2b201e23a3cfe30ade3f5a3a2c3c908110b0e29e902a857f)) (q (ReplayFast.packedGroup 6 0x1a1c2fe50f79c7643d62c082710c0143ce2a085c50b4927ce23680d693c3278487889db09ee27ca878c4f909fe305a4f0c4fb09ea13f44f050ef93fa13fc61050eb84d6160a874c31b21c51ca61c58728a1cf0f642a750e58ca215f2871c245058141a61969068a1bb0d141968ade8b0b161432f4a958b2a166454a50db86361802652c507194921f648f887c9ac30e2c6b050d9806600840a150d58c5e1a2433d50d3892a00da868c2f70759433e8dc865ea19b0c6c16450cb8c860e2c3404e4184d616023c3c5410c723902367c6cf0f0d431e1ec83d10abd089e113821d0ac1402e31c900b1bb543162c78deea16f166c32d50b38b7e163c81350b1a0d21982394c72920b942be2ca85f2a15b11b42f050a7a14e325a854c64b0af9429e2df8c8ea14b16e42e28c0499c316e42e28ce0a14316e42e28c9091eb04ac09488f48b0b16143da4497892e18b2658c50b196142761c28e6491c704ac09488e29a3718bc68d50938d1a14e2846c5b719291a0e341865ea117100c2ba4c0b8b72165479b4c039806302a842c5b9204d392e725901ca10716fc6bc507f8ade3cda407c91f101d275e122856493ab275c2ca89d49adf0f946b7507d85da180283ccef51dbe14bc77b5059923e21ba827c5971bd141360848144a0872b1c2e28acea0830bb42f0474b81ce1d2a0c7c2d1031d1d4e12387528f5f074c3d74737820e1cda37cc0dd0df138860738e209afb01a46be4d5f81ce357a255c63b09553da604a8f688f7303e43dc4e9b808a3a6a6b9c58b1ae50af607082bca07b0b9494350358d1a181a3c9c0e10f251c1607587048acf115c2b34e4980863922694c37f1a5140ce2c48d2aa0630e2c82f46ed81b61bb26e3c37d1b8d40b609b8d38a0330acc80c90e1003e008414a80d50881408e2b986a2a03303240658295006a110280ac46f05da035a807c2f70781402e3db865e9fd718a42c146a3800e1a8a4efc4ef13bd3eee2ca858f173d3ee67f18fef0b463eb2255c4890955277e27e84fb13bd252e322863b0c8233ea49ec94b09de13ec49e494b929613cc4744c579a56155c29f8c569f57165c2c8859b19d930266018c090b6e3032601c5bf0b72300a7cfc5450af92ffe64983e718b52ff62c485970b2a301a5fdcbff17fa2fea7b4c06d01de1db27adc051020e05dc09f4f4b8c5a1cbc79dc54d006d3cde31b90230cfd159e1e584490869088e11185669e6b013420e855307dd398e23584e30a4517761c0868d1cc5086e10d826e8bb7176c06a85dc9e5f3bac72b82771dc93c4e16880ed0bde40ca6f5c2091bd6081a70ac5731c291b8e36186e304693c1e27392788d631ac433f46f980861be2770c1ab03d93b76271819c9b0b46ac38a8d849d73076425381509d470bfc1d64e4f837a19ea03ac1cb01c601d2398c7310df539260d480dd01451be60d486f8923f247c724806d1c9e39ba6b1cd630be11d960128019028901d60b6876500e93a6e15280a49bbf16b46ef4e958f76198248fce49123d3a3e3b584a29d1706c48644e6d81a21a441cf4e6784321c2a732c683232d398e2d7867a9cc3452482e4e5d8166003272dc4a509a5393e73b84131cd9392e3da872720b93926207802900320fe2722c4e30de5390632d86650f65002e3a6910d208e444400581509c7715142b04707811e1c1a2c2c727068d16062c2861b0b0137de0e58f3a9be300ec86a491f923e108420a8fdc923f3f3c20d8fd4917b10547e948af9f520a847dc48758a7e37c433048598c6e19fa415c3cf0869208639383428fcf14f42aa4769818e059c1078db28e373a1473744c390b21f9c261871b097e38ac0638167041e3a2c0368e6f082e39da38dc71b098639040a68859018e059c107802500321da427a8e4b104d1da60b380250032392c415471b8e36393c42c80c70986059c107806d104222bc43a816f084e38ec1ee8df70c9212243b484a2915f034c03788ae800f0054003891e9043216406384c302ce083c069806f104222be2928f129043031c410471b81a601bc036871b0a4a396a38dc859018e130c0b3820f00e201b47328359029a21944578df71c8a399c72e8e631c9215bc1ad88bd0e363982732c859018e130c0b3820f01a601b474785251cc93a3e42c80c7098620860b3820f004a00644108e4b9c96050c6d94e4f8fce034c2928e4e9d1701bc21184191e6e05b47b44db380de01b46d94e858832107c7e74e558d6642ec2034e53947a028a42cc68b09be192c7248fdb10b222f42b78fea9ca3193c6d84e4f80da393c80784231d09393e20c84171d1539362d8867a9c97193c71748f9879223e238dc71b0b093926069864d0a493916063806d02ce07a41078e649c8717842c24db3916236cc72b806f00da389e0b48e589b6701bc458806d1cbd22c6458816d02de3b62458cedf02d63c2a434c16d1eb51f9e3f384c302ce133c3268167018e36c41078e288fcf130c06984bf0a4a38fc72287e701a61494037882f1b6622c242cc0711f291f9e0389015201615bc7cf44c38fce38fc7138e451c7e034c2618525099603447ed8e43073e3f2443488590806390242cc87f07162162434c8690716235a722c0d301a201c432584df0b0a1a1c2f04e4381a6130c2928fdb1b62192c7208e43080622f645e84f51145390e2658e2a9c8322bc27a88949c7f) (q (ReplayFast.packedGroup 6 0xb5c8e051b1a36213aa682c2f30bc9190e3218d04a50740b419a8372a5030cd46f6437386e60daa578caf10a0a2bca93fc49b032e49f48ea84eaa4fb13942738441032e41125a5c65324c218b2573cae7169549de01e80768f8f1f1c0c4527586e249ce089862ca4e303241ce526f882e108c73744978caa125a936c5610c520d3a935c5610c52151c2a4835524d304cc01b5267866e0ce401b526186764982924c07101a24922932c4b5095e18b2931c0c901961792930c33d006d497e2f28600a04b18dc812525d8a4a11bc30046b18c6e1ac292cc39d06d9343e8d680268cff19fc8658add0a0a2b6a56cc15906d5258e09b835692bf135468784cc92b30e2c56c495792ae257c285895892bb258c281895c95cf0e2c5734b3f967e13c459c52558c9e4932929c10b021a18b2590c63716414946065820ea49f192c2c1524d867a0db28ebc1c523ae355a925d073037d4926037839d06d5491e24d84e6a48b18e465c52438b720e2c813508b8056422a6f0c53f1bc12cd631b863d16692b1e69d81c09573162c2ca8ac6954b2a942788ab8996f16cc86a463f8c7e32da920c0c9073d2a5e5668597152d48fe29f85a4a47b0a046ba827aa477163467c52399662196a91bc6910b663352807d08523e20e148074b0189de13ec5804821845e208291ac22f216342c43058e94a467488c1a7523187160e9a917c4951c0e0f6a8afc0c921c12abe55284fb155d422e00d81431b49359e2db908a98ef0e2c6b346d3a2be31da154c6d30551359e2dc82ff0f9d2c8632086431641305e065852696272c4c2778c169627359c63a4b03962613ec58151c181fe4702916cdc9198148ae3478315078948a627a84f715f9472e328862d1e77152c79d454d8a9a472a1a3c22f068d489e3288f4a8d0718dc3414e959d2a155a912c2d101da4222894c68f2251488e11c8247006d4886329826b243f152c2c1521d8456414a90dc4f509ee308a837c65520dd486624a8d3ea423484463c521589ea48128d0d1a109013a563608e949b0b0b346c24ca98c7a32a2231c4630869484e1928600a42313ec620520d83ce1a6c28851d7838a060c0e14ce199c2475c674520b865a04a41a2520989ea326a903c22b069d32ae28285071955255e282850712ad1e2629f85a68da71b4c3c44c7389ea31ca276c4f509d9344e196822f1a25481627b8c18a40716346955201962a25340a68c66a3ff181c13b8426a3fb16cc33d51f781961492812d0250cbd47d61248562a3e7125431651f18b7245ca128c13b04a20d528f7c4df0c9a133a8f6c42504fd47ae2dc908ca3d31cec02d81c4a3cf37642af51df8b72432a8edc2ff0be547661fa8562a2af18742754c83a2ae320a8ebc5b719c524fe094893e990313d427b8a9a9893312427a84f71841312664084fb189147562358440a3a718dc2dc86b0a3a313dc60e51cf8b720bfc8b951cd8a8a43928e5c2650b0547262a28562a387194c2c151bd8b5a38ea8dcc5ad0ac91cee0e0873b038930ce2dc85f0982b007c01a83f897d730cc60a4bdd97ba13dc5f551b584961592276c4ed17d146ce396825506bb0cb431e835ca36311ac29251af923e1f7a639c4ed18e52cc631b863d0c722cc28d4c15f06d5469e2a4823b0a5538ae48f8e2aa34b11ac8be519f8a8216dc2d3519d8b0615f413485e0a33713dc553519980da109a8c9c5b91e6d464687081c6a31f11bc28f518d818a083c6c8518b8196147a8c4c20f038546061708294a2ff092c2b1517d87a211028bdc63720d521662dc8858a2f311ac8bbd097088145d60fe83c09b1f194c13585450afd346e2d68d1a8f9f1f3c34044778f7611dc2cd8d8ea2e735948cb4d6388f6166c6b19196a2e308bc2ca88218c6e2082815c3d1088920868cb902b0f6a182c4104cc182ba12da61cccc109ee13b461c4cc1998213c46224a0f941e13e427b89e6941f311427f8a0e994b14146524cc5998a13c42768c48998b331427b8c3ca2db09d42c0516b89da13dc61f5169865a41aa657c50b195d459e02f83faa2cb152411d8560942745944f584f71425459627f84f91891417e23686008a5b0e2c80e8d610f6614b4810905e9417282c27b84f913c5282e62084ff1415458666e8a9f89ee31524c9d161153e13fc4c9516189ee13e44c750978b5a431a6bcc5c521e6425c6bc50f98b5a43e2588cafd09e22c42354c6a90cb931c663884f1183531de63b84f1184531be63784f1183131b66b58de6982f13c46104c15982a13c42768c16982b305427b8c6c986b13bc27d8c34953b13bc54e515f89de13ec61f515d8b8a18fc33f4ca9865a1ea46544a9d89f62a7255bc4ef09ea2ada619c4ef09f613d4619515789f6312a8a9c0f1015d4546091890ea29f1844309857ca2972a6c27f8990a28f13ec4f5514589f6279a8a1c69f0e9d45061918600a27b13ec27e898ea277141c33f513989f62a8289bc4fb155126ae27a89aa8c8f0cb43238664a26b0c94303512f8a821714845512986460ef2893d1bd0c0d44968e48606a243194c1b8511d8a8a445e32990eaa22b04a44725069845e35a6834901c97a313d45e843478cbe1ed43c187271ad212841a3510b89ea264a0cac3250329441e2cc8de8a207193c26f510189fe306205bc059016d43fe17b8600a1fb08bc87dc32d0685380e1eb8e02a1f3) (ReplayFast.packedGroup 6 0x44ce124879ca1070c8c9575033a10644cc81946cd83f2030a360c53f0d821b3492f8556a57f01848bb443981da10e2907c065241d4af6076830709061a943924aa583222a9403b52bb88be0f3c20343b1876a0ec433d52b98e860fba73ac0fd091e12a212bc2570aed2196432838b105121a679288691ce91c4623382130e214ade48f8870a56b0e1434152b38cb21342958c07100de0daa956c4f509f21fea84bc32d212d41fe2b9907ea2b7038c0f5915b00ed401620a9004a5571fc428387e4906b20a42838834a54f222427a84f711014a9627a8888a53f1954717527d80e201bc936c6290c360dc2814cd2b205237ba6a3cd4700f1497e3c4822b050a0b0244cd0c90591222644484fb113149763298e2ea49f1514038924ea4b30bdc1de52279b0e0a6a710c4591c4144260b4922692c70dfc4b150f186ee32b2128c37f04a1426634890989d3713f487849d78b62275a70ac0df1d3508f62d8823c82eb041c0ba400b80ce002a6c0c5731b02442412f47118ae61c4470a522783964a3a46cc41f008201da381c16d1c42106482387030026001446c51d782f24a528d3d2671a5145fe028808a9a4b0df46924b198abe45946ec4b09963213ec584517980be0fe2892c33906a1425e090906a936326c427f8b08a0bf0b9c9434e25a24a17f26eec33d0676194c7128545244237648bf9260836f16b40db837f049249b26abc097013613aa687c6730c0d331e0ad837092bf1184270882a892f498424b41e3812e026c0f18db882af055c1b847a58626176430041b78b5a18c40db8381048a0c6c2b2856105921884314861b0f49221e1bd82011959211e27784fb110d063e06f818e8c7f18a430d836e836f16b44af90350b5a06dc8da8ddf12be211c2b292af0c0e19cc31f925d1aae032492f4847a436438231fc5ad036e257c30386730c62340c8d391b50aca157c2a3863f0c424abc30d86292492211c0978037012e02548eb4847a49219cc6d2884702ae2a761b8836f14e7099c1ce463f845640d431f495f8b5a06dc2af861b0c521594191831304e249642d681b70abe18843188d03234e46d46ef85650456151c17b83230c7e341c4af832521c209dc1898a730376134c66390930a361792539ca7303662a72552d0c10d692a760ee84d311624a92539c1bf252a29ca4afc5ad036e159413883130646157c30d862924b216b40db91b5064a43842b282770626157c2a3822b234e377c681863f0d1a257c09790450bca17f24afc1fb037e062425e8d3a8c7f4a9c5f5927f24fa4a848228524836f16b44af868d036e181a2bdc6370c7d12d62bd862c867f0dec10081c6836f257c19183250f6212d419f831320aa16b468181b72546492454e8aa5036613ac8bc84e6954b06fc04b905e953b0c8c82a81b725460c943d882f7255a492a0dbc95f06460c943d884b5067e447418990550b5a492468783f9005e151c84b8561045609c494f811b036e05e41b583850da62c4c31b8b130b0a40945528a9d0b8a2ab2687c1fb0036017c91344b58d1a16b4318867b0c423774687433f864a0c4c191895f20aa16b46818631255608ac125855d047609dc13883f91bba0cfc72e802f005218b417b84b50b02175c06b44b5a0aa195c25e87c9096a4a8c53992ad83ba4a963698b1320c61efc36d83ad167d29ce21d8925124e418c3df8a730db648c4488529f83f6489e0df907320bf035c28c909292bf417c88e9227243616b482f911d244e181c33992af1a061ec4958824b24ba13341fc8029005e257c300876d08de2b6413385e4a4bb083c6ab5227a0be447419287b106260c8c913827109aa13341ce8ad8a44f0c4c192832320aa16b468186310ac21884314861b0f3e006c00c805f244e13340ac839d1a15489e91385fb0bca37ec94f84e52549489e06b92511f4a17f282fd0550b5a340c31892ad255e0e6c958822b0496157411d92a707f2377419f802f004e4acc913925d20be2faa959c5ad255a4ac42ae8ddd1a0618c4957839b004e415411d833f0c5a195c5f584b120bd4ac631885ad0ac21884314861b0f3e015414152af8d1e181a956d0550b5a340c318832506264aac115824b0aba08ec13b92a707f2377419f828b005e1cbc956922709994ab6953865717d6147628e80d6a5570c4c2d686311c76158431086290c3615243cf826f00aa09fa954c4e517d52f765ee84f509f62f8a953c80f10fa247c6b48822847b152411e8560844f089c14d4d57838e070c0848d56a4bf494492f52a5a4a2492a951c05f02854a866cd927f006d4a7e2fe846f0bc94a762a48f72a48b12541ed51f38caa47ca4a5c94b24894a4e1bf81c7038604cc9494e2789f62ad20dbc05f036e0fe41e984ea9163145c690443f9efe3b2c1518fac887722c472f8e271cad10ce21f843b08654a6e51d84fb14714a4e04b8036a48f49c41074fa58ce6071a7b9c5ad0ac136fe7d28dbf1ee5486e93186009907486c641517781364a4a82fc5ad1a06139482f917694570e2c5154a7394e635a45684197832e491a94cc2e1052d37b62498deca13f3edc76082a51ef110ee848909f054210ea15ec04705794a5e10e8298a52b043c0ae529387a200da948c4450a8e0f44295528f81fa0542946c2f307414a2e175829aa4f749ec013528987ae49e2942c15f06e118fe4a5863ea383)))) (q (q (ReplayFast.packedGroup 6 0x1e725f4c4fb17d13afe27d8c369d7b00cc010813c94bb29740918129133129764fd81211561293e5348a5d08f2293a4f9c09b00e20bc44f94eb5813611ac06b4c0f981e3afc75a829f1d794e1633886790779335e7918ef502d639ca65dc503197532fe72884d0994f329c2838cbe9987330c6558cd6a6031874315836e999b1a441bd8ccc9c3f4c0470f4e6785aa399a688c37d067204cc68853838b6214aa9c0c0e9210d43fe831838b0f7e409436d85b521fe0e9a9bbcd2909a12b1e56381889f4f0cb471e87b5203d3dde314861b06d93dd62d882451c7535ce22d81db0dc12fde0b38141087524561bd8bf6922303a49bb46f59222249c1c589148de30dec1e0426188b6038422684e103221bd437882610d8a10d400480a2981f303c7d382a31eed303e15282a11ee91e6e075879a97fb0ddc8334bfb97f635cc5fe8c0ea6ff016c8bb537d8a6a4cc228ac52f0a294dee020841f26a54de620c9352a6ef0b4c888476f859e116420b856f26a21d7c88691630edd4dd623682e726c51d1622c84110e894dce0be815ea6e3106c69e4d7f839e35fa998c46b266149e623584e324f115e62948480896b15e425a51fb839e47ea005c00b080d4dbe3528480a6db10443bc536b894e102a9b4c0e7241d4d9e07c878ca6cb17bc4ce5143a286167a939c11124e547ee22d91faa6c701b407b80d6a6c306840cc535f839a0b44370535d81220b5c888535b82fa471a6a1c72f1a854d660bf935789664b8212cc03f26a500460088258a6ab00746a0535381ce01e22cec59d08114d4607685ef090916768a1859c9ccf0244733428d8bda0a32967c535096d45561a7906700ba04fa8a8cd2117d50cbe2d7831b065d2d165a1838b15bd2b865a2838b15c128ae51b8a2b14850a36076828c9d07086c141495595ce2eda47dc0e322a923de47a895491bf237c47b8985025225fa47bc1210246289a46fc8fb11be04ac47b4bff97fe33b20a2c05f0289267622492ce89b7136c00589978026101a477c8ef13ee04a44cb48f591ea45444ce4add87162b72291c52303c6035a569c38b15a52f7e5f384fb17bd2fce66a837b02812fb65f684ef17e5306e20c84111d0521ae48f905909f621aa421c4fd09fe306a41ec1371b4900b642184fb1079008e01181fb0fed008e0168022912f09248de4023812a025c01181bf0fed1df604a80990ef9220e076831e805b00b4423c847112e13c44415293840204fa016cdb90a6a078a011c023012a00bc015801b005a04fc9498142a69f008c04a802f003600b494941e38cce033c0f1534d8ce646329a5c095013219c433982c6a693187c314857ca68f09ac1404d0f8cf2343a9a2cf5302da3c6a9a1c16b1dd922be4578ec4a68310942b24feb8c3e3faa8abc09b012e455a99fc0cd07394cf60d281ec96af0de45ab533b84d6160c314836c8e17084c16d870a9bab186c30f8dd4a67309044b15303833213aa4dec59926050d161a284f309de26ea1a2c9bd09fa2dca197c37d04820b0208fc32f023e0d1299bc0f51ae94cd610184cca1d7184c30890ea957f19bc33a860695732ae455f858f15814cce0d08e52a663138c28f532fa4b615fa0a9c0fd02a5452631e914921f5182e30583429947328c95d50a3a146155249dc4ff127538c61fb8e30a65b42ec39f532b88b240dc95d4e5381c24aec2268e52a653075c94748d981ce2362993c44d0e954c961018caca64718c4317931ca643163c4b7531f921a08bc4b8499b93fa04a44cd531d991632742c48c92a40b13dc60d4c79a40a31e24b4c63112d24c6e2c78595190925a6318895d9912162c64843138626099c140495792ae25744b450c7a18e110298ccf971e4e0d6c7e5531785ee1b0298ad253006d4c4e0a384eaa623196426a530f8b621582986c0f50411125e24b8036a0bf11bc82f52898b5a17f26b3c493251116462c88d66a61714bc0f853098cf2070a983c6670cf54c1627889dca4f749ec1e88026a60735ac88345a78b72169a980c46f25e54bfe7e1856f1f1525f6819897ca5fb19442a6921f006d408e2339022a5f7036c03c52f985da0a6a97bc26b04f53d060d481a71e813ee62c48fb88dc7011415286e31c294bd61bb83c4a5e70bcc2f047218d321c824c3c4f1130d1cc601d873082a304140a852f1820a0642977c37b03854bb66c382949c8b11ac72251e5a3ca0c12782c1cd1e091a8e2b786a2a5d70f3c22f8408a5d300ec03b52e7885213923eacdb30fa9468e1b380c2863f085414f831e829f072c8d1814ea1130244166829f21110c2e166830aa5cb0154212808aa5c71a8436452e1821e057a96fc05102854b7607a820ea5b71f3427584e7234a158a96cc06700d20d8296bc5f10ace48fa96ace1104f10d062d78340a5a7041c0b04e3d825238f2841c5ad21051ab6244812909461ab480f52d183f20dec65652cf88ae120a030c06104a529260948a48a59b175c2bf52cb89ea2922964c24925920d3c33c86730ece1582964c61f0c52137c3388560a58f0e2c81252c586ee4b0e19191290c0217641d052c1849215146eac34f0cf215823e6c62709ce13ac1ec91d48f4316fc69590330f060e143d08dd48beb1f2c3e687950d56376c22585f4a4b3409c8b9838524b13b567fd8fbd1daa0a4c1508fb2a44b116c0ed9224a55f0ddc3ce525f86ee) (ReplayFast.packedGroup 6 0x1102395c0ed083a4d92351d323147a1f0a284c0992029000e63a80031ded0aae047872a80073bd422d840f1de232bc72b80e700063bac16786a31df1000e073845b00d2103c07c895f090214a42848b5b221a471435e8cf51db2076400192171afa0b2c16a8eed1dd20ecc155820f1dca059c8ee4003800601e267ac0f900d2354c6a8817d0f7208241078eed0772076c6be935d011a024c7748e8d1de6406472745098a5203e403484a5094e14242818ed926e605f43dc80fb021e08247768edb03420b6c04790b892bf01a43af875d0eb644347198b5b094a129c76c93730056043c76d808f03aa1b8416582dd26ce3bec236895f1de52d6e2078b5b081532be7788ef508b633d43a4910d0d2e1d7c039840f084a3bbc77c83c91e6a3cbc2f780ed090531d677b8ef508b6103c76f907901d612043af910d18ea0b2c16a82cf1dd23bac77882ab1dca32bc72b8cf5884a3bbc5ad8744995f00fc3a54c759dea41e477b845b081e3b7c07584810eb61d7c88681cf00d21b840078ef71dea116c2078ef108122d6e2b78ef88e83115c0758d7f0e812b9e6578cdc8b4b11242d247b7a18a1edc8cf4a6da00e3ec42d1900294c701b402893148abb15748774a5f94be29a4536903314c52b4e52e88f10256242a559c4ff1845157627e914687f715741fd4a23a0920542503c091059a44424ffccf519f5093e2d8824f047a37622bfc61f0c5215fa4dac31b0ce61002380cad316b508d62e78701046923de27b89e4849f093c2af48f591ea23dc4ff81211569266e2778a06849f2fd41278564848708dc12180368e4303a4182872103e5051682a8144931327642cc8a1683c307841c08344921b13cc63a41e187020de40f08905936a13f459d41e1a7ae12f41c0837d03c21ca6486872927a62412394c1210e5124369e9898883c34f5c25e837d070222c445981e113120df41c093d7116212f448688b303c2145c4cd899f93fe13ec4f6499ba2f60cb44cf86551bc907860f084fd1235241627e890483c30784394c4fd14f107860f08517092613f427f8c230e52343456b490d87024f649eb84bd06fa12e445888b30a2e0de42498a231a1a2432479c8f31336048c0908ab2921b05041cd8ae71dda4f6c479c95311e604ac48653db9dda22cc78d8f5302d606649aa8e6a952f2df42c78b789447288c27e8ca0942313dc27f8a10952b2a5454b53d989764f5e1c089e0a21713f488548eb91d213d447553d589ea33a28f3c629067a479a50eca1d09fa326a9e9d3d31376238609488e0a7a704ac090891a9ea73bb47a981691e350b5e16d82d71f0d4f460cc88b0968b2d145d3538b89fa26fa9bac61f0c2e18943159226a6db04440b2536b8c52187c312862b1b0e46ec97c857e964718f431b8b2281bb072406e4d45859e351289dc46526d51906320913a9837105c60d517586f645d247dc1cb11f510e622e8438a4ff00c493f418f83a6063a415c45f105509662118258a64711649b652e98ca24e2a85fc09b26e910ce85f843292d325a4991434181b64ba218ec31d06814bee01d92faa5bb05ec96e521f8ca2487a820c46d2081252e32c894aa79f06bc7d5533d8c321884940c5830bb549ae1bf926aa4eb0cf493a4d8185ba360293fc01d24fd1cde00e8736a2c718cc9404ded8cce37b24a5c637129543a62d890e89d073a0c140506181e22baa745c0f11d15201e02e906081bb037499e415183a20542008d0df22c6004440353cd843a0a4a9e5c2ed17091c5e16e8716a1ef16b42eb90f68e371c6c7ec53c986f60c840fe83c49b5718c46d54d9586f636529e3c5451c4615f41788e4ca1c709b41144d659aca1972726c46f0bc134060fd853899ff18c47264cfd85e20a0267cc5b106f20c5c8714cf599ea33e42e28cfc99eb16e42df8cf499f733ec68085b719fd4d169a28e6aa78b3d7c794816d1cf137c6046806501b637c29e1c37302b91c5e23385730e2d4f060e781cd1cc933563488cd4a77f03e410753bd80be41540a153bb9e9a3c5c0b68e68a77309e49dbc2ef04dd4ed605d8188a767116424152e3808e0fb497180a28c1708bc3c187270c16155a9d8c3150d1e1bc278acf6f1ef20d6c78a53a9884a0fda609c5970b2a304a915cc5109f63222682c321078917ee17985fb20e20dec68293a9012e11bc91588509a0b01c4179846f074249f48e18d04a75f1a0c43f53ad88de3412381c4590e054eae0e581eca7530bcc3b680970bf74bbc1ce45f98bf617e433d53a78d160ddc1df4f339b6e3cca6dfc09d054236fa9d2c01f006204fa549c0c9040d2a3e5498a8f07ce2a423b8c05f0ee14e8e32589098d12137a477c8ef2746048c0958908a747253c0908aaca74303c405a539f8b721e229cec2db26d135662308d589cab4de422c8e54a737070c02b81c0838b017402c81c4a733247495d50d3821a434a91dc1471b3109365fa824d27053eae084819c99d711b43794bfb97f63eac91d85990b2633aa91dcfab247633ca9cbc089050548ee2a88fab24754e562ca90269a9f011c06e81a51a9e0642154c2a90aad46d65fa8562a19b16bc12190cc96332c648b28bf51bb246d29c9c68f0b5e0c7430351d98a8a47629c8c377255e01748334139866a04e41a9538f83c238029c6c38103814e2e2a5857ca7130cd48374b958c6e2e529c3c37d0482)) (q (ReplayFast.packedGroup 6 0x64093813d024207d46d983b306d620a4154880503de2022154c12100de01c4001880f003200940318127027a07d46d983b306d601b466b80c7062e02bc6fa8e8d0552027c22887f30ffa1ab43fd42a9910a20444128fa7110107d60908063024e0aa493e800300e201bc1b58385101e0c8c03191c303e90aa63f2863b0fba1f6c1968df520d507be0f787f31f4e1fea0f7d09709fa2052090c019004a018c093813d018e203c0018317015e1fbc4058803103a04840f78e8c824f203c001832300c601c4037812717fa34246678feb05521fbc46e88b5106623346d9814d0ae60ecc7868f308553203c0018377024e0d5c0388ccf1fd6213c1158d0917fa20a42fb82a907663f2c786882d058620ba154c80f00060c5c03182f71b661f543ec87e90fd614f41548f41035a3b8a0f7c09f1121049e0318025003204fa031ce2f00c6049c0f745f78492000c19185f70ffe17dc39c4127824e131c40645f78b16165446941ef80c6049c0f784bd101907be03187650006049c40782f700e201b401484cd0fe20c8c13f824922ce205c0f787bb0d56209c43788a71d0a17da413c06d1d121fe240bc249102e166c2ca8876903f0ddc3488203077d205e001832310f616643ffc0030646092446347658006049c40792af24ba4ac41c287ff10fe21e419190b310f5018e0018063103e1a443f882030eca14e46668501070a205a40fc0631c55205e48f93ae901f01c40368280901b4ab44444801923e21bc3fcc4fd0ff11fc6001806f00da080c0c447ed8d220dec89541f58fde1fb43f890b30fd507be414865a82e307d405c81ee8297052c79281cf02e1122e294800300de01b4012801909163bdc9498868891711942454127800601bc03681f9024d04960b39059123e21c400180c700de009400c8143101e4a9c400812904020a1c09247e38b6e476a3e9c1050fa51f8622c84068ed3163c3b4448b89de14443bb910d0ef2101c24584a28fa7135c0c847d18a2e37923b4c6390b6e359239cc58f118915ce2ca858911a9018e0318881098e13dc44440d1817201da001c00301a21f8c1d4d2a7098e21aa093c1370311034e0e781ec81a3000c43584f509f6222426387e080c7131c952400390d6034c42f806f00da009400c816700c603440a1843b0ed214d425c8003103a22d409481259db23bc42538ef6800701bc036801902ce00940a184b9087614d40388125024e04a477384fb0005049e036806f0032059c0128143087607740388572824b01bc036801902ce00940a18cd7097214a4207863d203a1ed43d98727064e482c40b8489029a12a478f8e591db211940938b8a81a3018c0b3886b081e217c038806f00da009400c80d1102a050c3e9843b0ed2077425c8cd7112a407c3da87bf0e4e1b6c1d4838506d6209c82e814d0712049478f8e591e2e11649ce4573901a205c1b5901f070a1ce2068c0d31151018e42f80d100e201bc0368845277638dc71f8063115615cc413839f106915ce038806f06d649741c2889d1145018e422806d00de018c4348e3f1c6e01c49dd885f01a21f449a28683073e497446b8573275a4f123e8c07100de0e141b588570716207a031c85700de01b4422885f1c86059c06984d10a02424c92484ef0a7239b49a28e290a5221ac207886507161f4441884fb00c5390e43584b9254938fe0698e2e80c738dc22c806f00e201b49dd8063094e143c72c8f0b01c612043ae875b1c661b8441585c305aa3c849e290411e31211606988451c5f22a427d8890971713ec3a548459c5e046c0ee8b8b1c7e18f432f87bd0dd205c40a688449c7f031c0b3820f097221aa5c5c1dd10be01c40378b8b104e13ec4124e2f818e059c103820f10d634e425c881f10be03441cc806d1c5e31d40a6838b171138be0378f1b0716215a5c5c36b1c5e0e1431a8b8a913b15cc812483587164d12400c06f00da062421d91ae8fff1ffc45184fd10011ffe83687b50f0608ac1249203113a13f43ff4687898a4a9a069ce3f01a507a629e84890c8a0f9485140d390be0344063807100de01b41cf80d3098a12fc44484c3106a132c955820f03d24eec9a2835b1e15034e068839f10be247c0698071104621fc43b838b249e390c78440d380e2034c48f882310fe21ec1c586871e12137c3258e43a5fe21e2069c5e701a6247c41188790b123c22069c0d301a201c43258e429e1b0e14784c07100de4c62431c5b70be1217e43184fb10bd20a631d863d10513a267428e89200a4032175c2eb26e93a1e5a7859916c93a167428c1b1d0d3c160ed920c822f045c39d44738b7611cc2f845a58b4a17c2780c033004a34e43a9879c9dff11343764ebba71a02ea74cd1bb0581393e04b80d689b705fc0b1400f88a2011c20883c90e8a4cb41f7400b89b6003c00547418a5e1d02233c46708152c8e31d8b229c3f024404680931d7537de2d790349b5b0f246d64497a3e6125a6dbc7490d2e0fc26d6c06b08ce443a6bfc6670c5a126e24d8499006d35f66db8f331d32114479c4d0d89fe307a67dc45d0bda121267ace1f004d0a3627e8c9c843308641464ce599ca07240e88f0899cb37dc7804caf995e07440e581d71e7932be65781c903a63c32657cf051dfd31d69a18e6a988f0df46d64b5b99c2339251ec22321220db2508ca1113d213e4623495f88da) (q (ReplayFast.packedGroup 6 0x16d42eb85d9204a0c5406b838522e927464d18370939b016c0e349bf9f86357c73544b5896a18024dbc605084d12d67238abf0969268e19a815f020e0d424b3cbbb0b322f1a0a4c1491d0e13ec490cb770b322d4248bc9170b32248245ac8b5262105260a4865304d643ac88b8e41118e15347f586210bb2052401680d7032a021c13e842705d21fea45ac26b20de2b6445a8966933329d42cc8a7c932b196426949678afe17641ce493ba27a452a49cd137156924de46e8c8c92630c6c6fb48f1927623a246bc08701ad231e2eb8580916b0c8c9a392f700a609ac329802d02ae22d40418803072e4b3406b48a995221664555487795321664562460d84d6194c19a860d06d921be5f88599191921964b98599127118363d2839c871b196426641498cb20e340a48bfb0972235a0a4c659071a05242cc8865097a165425c886f126e2fbc31b85990cb2183454a88c710ed219645488650291234e27e88f09153231c0a48595115205242ca826b071a3fac83788d318fe13dc60f48d382921654469863727a9234e2ca860d09ea259a1c6c659071a05242ca858b192213ec63044a98a32035a1c6c38d0292165427e8b7c871b09ac32988d70292165401684a9071a234c4988999244222721c6c38d1405234e4ca84a90292165446b893111a5265625488d70292166432c84c713aa235c498c02d0719183609485858cbe161483587b50aa6183474748d391e2234c4fd4923956213ec55348d3891204a431d901f0f6a1dac4698584923f11bc481c2e701ad235e0a485950f79234e2a984a28f7b1ef45be48a9a3362af23dec4f5173505265d1859b16a6052425c88cc8dd3081419080c282930524286c9bf09fa2dda254c8a911690e3e27e899482af0cf40ab414982923eec9154149a4562ddc466802d11a605241c6cccd0fda0c8446b4149829205ce27d8bc28293231c135865311ba418c3df86db0f7a1ba43d983270f6a1dac31b859b109a29f45c381291c7a12242f5905b0b0a128c1958385071a0e3c0268375029212a40b9850d241d237627d8c5491af42643518e4091ab146484c48d39242166c46684c716a5233690a9210918f194c816837f066a00b469c8f010f3a09ac3568371243e057a462c4f718a122d6329933a8bd7418c3df86db204a17ac1d348ab97a634745eb48a9873a0bcc720489d866a2ff444e88a7820e0dc2452d275250904e6123813891472fe42cd8cd8913b1f049574895999a0e14448ce651113140484c4885840a3412441c8830be11f1e19c87c6910321fc87887a3041121fe1bb912890fb080c06147c783f6071c2ee80bb0f8e424a0f2c1cf08d217340f284ef241921ee8f8829f273d1bc634882010de121e63488dae90ef13f44ea487389fa268a438c5b9091521be6008c13182101d601f80748e031c0459b486b9b0e0a621d4c3a913a213c44e648698a76204242fc85f09fe13e45f148658b2a284242fc9d309ee273242bc9b709fe2d3a18cc30f0632035a422c0e7124520d60658206889f113c41a844d08923b0a41acfd108a23b1a227cec91fc2113c7e94833859a3e1a418d07325dd20be13f882904f520b613f827b00aa20a607b808a904f0b9c67e482584f64d8c13f482388fa38440e3481d8e5e0ffa40bc1232229055619081548a1303cc05a40038006142240ac0031c9d20460018d7e8937000c24d44978006125a403c003100d090e0018242849f000c127480f8006479a0cac0030329203600191b4849b000c126480b80063ad2404c00321a520160018b8c9007000c79d48018006472a3ffc00327611ff6001937e8ff7000c6a147f980064afa368c0030da11fce0018b4a8fe3000c5fa45238006148a0aac00302a91fbe00192fc8fd7000c8d347e98006417a3f2c00316311f7e00192a08a3b000c28e47dd800649aa3edc00322ed1f6600192668fab000c93047c18006488a3d0c0031e951db60018dd88ecb000c9434753800640f239cc003163d1c6600188a48d5b000c3a946a380061db218ac003062908fe001823e81af000c06b4037800600da091c12b0246240a343c3e7126117de27d8bb88b2308ac6d0457389fa273a276c4fd11c9130e3e084e883eb07d45f7448b8d564c5c2f94477969e13ec5a843a989fe13cc5f042c389e22fa2154cafb20d2291a0fac4fb17c907be0019232829719e45f94127835e081a092c7191a89048625386a2818f000c09d926880e31a342fe406d88ee42da014c10702bd0066939815e8007000c014806d06ee0064345834f00df187c26f406da54e00a425d891f254e00a434384c900d900660388019005201bc95b84bb0c9a22242618501096e124c48f84ec80e31a1c01440258b121e8200cc0290d0e0ea411580030052009400c8071018e247c3ef8121274e36cc1c2813f1b9621fc43c8887259221ec8198876824321bc00182010ff1031e25284ce80e30ea448f84a500db04943ef40638a821642014c0290032049c1ff801900c60094063814300e201b4124827e818f000c090837b101e0c5c06380192322000c0908201254d049e8cc806309aa018c8d7812110fa000c100806300de009400c8db30236050c269929f094a247c71b90591046407427787b50f7a21cc3b586e90a2e052c245412182424ab444484b9100104864078003062e018c038806f004a) (ReplayFast.packedGroup 6 0x2ce2451c37f018e1f641a8489786fe00b49749349018e0d423ffc0c9019607f41d087fe8b0b16140a48593120a43fc43bc99f09fa2aca2cdc0c9041116162c28877237a08ac2cd48778292164c1a3914b0292164c43b89f520d2261243bc1490b2613fc51c906918310d1e31e84fd09f628e44f189e7068e263a421ca2d045e2bd22cdc1490b26166c4218d691321210e27f8d691535166e27e84fb1ad2263a2c9c59315fa13fc4d3459389fa13ec4d241e58ca2388a095c1e5025621dc0f2812b0b36164c62c84fb192116662e292c6825711dc095802d108616642d682490fba3dcc31482509087164c0f28843154627da095c12b08ed21de5aa8b58825704ac2c981e5152104ae2cd81e502562d6432c81b70b33164c2cc81e5173d21be32c81b6825707942c9814910de21dc725812b138121de0f28b7890df2c5c27e89ae90cb175c06b46af982e14e21aec6af06b921361248962909749bc739841b1fb1206e70882829033332c2818cb48c8718f432f87b30e5a1bc41c2835d04aa35a48b4822b023609f405d833e83cb190c5a881e50c86166c5be47c79a1a27ea321c64309f62d3a321c1e50b3637f21afc4fd09f627a20f2c1e51eea07948de824903ca46f41af822b0292190a38fcab51ad22c72321ca7908d335a456b435f83ca225c0f284690d1a19640db91bd045605241af8d69221511a632c81e5036e11a41c181490736377c2d685fd0bae49ec6d544698d1e2c640f2435f89fa26aa0f2c1e5188611da0f2c1e5132a07941af84690292196432185d90999190e9c589208bb318cc694837f026e18943e3458582924b12234c35f174e05240f28b2308d2197c3d9872d06be2b7c5a290250b6a26641ae82550b0111a60f2865908d2134a296c52d162911a61af814903ca2c8c4e9838525a211a41c788a888d30524483832d122641ac437812b13110aa670891bb04f9079623b835f0b362e8c0f281e105520c563198241065e4dac1a742a985520c54437887710ca11a40a48307165911a60a4859915f60c1e31e8c1e85530aa4437887711ba05242cc8c0d15f614fc31e8585093e32a2154c16703ca0a74252835f0552176483187b50f661efc39390210e5a1b6c23484770b360c1c5ea446986be07942ec90630f7e1b6c3d9872d20421ed43938167053a12942f3884b060f40c496384691ac248c40e780e905a60c1c38f90df0c86206c40c90868c8741749478642909707941af82a902e705cc5e345d982922c540a4852d89f62c12154c1e1062e4e4c43c84771146166c46241e583ca0d7c5d341e58bb20aa4252835f029225bc0f2887f06460e840648269247907960a48b4515be24845d0852d0a522d0c48b884d10964b1c6b081e50d0525be23b859b1745176623b8599174e052415484770b3616644b785d9191213d425e8cd88bb30e6c1d085d9228125be4b789ad124211dc2cc84bd0a5b2f442968b96935b052423b8599162a13d425e8b2692df11dc2cd859910fe207c4b3cc8909ea3362154c31510de21dc46e81490b320aa218ac31512ce11dc1c290250b6a4504621496782920e6a489c14906464b444838d6920c608ac3d991b304f5241e58a870d89fa26b21afc59908ed0c5623b8c51094a15a40a4859920c60c543d9902106be22a44838aaf14e2206c40c8a8b258e3584818852d03c90d7e0a484a5122618dc196906b20c61ecc39687b50e4e05245a290250d060d7c3869187025235844b34315829216642cd8637062a2b045958c89183e25ba18ac9990292244c19683230c6e00b48358df9062a1802489d0630f6a1c9c4898b1502524372628c477094a16640b385690292418c3da87b30e4e1cb462189d3168a40943418adf13321c366b4835d065a437470b835f0e1a0764823928e9887166c2cc8ba2983f0cb46d44c1383060efa600ca8909ee2a0a5accbab0b262d625fcc38119fd2fd605d81c697e7032c19449b5936a43a25f7d253027d217e3188ded0a921f7a0a4cbef0b1e217c0a48ad9152d280e27e8a0297df2fbc42f8b7c97df217c6fe4be98cf21f925f1c691205d2f4e24d84e4829344740a44b558b1e2d5255ec3170fd929f655e894e94eb29f453a423b849608ec01b4bb98a024b9a5c6c10d25452d4e71d8671278e14e24efce2508de20d429c485f829216b442f89df206a0c94038802d0fca1a348938b530972131c58f82f7170f252c019868d1c4a11bc5c3853924fe07745c5d0cf167d2e1e103853896a70c9487b80d696970edc29c4b3789e613fc61b49df829216b442f868d224e4a2432c81b7223a340c2f2846d13bd210e42b85931085277e23784e513bd2c7e3468b19864610024efc85713be164c638485f8292217c2d6802d0fca00cc4f08a0da4fe2faa47bc29505c241f245ac6691cba100242fc1490cb206dc42f88b5029219640db859311ee283250dca1b192922d632c88b5099905260a48ae796ee23f627d8b6491db44044fa409f91da250404f88fc829305242c58b7915b313ec5b34abd89f6250a556c4fd154713ec4f24a99908627da50dc4fd14352a5664284fb18992a4655184fb155929f627a92048d9f1b3c2ac4a75988613ec63d4a0d941a13f463d48f789f223da523c01d21c1274e19189d294232b9c65e49d5a736438497745ff8d1e4e142ff49d38d1e343c1de43158d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c427e898084532d14455407b84ca01ec1144543848a0c5c141436184020cfc08492ee822f19ac3169253022d01ee03d8580860f09a412dce4d198102ae0a480ab04b613ec56a425b8156052456b41e592da24bc8ef89728157079446b859501562332095c37b03f22b1a08ec4f515760c1c4b240ab8256131c05581e50c7a235c2c785950256197c3d98889113e2aac4a6889b190e0cb46b48e4b0092047412d84b918cd096e396814d0f560d8410982db04b61c242e98543091a1992444c8d70b2a079427d894109f6235c0f28595060e2a82055c0ab03ca235c2ca8c790b2a13ec27a8c408157235c0f28595111202ac64384fb189d02ae2ca8b770b2a00b405588e909f62f0c3e38c54911302ac0f282608f8f16e496341e583ca1ac613e864389ea13ec5b145eba3a231f213ecb7509ee2d72128c4f509f624fa0f2c12b098e04ac0f2827d04a21ac448a87c71eea35a41158e3b0c8617ac46b46439c96046c19f8d330c851ac648a81e504fa235c27d8307128a25242dc92c70d62222459c491583ca29e4406c4fb14ed094609584c704a11dae5578a8d23be2b2a128c1e511ae163c0958a91049a323c25c894f065a223c31e8d691c96197c02487b50f661cb496c8c69023a05343d5836104260b6c12d87090ba6150c24687a8849b13ec183894283cb24540958249005a22d41bf835502660944406876d07ba046c1269077122e09940f2863d11ae197c3da876b131217ae59d88a3071617aa4c4c3dd0c7a235c27d84a3147212245df8c2d18ee30c248bc8d7015604ac25c863d0cbe1ed43b5858f152e13ec251848918552456016812b116a092447888d70b1e0eac3e38e3b0cf20d5409f810d02124b6c1a2424d847a34443b6824c91e3092445a8353069e04c45f448ed8a96491246dc51712dd232646d8b83119123a61bf82010fda0d7418b8321006600842d990e119aa41d40e148e1a0862aba46bc0ab16fa02ac6fe48b58c520cdc19c876d23e90fc60848142856b0ad469842c586ee18cc12083171a4a4dac160427d927609f41f8858f075509f6162812b13c202ac0a48593098e0cb431e8e4b1ad2197c11587b30e5a22d447088e913b613c44f891c9097210944f7814d06c20954711858104fa187417390ad1c9a139245ac63d09fa425c47847c7849647621f8c0ab06bd005e00b86a107e11b5636a914513f11b5627e84ff18390d7e1af87c68c830de418b88788c73321c27e8a14868f16e467742c58156098613088ed0b2a1f1a130c35f0b2a4e2a117cfc71f863c6c7e08ec102423f22055c22f2726098405589150b5e052418d8917065e18041a382850b6a2cc432f87b50f2a19045d3858b0f1233da130c22f04c2175c86d4261845e02ac48a83810b5e04ac016831b04821e9446b8912846f3f1c7e28fc91e8a098476040ab845e24541c085af02920c6c36a8639019202ac16482c5046e0a6a36ac31b0b5e3dd412289848c7308bc48a893106360e042d78149272618042da86d5130a08ac32086391596162c56246d5845e0c6c300802d0f4a219231cc149116a262436a87bf0cbe18f431c8b28931343ec56f498584f6111c1604917870202b48664915845e24c44f046418c824092489ce9904f9226600f823711311f765708bac8e3f30d463743ab955a2a621a3c02d0fb908be1d583470b5a08bc095802d0e3e131c3468071206a389493182f708de12e484c8b870fc91f7612487dc8a0b329c2828cb08e3f0eac1a385ad025600b43f28683806628321d5c22f07562e9c2c58bac87570d1c38f89130d1a08bc3209063204a1a0c3df85b50a021b6c300853905ee07741d58b3b1686162c56c4913a1320c8c28092b50de122d62c58a748e3f08bc53a858b119919060a48b450b162b821a3c12b045e27843468347080216b403884c724c60bdc01687e5064612e45c3434790ee0d1c0a4890521fe164a1a3c34702920c8c43f85ffa51a18021a3c22f0292164c1a38a990b1623b22c2d2632425086e19182830502086c17882ef0bfd1106427814706a108be2c2812b029200b411786310b5a43dc6ef91bd07e608ac22089130d1a01c481a912704ee09c445a8d0706fe1904462871f1ad244da489c22f0256377c1f985850b5a00b45f5927f0fc923762d68631122908be11788a2918b2c3427d8b1c91472e0444bc4fb16dd08be0a48585045e221c421c8c521fe201656a84fb15ad19fe57784fb15d9190634685b50bae1ac428088048aff175c38c422f990608bc0a48585122e04ac32c863717d60e9c83187b320421cb433f86410d0216d42bf93768cff052432888970b6a1ac4260850112dd0e9e9148b0286bb23741238239114508be0a489170736320c31b90630f661efc81086db045e190481285b50b02095430082f704e20e9c7bc8c0106ba210a320cc830c8219f4489922915ba2bca117cc830292161448b812b0982194483187b3204208bc2da90250d6228ac5a285010cfe25be2498197198119fe31b867f16762bc48348ab6845f12941cd85690c02439487a916d0a76109c1ee822f1f8e3de4735803f137d08be83187b50f0628ac5a28559045e24866408a7a922f16140a4837b2585244e81888c48aff0cac2bf825520ae231246ec37f0f4e0d5c09d87d8912f19442a688968c8323144ac864115b9231659d88a989f6) (ReplayFast.packedGroup 6 0x21ac48d487589f613f4473486b89f62462429c4fb1371211e4ba890b065a1e1a30ac5ad0c29210e055814d02c63c9a416cdc71a22093a3b4c5b71bb6112c2f842578a82172412b444785820b2422392d4850b26cc4d48063135d09562a087b70b6e1da4142857705ee0afc12a92d48bb340b42ec482386fe3c02400c0ed19f5145622d8514829719b40a544d981d61362381c0e30e051f06019927e8f370d949b645f58b6e17d2384c29d1da91b060328d468c830cd48aa463988323952306c2f71b7d163e074935e8b0f073c3cd4515839e14520a5c67302950b7616e902289b3073c98540638c8a018a1f5cde1137a2a6a1efc31b0b5e1b042da860080eb14a41158e3b0cf2208c03a90d1050501d60d081dd038e070470892951cee01d47934355958a29c456087c715150cce7ea8fdd08223f9a18acaa7150629bc3e38aa8861f017c3bd4099a5a6058419c8cce80f701ec04c837d0629026603d809926720c3c32089e0861f01ec9c3809926720a42163cffb1d0210547fa42c585920b1c187829a813301ec120837d0c6602641628c4720a60c5c338936b1b8a02c41e2409980f64e1c1208d250c56187c19b833906660d5404c83ad84b64d2204cc09900f50d56134830f04f502669c38d25066e0ccc04c934886670cbc3d2829a819f1cbc302409990a216d4314861f065618ac0558b230cba1ecc3968feb233a09544f9846f09ca1b4c59f8f37204e256482b850b15b501ee06782491c7619e403d884d1baa0d5c8de89e103062d4a03dc0cf049238ec33c866b237a15148fa863300f6342483b8dd524a6017c31583370fb64f1c3bd9099255101ee06782491c7619e48de854523ea37541ab805f00f620b41348f9f10a2022c194828280f7033c12491bd1c7619e489980ab11460a4403d80970132025404d80c5019a211c27483290a02303c5158e6480f715148fa83f3049238ec33c88b506aa01ec06342918b1e0d7a067c0ab019e0a44329833504d60db41b8838506660e5c19190f1268e03d4463878d1c8216d4813889309f622b2199c2910c1a033a198c38b1f950a4606792c505210c7e90084fb160a30a40a689408523033c42188a283bf0f941f18b5c819f033c0ef829110922df427a84fd173623a44e2429181562cd432d87b50f2a23245be8ba315ca02ac5da8baf0cb61efc36d87b318da08a41f583df06620ccc5a488530baa4b1c6b092310b964f0448842298a7e31b424e866483bf02ac1148653066a09ac1b6838503be40b443b90850da9077e11483350ca609ac1b68371070a077c31980ab075a0c7c1bb92af2722268c39b9297204e421473285b5092a161c04d88b909b20a422c3d39104d6194c4018586863f0eb419a865304d60db41b883850c6602ac840831f00324b840af86270a76152c083886b073a334c06a822b232e421473287b50a021e0c2738f070aae0a4426c8cc8863f0cd4329826b06da42048d69271073a0c7c066838c875b0cd4329826b06e218cc05583ad06ee4abc9c889a30e6e1b4c24ac6671b36124c40043ad866a194c135836d06e242041c28633235a49c41ce80cd063e08ac1c68019134614ec1bf8e9512e62f5c9c78a16871b0cd4329826b06e218cc0ad92190f810c7e669917f04f108a60ef8477075a125411483770e120e32114c22901560c7c591889b16f635bc27e822b12c6270a114cb23015608a41bb865b0f6a1e0c31c870990f242f440f4639815645844f085a70b2316444b1422996462e9c1148b1d137a2cca24ac3ad0929169e9048ce6875b0eb425e85a6863f465c3da87950c6e42142dc91f1168a28ac3c483011ae20bfc18f45a7875a19440ef847701561c241bb8875232e22543da87830f2a169c4d88265120e21ec6d045a78156225434883a30c72169c36a4639815649642dc863890eb2ba4055863d0cb61ed43c18ba710ea2874441c7ed217a333243ad10717011c26055888910ea465c3da87830e122b7c5719107110628c2384c0ab10ea465c3da889b0e122dec27788db171d226e0558b45210a2e8243ac0ab174e08a458e8b3307ca21d2114c0ab0c7a196c3da87bf0e121b6c533822917b5222605586610f6a1e0c44489b104ca241c88388829113143436a87098f06441c44443ad83be11dc31980ab0e1227841bf8d29026e18941d681f9038e0fdc05d8e88875b19641d647aba05a2782384c1df262112ae123805f06ad12564ca81df83be033e19a865304d60db49108e4125e60bcc067889d0739077e38481df109223a41ae84952566022409b812a892b152c01986510982439424a919d08de33020efc70906fe18cc055865903be022421684c7075b1a4c8fe41df881e15a405587ab03be0eb45158a33210a28d21d6c0ab15c62b44193c2ff23e22ba20efc0ab03be28ac52190851481077e59180ab03be196c3df86db168e08a617f92311765077e59180ab0cb61ecc810888903be08a42d38b4c83bf02ac32d87bf0db61ecc19387bb0d561ed437282ff0f8e0eb4153901b23b62e244938ba703be03ac2de814d18da36b4255488997021f1c59d488395de473c58e47ab8e1212e432c869317d60dfc319866723f9169e31e865b0f761aac3da87951ae214fc2dc91f11106169a384c0ab0b1e278470d92368cbf14ec314921d0aad163e05585930daa2414921887684cb)) (q (ReplayFast.packedGroup 6 0x1aac14e8f7507be1f1c126849f09f61e1c5b3411f823e01b43de87c7190506ae27d8a4c8337039c03b411f924201240559149045646f431e865d0f6a1c9c82e87b314ea1504323849f04f90126036807507d624ec05581670a1a18f432e87b50e4e41748a480490f661cb419692d90f2a14fc6368b830336344c1168229195213fc08f84f3035612442468e010baa0e1c389875723561e2423185aa87d713741f5848fa2722aaa1f5c4dd091e01d4263863d015619743da878318da0fac54744dd80ea02ac0b381a103362b9a247c48f1326123c055807502ce282c74d819a891f23340d080ab00ea059c490819b8c7a35c4636804d0cba1ed43ca8b830a7e1ecc3968727065a41741168ca904524b6426e848d091e066a2bbc5b91b790d56195920680db01b4482417389c64412036c35500ea05cc454863d098e21bc5de8bbb17962f3c2dc806c82e715dc055807506aa131c31e865b0f6a1e0c0b98de90bed15de055807506aa18f42638d6b0e2a2f1a2bac84d00e9111e31e865b0f6a1e0c2c8438f9b92009a1c4c3890eb10cc65ae847916e901d603a8804863716e48f8908510b248942f842558bd613ec27a8c4483c30f2431c407580ea205a08ec47b149901d608e807b00ea07840f2c3ab0b3221da0f0c0751209047603a811d0c7a1a74055865b0f761aac0f281e1063609540a08ef904ae237c8ed85b523990956055863d0cb61ecc81087bb0d561ed439382550f8e0cc450d84fd071e1f8c4bf431b80ea02ac08e831b237a08ac8a4893a863701d40f280ab02823be4477859911e9078603a811d0d3a09147ba81e106360a4212bcad314ba25420f2c0ab0c7a196c3da872700ea07944948a851b4e27220f2c4fd1316238c82e4075823a18f434e80ab03ca196c3da87bb0f2a1aac12b807500f6111c2ba87c7066213d42778b9d0aee1f242148ddb175915de52c87e319a115d60f2825700ea01ec5da85991755111e31e865b0f7e1b6c3d990210f761aac41684470f8e225c1264447853a0f7e5da9031258e16646b092310b9617340e7888f11a24e02126cc9517e216dc6de8c2280eb095c055863d03ca196c3df86db0f6a1c9c08e869d049a0f7c22387c7190612e403a8a80888f02ac31e865b0f7e1b6c3da87270d3a1ef425c8a7f00eb43ec82e822b023601d48e443df815618f432d87b320421eec35587b50e4e09543e38331071e1dac3f18a28871f0cb482e920b093e1e1c4bc433194ae1f8c64a425581560e3c82e82552416127c4234255993e1664648424d84ae02ac31e81e50cb61efc36d87b320421eec36587b50e4e047434e82450b623dd40f08889088e0bdc12a824d0c7a02ac198838f91c2432c56742558c7a48c464a8255193d0cc612a876a84af02ac31e81e50cb61a74252833100f60d542948b3b1692180c27787bb0d561b2c3da87950c7a02ac2a085b72016095c43185750aee17cc5c88b4d01da115c035907f1e0a42121aacb3b09ea2d021a1c47b10c50cc60f2869d01560cc41aa863d0cb61ed439381a107be194425c834311b60e3a1a1c63d0cb61ed43938bcf17962a148f89085065a0d0c17b82d104561c3c40d8eca87bf18f432d87b320421eec35587b50f2a1c9c1ef838f0f9210a45a48ddb0c072f643ee908487bf2f3c5228bcb10c22a145e491f1210a21641c98301065a0d0c3db886308b642221aac0ab0c7a196c3da872706aa2cea1c7c4ef150e482c495435589ea0e3c5444331815618f40f2865b0f761b2c08e869d048a16c47ba81e11112111c17b8b4904aa47c45ec41e5823a196434e835503ca02ac27a81b7073612e41988b9c86ab196434e811d03ca13d41aa438fa41624b21aac1b709722d020f2cb3b01560e6c1988b80823b180c08e807b06aa07945a143558d3a180c08e807b0c7a02ac32d87b50f06441c23b84b909f62ce45b3859909ea312a119c4f51781047608e86030c7a1a7425280ab0cb61ed43d987bf0e4e408436d8233112a13d427784fb06aa40c496385cb0b9a358491893c101d2144434d888b111a079a1aacac5241625ca119c0ab0c7a196c3da87270f06441c27a847707363f2c51584b921fa29ea08ec11d00f608cc449860303cb13ec62a859918990476119901d0f6a1c9c301811d1bf241741c7411d846640743d990210f6a1c9c30180ab023a0d540f2922a86ab196470c8e1b0bba135208ec2330c06047434e41e586aa482c0f2411d89720472119c8930d3a180c05583df00f60f7c114863d18da35c427d853f053a1294311823318ba1f1c62c4233a03a1eec35586cb0c7a1664631804d0b6e1edc4318575042a08cc99143df845213ec80e87bb03c20f7c18a4229a03a1ecc31e8228912b24bc9058a8a8c47188c32d48939152180a18dc31b0b5e2612114c32d0451180e301807b16762de42cc8b808e2b2eec6f08bbc8c471eec1be83de8c071a745bb80ab0c7a196c3d9872d0f6a1e543938783094a379c6d08a7909bb43f4248c04d170614fc31e832d20ba08b465492d9079a040c31186030e2a124426e923f0b560b648d5481796f613ec5b4424d865a4174126849f0f0d048e0918817131922267ba82450702275c2d8823d23da2614435c2e304dd210e2dc8b1c8d3b210c402423384661a743a74843908621ac5b8487b89fa13ec4ee486b908613ec5af48439086) (q (ReplayFast.packedGroup 6 0x13543268db080bb02bc02e43a998ea3c6a057c34b0c3e00341bb82471b6213540fc82b5038d017600687a70c3e258c6d884d4801b0ddc02e8625069e09041bb805d0c4a0d3c124837713c21a4402e8625069e0d442fb852d001a017404c89e1097602bc3108619062242b4216857d17f5017602e925f00ba026432a833513c20ddc5fe8441116218cc3b884dd075101764f0869101320ddc3458879078a111402e83510c56187c967405d93c21a2c424843300ba0ddc43c8691078a111404c8239101215cc32892ce8d171a2c04c89e106ee0d4485e861f0c561a441bb881f077e1114967468b886642f44f0824900ba207c09f803307fa060a219c9e1013210cc829861f0c560ddc1ab869101660f12219c43306220e82219c37706ae414c4f0861f0c561a4404c83bf0167101496740af86ee18941a8834f00ba19a412080af064610cc43f400d804e00342198271016516ae2d581808cff27fc7f7464785de0e8231dc36d04e2030a2d5d0bd274d1646829827f066e09ba285c3f703051116202912502b9107e916803308891056285863b082a107c7fc450b9fe639ec20c8ff081330ddc2c880990a1616aa10dd337043502662c88099099a1fb413b896309a516463238e510132220c04c86470d16164426746478132133434884d30b2307e409b85908c7739f42088e7e8c4710f406b41e583ca196a2dec5bd1cd1180e96193b68b2f09ac2cb45f7a262460a2f9d385078a02c417582be8923166c061432789220c9a2f5c61d07b517369b4920f01b63b222b6c5cd0ada15bc7ef45cd9f1e15ac7cc45cb9ca2134a2a0c68b1b9615022decf8f0b7710647c9418389ba11da0c0c3770d160f1204cc377013206040c190f10437412c1ab4181830202641bb8183266e32b20c1c1810132134c6e58e510435060604c8377030606041c4c68f06ee09dc1c483bd20ce17fa0c1c0990b76060c87845bb8d1e0ddc1a8861f20ca4cd42c8c3770b220efa0c0c357030232b22d5c68b1b6247bc30f84ed1aea0d3a285c3771b62061430f835081331b5404c86590a16134a2d1c033004204fa2ccc77b06ad07963dd86cb03c9142e04c859906ee142c32c837704ee168a2ccc09906ee1664829879d066e01ec141827f062209ba2d1c8790999166612482410132196426680ab085a48da04cc3a30131165e1bb83350ca627422c8c3510f3606222bac03d00763a32248cc09092115ce14093b7077915069dc83bc8a5b10cc1de450b830a0d5a283d0112012168c7d944ed8d22221224fc84b093d02be6938d05015d137638d8c1b117a39ca24fce771fce10647ee447b89ba142a142c62907b5026623d84d31b960a142838e510132176c6048f29093e13b4439814d0ae5127e4998af9029a2f9a142c5071ca202641bb8dcb259236c430f834f06a2091c09f803322ce127c43a852d10f60534142452d9e4e3c742098f1e893f176c24f92010b2e47ac7f74285850a1c3224fc5db093e42347944285a09e1e0427e86bb0509141e728850714063944283809911a614b44d9814d1b9628842ed8dc1143114b672884fd0a0f31ac64f895101322c6c0a68dcb093f176c8508f2889234294608447b88f613242ae448d891a13f44cd448d921a27f2146c28d143d11ee509868b2206372c2ed84910bb6127c24689c50a5a3fb47f4847b139e141c4ec452d8b6e446224fcdcb093d142e6598ce90a16330a26eccab1976330a24fc5db09f21246670868b02ce0ddc6d8861f20a60d440c1818502f20f147af8e791e5244c407181cb1d9a1cc40f9448d8d160ddc2318c1300de0d42231c525088f03541d043eb869e0d4402e903a87bf323c8198c9a871306046ce438780be459c1a1c033027d0c3e1878356864f300c606427d8cce33fa0f2c3a903ca0d0c193838704fa44bc27989ec870f309427989dc868713c427f8a09140244bc5024327966e2792031c34300c6309a13ecc3f17c244bc61b424d849a13fc4c3424d930613cc52541e58c762e542799304823f34fc40187f280eb43cc5dc915c809301d40248b0880eb047c03a84bd0092164c126811f009201d405586590cfe0c543e081e504fa0e1c27d8b0b064e28ba1c3c0ab00ea012408f824d0cfe0c543e081e5161e2c6c518863b05fe210c6b241e5862a199c31885b1070217746c98b23118a19743dd86cb0d56079427d8aff16161f947ba8af700c62c1a0f2cafd163615dc0f2424d849a0124296424d80ea047c25e824c862b2c04588424d823e012403a80ab049a13ec57f863b137a131c57b424d95fa2c3c31d8c6d07c607962638af8823f01241d3406d94b613d452a404980922da402484fb16f501261268049097a01d2024c11f009201b403d81e4823f01241bf824d00ea07ec09b81c11a76071c08f93b485230dfc4f0424d93c209342ba8048849b012403a89e10156111c466411f80ea4ce4024c11f1276047c148806d01564524115811f009246f40f2411f80ea01b4024811f049a0e1c18a83890f8e389a1c4c4fb15610e1e32c827d898e06da126c11f00ea0684294804900da02ac0b384c710de09346ff87c704fa0a9e51d84fb14a109f631e865d0f661cb419692d90f7e1b6c3dd86ab0f6a1b941538ea323b60bfc80d80eb0b7a16ec1c486a8849b18f432e87b50e4e4174263832d0f7e1b6c3d990210f76) (ReplayFast.packedGroup 6 0xbbe024912305dd0dde29c8dc907b50d1e6c58095012e10ec37a8d8d0fad0d0e1cd820b0dea363447543338dea01741a140999f9602647e44269819209ba0f7c633064e384407b80c903dd060626784d50c9a419202ec7dd0b1a2d12012c0251f963f0c20b8fc6804b1f745a2858d06650036012805d098e0032063c5bf19bd0266134847a80bb01743d5802480bb0094006808913c204dc260812a804b0ddc006802509da01744438323225213141c286010b6a0264220864100561a8c833810d09ce12340a4902710ed02661bb805d22520c8c2ff405d86ee0094319805d1a12311c1a886250d2247f202ec377004a13b4348800d0c660174120834b0132031c0998ccd0fda08046cf84b9072e09c413b815f01ae0dc429c8619084e14645f187b120e64c22063c05d049200940068099069608ac1bb869109720fac2cb80c703010bbe22789eb09e630f20c0c3bd04e20daa04cc02511060bbc1bb80250d22017404c8277077a09240c04307845602c2177c377004a1a4402e809904ee0ef42768849088e1b441398580830308ac063c3850161026601283770d2202641de83a105de0a02058c50d06be0eac8198876813301741238025027e0434084837700b21a4429a80b080bb00941bb800d0c66414c3ce86250c3e18a44418bef01020a0c1bb879d217a0ddc3ce802520a618ac4418691077e1f1429a805989ce0d12012c377004a2ff44248059064644a404c888080b3009402c837706a2187c6d884d080b30ddc02c82410492091c0128bfd06a221243ec833900ba187c6d886290c5608ac063815d088a0f741d685db0cfe48e43da87830ab62332063c583060e439202ec61f00ba36c4282405d8c3e36c4314862b045601743238feb018d01766d8822b00ba096c87280c794262cc4281405d86221242012c05d1ca213440128d9b17d5009602c805d001a00941bb9129195a0c8c0c08209072e08e421980c68303021c9a38584804b017472884d100ba394401281491891009600680590472091c02e89e1026606041cb83470caa39441a58249045618cc1ef842d06e209cc012854f0e5e109a012c38506ee18cc6f6849720e602540e183b5004a33148b58c73210a30e2216c6330966499487388b717d50f7e2ed8a6b04ee10b21a3d11704d616042a590450bc1060602c805d0caa0d2c31d87c506de12cc8a84025917e230c45d8025118101761bb884900ba0c8c89480991102017204cc7ff088e1b44300405d80ba0164424823913c2031c2b980990696091c3198beb0cce126c29687c50186060423186571c06139202ec05d001a12fc624405d93c22fac02c857301321964123884904722024063834b049208ac31980ab068e366427287c50a0212c4061805d10210d1e05592390f761aac3da8b310cce381c2588d210f8a030c1c2859107be16ac12a85b7068d16ae2f8902718aa11e466e43df8f0602ac6b88c5709f60f7a2c8c0ab1736259c27b8d7118bd15ce424805913c21ab40998239048e372c28e84d08a83021c140452da362139a28ec8090fde194418392e880bb0e1402e450798ca328202ec249247239943da87830cbe2a7c02e45058156284a281ca0b1ae2283a04cc5031092016404c86ad06420c442688db10c3a2fac2d580d70f8a10f427545039092016404c86ad06420c44219cbeb0c4614721c4c3b925dd0d0e73b8f5d02da3c9a134c269068616246528818868714146688503197109a61348589142109a62828ce28133016404c800d049209dc4db40b1a17a0efa04cc059048e0d0a02cc377255e414c19b8059064621fc301827a80b302641bb835720a6016413d8e990ce217ca02cd0530c3e36c4268800d20a6187c6d892af10920264319837706ae1894314833700b2298c19c862b084a0f6c13d822304d209bc9db80d505e2030c058912307120eb60558c488713303c1c489ff149e405a134c61f0c5609a41d64099a0a6187c6d884d1001a414c02c863306ee0d5c312861f0c520cdc957884914c60c4413a862b084a0f6c04c882480b30164191828280b301641414389a4721ed43d987952042320c12a807514e908664a384fb12a50166957831120a60ce402c8590813310f420f40598622187c6d8862b2692096c268400d84320164006809906ee13b425e83279aea022c028835684331894334800d06ee414c1a8827720964bd20f7d227057d01660068099094a0ddc319805907120d649578bfd27220cd432a827704e6412c061818127120dc41c28e110116056c89993870472031406581ef0ff60a4c1c687551c0e2fec21983270a0e3ecc7ce90111f7a1c2410c43278a5a4c8c2088749064e44b47da8fa31f7e351476b452d9f36400c6c090068867405c7d090131b0240321c4c9e1001a0ddc1c481f9026e4ce45fa438990920d74010800d06ee086c04580c906420e840614059a1e200341bb904b04360e241ab400d8132003402c852d199a0e5c219452d80b200348168e5109a9016600680590fda333417280990867367c1bb84ed01ae146c84c40af81360254227886c80b3212402c800d26720164006837706ba090418b80350865017666d8e6519b9016602e800d06ee02bc0fc813712c6030c1e28fa500b2457c1d04445804218a430f862b248a12dc731873a8867150426a405d80ba003469480af8132)))) (q (q (ReplayFast.packedGroup 6 0x139404c93a3001a0a8e0248b1284b7026401284bb001a096c3d38d2906a208e4123813305ea0a8c1ae42f5805e1472151c04910a9096e04c84bd004a096c14cc02d06b9096e328862b06724ba490f82f104b5060628b84bd12dd035606a839e81330094006832f01320604006839b05320e1c832864b1f9a320c53a85c504a90a660068432818f048427a8b5b19c2031c2d3412187c6428485340b1992e32446bc8c9e813300d40588121053202641208425074102660198035016200bc090876d0b66009414c8387097e0f4c006839b0132009c31984cb27520e84151872f0cc619ea151c00d0c3e0d2c26f91e9083e41cc7d284e523ee1ec214cc12107aa0034024818121523122090c025013207bc3d3800d1a4a06040908249045600d414c82a3119a320c3de903314e90a8e5a287dd0f7a3ee412a41218a9617ac2be40b1804a02c4964812081630fdc058428581923a0a058c099006a0604012800d03de34943d3829904920a141cd82a301622f72151cb4507be1c0402e83e514da0952142c54b215211020f7c62b0509048642684d481330094006803503020e6c1ec83d7070e4b2485481ef097e04846928241188e0cac30f84df0ce20a8c04c82c5036a14b204ccdc901310a8e5a283df0fba10b429e84890c8a320c3de82550d2a16fc2c4848a82430f440c081ef084e00d414c8087005e00341cd8beb087a0484139827705ea035a090c00d07360e1c964803505320f44214818107b242a40f784bf0c66109c0448beb0cce16cc98386631c060cac231843d0176103c46681211fee3fc47678ff31fea3ebc7c085e90ad60a8c5304121817600d414c803302c20e6c23d85250242154c7bc447b878e09d47e585531f0a3dc47c18f150e2d118e5a283df0fba10b429e84890c8a1bac3cb8c8321e609520f7c18107b20e1c85492c9004a0f441eb8021006a003431984631a4a090499c86250c3e07bc1d04463873616cc5ee80b109ba2d141ef87dd00ba0f948008403085a02ec5f58d41260e3e940e186631cc6475c6f242c7894a18e2058c2c701623fc420e8ff8858f3fec1638ffc888b0f7c27d84ef16c111062be865109990cbe1ae883d231906060c08387065e419430e864d17d613942378524877b2d141ef87dd085a122429e86cf094503361ae9045019a1792197c38725920604012832f077a34a409b862b0c52132c1fb83db1b4a1faa197c387259200341cd8181004e0094220844509560ffc174802f07a60f542318241065e090400686330c96160c3d082f1069617844288e4d24a21ec4272924a88c70e1c22092c9004a0604006839b004e111425583ff07a6109413f82f11c9a4aa2223c03f1089111600684450f4e0d44123813308c6111c30e928104e6109a231c61b0bb6137c9a68802888f1e9c12382390c660f6c316835d208a192c06685de888b0034315861f0c52137c1ed934d06b911061c392c9030200941fb800d23de4d341ae85db11da133a20fd25120e6360c27243eb8176061c0e3432985ce0ca21c3c00d083d0cbe21288270bc62fcc7414181804a0604694861f065e41941c3432f804a060404d835d07a20cbc2668089084d0cbe01281811a5204dc99c884d01360d741e884c10a1605fc22241818302009404d835d006a4be41978d25070f187c6fd846d233a176a0c0c02501360d742368dfb001a18cc0c083eb070e10a4268864b0866320c53a8d7904a910ce1ef8c83074e13d41c58b40885b10b45c443878c6637ec012809b06ba06040068387083f012462443eb804200d404d881122450e1e1eb83d1070e1934333841e83030fac731802501360d741e88dfb001a06042138087017646220c0c1810bb6187c236919c87d7187c2368dfb07d6134483285db0c3e4672216c959167904861cd8c0f14563cc47fe8ffb1fea3ffc0908ed287d7187c012809b06ba0f5c0198cc087c7327c8468c9a870f193491743479d023ff420c8ffa81670d1c1c38c8a804b00944f084c901650f864ae8c9c87bf2e0459d838b15ad0ef61238d7a87430a0c435827e870f0f841f28c52868f0f8c1f28c20804b00944f084c501650cce0068048861f25ec4bb897d12e10bbe7db8fcb1f163f1c3b78fc2847f1cdc0b0407d8bb60ef202cc58912f5009602c8327001a01f42cc82490456490407b89e1047e1a246da84df0c3e0d442d1916724360092163c4111fe902c620b84131fe500960128701016108fe269844111620d1202cc00d0736016400d802b018a081c09f834680b30164120830f09ba215a059c00d0759027e48288a30716164a02cc9e1013e14d405983510c560ce40cc80588167027c05992c9070e00344f085371b6a20d469387c50a6a137411f90650c3a139c5a79123089d08fe0068a9320723a0a059c09f13c2134c1638249047e0d3c30f80b2858f278404f87c509a622c400688351a4e0fdc177409f801a278404f835706a2092430f8339058e12ec344906502c236d421d86f5060d0b1e04f835106722784269815d06a2187c315843b127a145c25b409f87424b241c383a113c21a246da84bb25a64b2400683df20ca187c1a780b710ae0e6c19982c7268a0fac4b5809f12b6100c76843eb8b1a29f21efc3a113c21a2496486330b664c1c1a243dd92aa0ef64ff8fcc875b01242ae43a189a627841a281471161) (ReplayFast.packedGroup 6 0x1c603d807083cb49c41b64075a102009a038c633004a0cd4038822b0472091c03a81490caa079411981e99bda439c3e441e597d623346418637043501d60388247047208ac01281491296090438f894b0cb61ed43d987952042090454a893716ca13ec4508075190d01c601283350c66334c3d3825b004a1e743398679066a1e9c0a481e9001a09a44f081e500e2131c4ef4269804a0cd43d3879d0ce619e40f489e100e2389428c846d0985096e32a823f04c60d146f690e7247507964a581e50da908fe19a87a7066a0db40068cd3235a0dc47ad827883d301ec012833503d21e9c115814904660034012814903d234e419a87a7047204ec11f825b232e37bc677425b8f6a1eec3d987950d5640845d38b43173e096c4658cf100eb126c03a425b8b7e476c51f423f8456052411f82418cb635c43da87831a562ea211fc6091d2908ce11790290e3d08be63884ef1d7d086e32d87b50f0635c42ab8d2b119e21a2105c5bf23b507a603d800d004a05240f441ef8242476c51d41e98cc21eec3558877120a0d7c1d585bf23b6077e0598a3a82c308cc5de40cd937613fc5ae40b389fa214a057cc9309f6316a04fd02701330eac2df835e80df17bc146405da6060d1201acbcd09f62f12012c025006a1324059402580de077c01282491ee618a41a94025813200941be837f00ba375c0ef800d05d2027c26284bf04160584212843b03320d0a04fc05d0132077c066800d004a0e6c1bf8633013e0e1c21280af0972091c1a4865703d102be1a983370741026602e80cd00de00943398679015e0fdc60a824907410176012837f019a077c037805d0cf219cc4f08071084e47fc0408353005a1f640f7846d1c490176037861503be00941bf86730cf2003402e90650c9a187c1a9809f04360e6c04c421b84ee181a04ccfcb04363f0404c81630751086e10d825b1cf5086e21084131cf902664998687126901760068025019a0dfc23b805d07363f0404c847680bb01741ef8b4507ca1f744aa8b450fce2cc46b541df804a00341bf803503be13141d641df804a0dfc9d2834d019a01bc3398679226a45fc1d0418180aa022a057c055226a022a037c02500de02cc1bf84c513c101be006802500de03341bf809f04920c1a037c0b3004a19cc057806f06a502be01a80b3097600941bf867303be412c057818083bf0094066803501660dfc26493a50741060682580510a72132409f808b021a4c4c60b40b3801a02ca066c00d006a4e8c059c02506fe0eb2057c539030a168c8ea409983be143203ecad507162ce201ac291004b01f412482410132009401a85d9016608fc0068049030213140578219073625541d484251f822e945bf83e716d902be01a818100fa091c12080af050a02cc04c84c50cae0924012800d0c6601244aa85d9047e08e4115839b02660d2c0f4827304ee40d4300866b0b6a0334017872f0a0e2c845898e0309322044272853b0a021a143e5878316da35f418f85570ab24bfc5ff41e98862207421340af801a009404c803500920604262895500fa092412085d9016608fc1cd80af06a23fac13983a9124902be01a80990302009403e824704720d2c05781e9035e14d46dc849b09cd07a63d2824704724d3c849849b0a32065406b84b50a8102be0128633013200d4006839b00fa09040598181026602bc3d28049098a25540f48277086217e487a41e98c0200b42bf40af815e424c1c78d0683030264012803500fa092412085d90166091c0c084d320ca0a1430e861f0c360fdc1a881e922ae0d741ed822f0386138c84941e98132009401a807d04921764059868d043607a212dc4231fe507a61fb84dd05862d3a0c0c099004a00d42ec80b3026f4e8c26940b3813212e40068099097601f41248477009225541cd83f701663f0203ec00d004a026431980350bb20d5c1a7862b0c4a187c19b85dd1a0e419403e84d3026e16141d08181054607a4117c1af1a5d07a6849879925ca138c0f741818532009209bc6330c4a177431581330f4a04dc84980af0a32355c06b8195010e0a0a09bc7a503fe0a640178865269102be8498c1720e61e6203ec025013200d41a7861f20ca00340248181162500d612d8099001a0e6c02485db006a13141ee4035804a026401a835d1b4a046c00d8d93018a0034024839b04b60c9c03e92c909760ff40f48415015d01f64aa839b00f900d60068049013200d426289550736096c03e4035813218cc17792c90d1208bc9838035188e16ca01ac02504b60264177822f0c661a2498392c9004200d409b8269048216ca0f4cb450fba1c042c682b506aa07a2117c2ef0132132404c82ef259208bc62383510c4a32da117c09905de1a2425d92c9001a0e6c12d80250236086c1178d250f4e08ac15a8431196d07a61ef8b450fba10b40f48700845f02641778689004a189486a86290c5612ec0198161259200341fb8377088a16cc0dc8535053a0fdc006839b045d08de5328f1b1e8a041411b42ef84b6176c006804907360f7210dc32704361aba15ac3df168a1c041f283bc850b0ad487080bb050909a61d0882f04d20c9a12dc00d05e2349401287a705ea096c04c93a31a524b0411f804912aa0e6c2948633065609cc177432b886224949a2853723f90bd6138858110a20ca2178d3491fd60bc4856862b1c9a)) (q (ReplayFast.packedGroup 6 0x26603f80350cb216b40db8f732372017434683f307ea152417b85fd1c4a11bc8229093032e12e40ee894b171501fe05980cc806b0714006803500fe0dec04c85452392476471d8653261e033c84881e9022e025c04a8d972115045e1f986310faa045c3b6414586f607e41e240cf8ce219ac1f986530a8a0dec3188d9521161fcc3ea8b8d022e47a4839876d092a006413683748133071404c815919f1026603f837b038a02ac04c83972106033c17b83b3064236440a2812f81ae056c84c851900c5033e04c9083070a01fc3f687bd190642cc53a409980fe0714666800d006a026406782f706f644a40558144819f0dec14193850102158484587e50c7e1f04083908f0e75026601a80ab098e02649cb82f702890266968807f93c2033c03f8098819f0c8c04cc035038a18c426380990b620de416080cf252204bc1bc86910782009c1028dea813300d402e800d098e05040558147212202648e48dd7181e237c77c4099801a050405585db0506446c60788df01323bf20a3c03505064e149a04063a0e6291c11f40358cb200d40db806305ee02ac1908311028a367c06b8ccd070a22440a3415b84020dec4ea414791aa1b4a0a2c7bd04aa47c4641407f85ee02ac36a835f23e221da01ac063062e27840e28063006a4a6428480ab0cb2134c0ad8144806b278403180350d22080c03f834503de09d42b18227028e1f320f7c035038a09fc0bf926d0ac501fe1df86790ac900d64f08035040641540cc806307664a6428481c5015601fc0a2c43f049901fe0ad92db02be4c0201ac1c50cb207bc03f867920aa00d41a2407f801a051434883bf044e01fc11c8344844f09fc6aa818880c7071497b806283d30cec8714159a3764c3c11e928b1eed04e631885610c4219ea031c1c504820dec03185b105820b2409786cd055104be1cb822680c709040f480ab0cb206dc09786610f6a1eec3ca86cb0d561ef412a8bdd14ea1da4031412f8cb207a40e28241036e135432a837b0c621b340fc81590bb629ac1e286710492062413c8135025e0d8c09c879f20e614ac97780950fe109260c283ea848f49348d4424193c207a63f681e8847f08041b0883083d3071432c81e90cf221e40f7c34509a6056e32a93d102b61f420f4c5650fda0d140f4800d028a071432c823900aa07bc2694099813221da0f7c20303dd08e682a8c1507f21f6c1e9930283df09e48d18188806b00d42b041e9a0aa4f441a241c5838a07a41d341c583de02ac00681e9038a012433387c1109208e43f2867111ba0dec31e865d0f761ef4490825519061aac73085b9201e17c40fc8251066108e605581e9038a012433388dd0c7a19743dd86ab0f7a09546418bdd0b7215dc6b18b6283df2fac0f4c1c5110601220e2c9e1038a01242d8863106f2033c1a241c58092420c4f0835f03ca14a40e2840f0092003405588770b261b5431b919723e2464c84285b9065a35a472587b50f761ecc17b838507220e4c3ca86ab0e5a21f45c885f125b2237c076845b242e0a7c35285a9089612020f2c00d127507164f0835f009214a400680ab0cb20d1426b893b10ee164c36a88570c6e465c8f89193210a16e419687b50f761ecc17b838507220e4c3ca86ab0e5a21f45c884730be24b6423f8e5b2419055e16883a50e4104ee216870108061f7208ec5f123b6047209cc6311bda151c42f4133967228e492b91da826319843dd86ab167607bc5be411f8d1a4c1a067c691260d02c63f8881080e32db42178b9280bb16b481a403583321f32017c1c50e75009627b92ca801b00bc01a8651001a009419a826b06da4cfc0178335001a1944135836d21020e3411f4035805e00d46da864b0ce6009419a826b2242419c0838179250900d6017800d0c66009419a865304d60db4840803500ba04e40ab823f267e08e424d811e80bb00d4006802f004a194c19a826b06da44848408633114a4b843e64035804a0174816803480bb00bc0128653066a09ac02e92850056208c246403580ba1232017c633001a01c41bf8025066a44cc8168d390f3a04ec0998239005e00d432784bf0162033c33387df0926381c27284b3026229cc68540cf804a0cd4038902d06fe1e7469c802f0c6644cc099803509762faa058c27303ca022a01ac64f04364a1413991030cd2133c0678426805f0094038837f0f3a08e4899902d066a017431981e9005e12e4624402f80ba31240388633001a0174012833506fe44cc8168d390f3a08e40f48133006a00bc213827304ee0dcc8388600805f161430283d30ff21094589802f09ca0c4c254403580e2009469c805d06fe1e7411591330a0e15ec319800d270e0cd4816823903d204cc09d85db13fe2c4c2d98035260e14dc299934f0936139421487f9084e09cc7f7928318c20e1427d868114be02c46498c9905fe17d20f4c4d3162607a46244233818a022a10dc64f121101c61198071004a278426484c5043508ce03884bb13c1086e32784df0d12133a098c281235a0dca038c55d00bb01749c3802480bb01c41248333226619e402e852b0c360cd43d3800d047e099c1a287cd073a22cc1b7405d80e209241998cd3226619b419a87a70c6608cc098821b00be1e7c60a861d0fb60172119c07104920ccc669805f066a1e9c006813f020e375454e421b8fee23c203dc03f26f1) (q (ReplayFast.packedGroup 6 0xe5c04380d700de09dc18b8e510f22027c17b808701ae1154039840f06b223cc6a88ee71e5e3bd477c8e8d019a084c07080c70ad2194c976916d1de23ba4351825d1cce2edc2878ef6818f3b9c2128eef1de2154c2b78cec80df11541c285291ca2103c3f680c702923be447a90270b6a1804720806e818f0e8c4798ee71dd63bd416780ed018e0a7418287250d4a4d4477c40c79dd63b9c1cb835922363a3413d8b85024a3ba2040c0b500c232fc34885cb1ca20e8c6668b5701020c8c0c6836b25c2053c8c0803102bd0206040869116ae0dac0af803104a609ea05ac061197e394405a8385025e0c5c19183b3075e055411181592132078c280846f08763904118894b0292399432d80c71201088e2e58cbf00c202d40978155075e0ecc191831705ee0e5c728822302923be46fc88f504ae237c8f89171155d088e22a840f11e635447738e571dea3b7c066822317ee2492111cd5125c20da40af87371db64bb4772808f03923ba401f82d526d104be0308280816b1a4472883a3199a0dac5ab92e1016a0c8c097814f031b23cc6fc88f504ae237c8b8893a829f0d647738eed1db60634774412fa36e09fa05ac69116ae08a41b54061997e1a442e5826700c2050455e8099a79204ba030c26704c614a4728840f07460184043827504e61fb406b8455013202d404f88f2816b3bac77a8ef901da17bc9a887630e460c34185829d05263ba204cc06104ea1fb413986911ca22d5c9c280b5223640d44798e8d04463bac77a8ef90c1a17bc53440618472355413582630a5239441d1835900c2052404c83b31df239dc7938fe708763d7407e80e7029d02663f68241126223dc77c8099047d09061c28ef900df37e447a8257040a4e52030cd55070a018418b8323076610ec11840618fda23cc77a806f12620a0c030842680df23cc775806f1df108e6666826b047205244a5865b0f761aac05a82f706463be46fc8257040a42ba05ac1490d222d5c66686e9044602d477c823f9b86237a11cc69116ae33343748e5111e6395c11c82711df23b9401f8529081e055477a845501ce09643a586bd0d4a02d42428e8d0bd2113477d846d1de508e60328eed0d222d5c37482670a52103c0618eeb01ae14d477a845504463bdc77481db01223c4c77c4231861e4c7c47f40cd8c3a0332117c3591f963eb477c91c11e91031e4b980c7121d08a613c815f0062007412942279f1e11947ca420584ae23d42df88ee8407090c15f41df8caa077a0f7c15900c507a631886531bba09ac2a28d8f267a22920f1d08f005207020efc33d198d071692a91a883574b8429641618aba2c4c0acc7ed11aa0552066c6270c562292059cacd0b122b22056c3350f5a334a036d1f923c1009600680ab015a320c0598025062e02b403f837b019a07e41e2867100fe01b41bd91970f761ef44388254819b0334067c4f709ea2d72066d1970f6a1c9c581905d04a22dd2059c0ad124100960568921246a00940d58a52815b02b455e807e815b01fc84c8501016601fc378909d015902ce19083110166018a036d39300da24e415380cf1a260332036c15900da0e9c4908229246a0094529406d955e2084036415ba46a28ea0acc07f0646180494686f0815b02b449c40cfa46a299a066d2351469027e4f0809f006a143204fc0cf019a0524957869102b20c5c5ab838525ee027c43b415982b224ea067c0350a1a03340ad814902b2033a0adc3230d2216bc18e837916ae13b444c928a819f0334957893a819b033401a8261019d056691a81de819f00d4067850d001a24ec858822d0462164c36a863d065a14fc32e8e61068a31b43da87bb0f66135c3ca87a90d561cb45c18103079a4b642ea875725ae16e443b40cf86be03360558931064603346879324819b003401a88770a1a18dc06680ce80230d6c00841578d222d2a0a3d18525d904ce07591fa8263268c0b1411d8676203a008c2db0021045e0e48d4e819f237c1328e6112750336410893a818f182c3da40b39b3e235406b40b18b721692056d235054d018e031815a8133142490d80b4806b01d47ba81c5006a01d48de92f704d6363c13f80f7065101d603a80b100fe0e0401a865901321a4c056409980ea01fc04c80b10efa1a0c12740b1806a01d405891b9015602ca058c075006a02ac05880b38c8604c2058c07501320fd403f8f73253a18a430d8beb0c621f040f180b08133196403a8035015601fc0db869301320e04056c27d17d5026609886610f761ef406384fb17ba1aac08e816080eb02cc4eb807f01660e042d8809900ea176c00683f5015a422c98781390fe21f0481584250a66244c2388318816702ac01a8099016502b626380758cb201d4269807f03f6059c32c80ab013201d406780ad053a176c2948c3b045e1b4c2df81171ebd02b61c087c104fa4d2c05680cd09a502b61c085b1015903360fd838104fa4d2c3e08c15019a1f6c24d853309c9045e8138f3722e6076c0ab40cf806a02640558075129619743dd86ab0d9604c427d8133185e318c62f8be5225e3162066c135139901d604c807f006a003405580b30b6215942d880cd2522415425e92a320e64e3429b807517f103361c085b10f82366c3e4827d097a14dc06680ada70615243f880ad058903369de8d19038d02ce09884fb0cc21eec355813316d5) (ReplayFast.packedGroup 6 0x1d7c2298480815b01cc0ee82431f2603146e78dd1221a45641a08167277605bc0e18ee7020e00a42528655095e4c8c3f08f8d078e017c40380ac81cb01ac7c9845b048603647cc81d91f1203e407b8f4d1cd203947c883cf089a12043a0875f0eba0884719822881cb3e640ec8f8901ee39a407c8f4d00d6090c7c981f901ca1c143af875b22b208843b983410ba214540b393bb02de12940f740e583b23e2407c8f4d039e03dc7348f9308b6090c06c80cb0b82170c0728f8d04421ddc28984d70de50886121910d22b2119c89d8341094a3c5c0b3816f03dd07e67a68f99011a3e4c12181330bd23e5a0ecc08d00d63e4c22d824301b2032c6e78dd105a617b440081330ebe1d743ad8f4d22b244fc3708d73055603d403d81d91f163d0c734824d1e2e00ec1a08f91021e07e40b3845102ba4b847c683691ace08843fc425f8bde3e5a12ec0f301de0a0203dce6900f63dba12dd15925f509568558f4284a70ac49e6424f8486093c7c942518d4a093e9a88f96849b39a401d8f9308b6090c993424980ce3c5a122cee704463e42121cf931f1e090620b8f96847f3d0c9ac8f16847305fc78b4233889a08c668b8f90844706840d28f4302123b72109c167277605bc25981ee83f34d8405141ef80523b9a0f4c4b31e2d070e7a68e69277605bc1e18ee6826b192c32884d2823320d454988150f1a0462095c0e30eb102ce0c292a2812302cc561408981221e2a008c31700220dec1244011893e0042012c5e91a7a15ac2ce874f004a1a7c2cf4011802204d40fc83110646397c7ac808903ea3d742f48e4d1ebd004609a812b1cde04ac008809303f20c8c044827504ee07d40e18d2d0ad2078c7e18fd91f1e3dec0e6845701d61c2a0f1cf690bf5070e7ec8fdd0bd23f7a095c011026a059c0d0831106460e8c1e78e4d02e24bac095874d0e9e1a6484d81e3212a07340e581c31cd505c60b8827504ee15b47bf8f970e223fba0b8ce790ad639da095c3230622004472683cf026a059c0d083a325d61d343a78699213605c40f190950396070c0958e58838702240fa81c302fe3ca20f1ce731fd209d413b8f931c2e3df20b8c16706b205c484a8e731fd209d438b8f9282e30d6405f81cb04be05c4044827503ea3e647c981c38bd2070a0b8ce5906ce39a2095c4b30255004609a81e302ce06841908323074605c47908e711fc2072c044827501d607ac0fa8fe31f221bec01685e900223f943518fc482e304d40f1817f1ce104d60f181f902ce068419083a300e604d40f491e10d721a640f781eb039a07240b88f471f8a025c3518fe509663f5c16e812b06ce3e420b8c16703f207a48f086b90d320e8c0d081ef02e214a40f581cd0d661b7486190bb026a0c5c10992bb094a148426b84f71055084e03984b302560d647e1836721223e3c2e38fa883df07e40f18f5702ce07e40f491e10d6a44fc0d081ef1aba084c111846f02aa0254753422383f23d7a109c1f903d23d540b391e10d6642ec0fc83cf26e23d72095c775025507be0fc8f58826b01cc0fc83170642062409a81ef01c6036c07390e11d5d07be0fc80730312078c0b381a10642478435986b5217644fc0f782130462025c0da86a304463d5c1198d5d1eb108ce75583cf26e23ac2118c21303de059c8f086b5227e1acc0f181f903420c5c18882330bf608e4120823f0461090679f8d5d1d4108fe111806503a22c9416c82971ea23574752423983f23d5a119c1f900e6062409a831706424382109c16723c21ae434c81a1074607ac47d81c91e06059c8f086b90d3206841d188fb03de1ad489f86b3217607e4039818903c60c8404b81b50d463c841098e9f1d2e0f3c9b88e9c842700ec051844d1e4507be0b391e10d721a6435a913f0d6642ec03981f90312078c0d0832106220e8c666852308de07bc65781b5042623ec0e68e931e56357479642138446084c0eb8f0f04633c446ae8e9084273d8c7b083cf26e23d9a0f7c311064233340fc852308de11540b391e10d721a6435a913f0d661b7485d8073031201940f181a1074607ac0f781b50446084c7b18f611eca3aa459283cf25d61134114c5c9086d088e7b58eb30076356c7b6421380ca0b7c6f88b251d5907be19081f906f60efc0398189026a0c5c0f742058bd2120a0f7d0e1071107a607180e71eb1078e04d846b02a9071e26b8520838705fc793418d848a00d20b0c0ab23e1056600d8232829f15d403b414b80d6024c22f9110815b02b4951413d838e070c08492de825f00940244125843a003412940e588a240dc3a240c788ae112421540b788224eca05ac0ed01ca421a04fd0d72176129c23289971d710266020807711b2038c7a7402f857600ba043c423082e39f2040c06500d639ba037cebd027a1f54453406383ae483a030c06100c6172c2078cbf163e07a4040814900de01d413b87ed02823be410285db1fdd01be7cb8359050209fc73b91b71f5a171c86186b325f61e14765406380c23944135806304e601d4037406380c2394404385430282052c268815909da018a043c26700c239442a1808102923be4268869101320524135826711be01d41388b85016e370a040ce5100df058465f4061997e1a440308141157a05649e4806280c3018465f85cb016a021c040839701ae01bc18b81ef0102172c65f8061016a))))) (q (q (q (ReplayFast.packedGroup 6 0x35cc155851110ce3d0c25284c725c1020e08881cf0f360d94252815d0a22059c35386ff03d900667c9800b1f2a03c47a6852f01de036478b93bb27561bec8ac813e801700141218f9301b2002c0fe8f4d0446020c7c680191cd2087c04c80410d661ad435c8039227e1a640568f43010a0af48ad81ed1d6e14a4079918b1f12135c1d281911f1604140bc4085810a0872056c0831f1a090c0fe8019043e39a404c86b30dba02b40028f93022a067476e81ac810b020c7c6824303fa006410f8e6901321acc36e80ad1e9a00147c981a502ca3d0c7c88115033a135c2b34019815a07f47a6800501de3adc11280831f1a3e4c0778eb7015a001400581fd1e9a088c15e86bf007200643cd884f182e3c5c3e98f4280333e4c0778eb701063e3415e86c50d3203dc7c480ad000a002c0fe8f4d044618a430f824301b2373c6e88f8b018609141d28085139607ac00c82471e2e05344d040ad81063e340fe8f4d04863e4c0d080ad1e8602f407b80ef1f123adc0238451057a1b2435284391f32078c7c580c3074a0b4442e81f70e0d02f60568f430342020c7c68005001607f47a6822304863e4c06c8e69043e026402087930d661ae48ad8eb700721a6407981ed1f1214a41d2918b1f16135c3cd8191020a3c5a056c1a101063e347c980ad1cd2087c3c9821c815b06840418f8d000a002c0fe8f4d044618a430f82431f2603646e78dd101ee03bc7c48eb7008e114415e81470d8a1b1c36486990e461a9421c8f9903c63e2c1d282d103e207ac184816708ea006412480bc8107001400581fd1e9a088c1218f9301b202b473480f701de3e2475b808d084a3e3c03584590466020c0598ee7037e010c0a380a10d7e08843708f8b05a617ec7cc408383fa3d340568e6901de3adc119842501ee002c0028243048a1e6c78b810b01062392122cf891e9a3e2c06189c6846700140d08225834a213c7a14223839a072c7c581798f363c5a0b2c1a9044502b60fe8f4d02ca3c5c0e58073043e01940028f9301b23e3c22c80ad01e63e240319159140e3e1c11281790126023c7c88f43022a1ff20bcc00500e607f47a68f8f015a03cc7c4806502ca3c5c0e58f9308b2036410f806322b2281c7c3817905d63e2a0bcc07303fa3d347c780ad01e63e247c98459043e01942c786b3027d0596039821f00ca07f47a6800b000a090c7c980d90f3604440b28f8b067605e4773803d00ee3e3c3598459015a03cc3fe8f891f22024c2c74179800a002c088817902bd087e0fe800b000a18a430f8dcf1ba2059c00c93ba83fb002c0658d8283c30a7415282a11ede3e1c10f8294835b135c0d64147800a187c31580c91b9e0a741508146835b159c7c8400b83c23e3c0058f8d01de3adc0238f9308a2129499187491c6644fc0d641e1894a002c7c68f931cd23e3c02081e080173e4c00581f788b23e3a0a3c1471f0d04fe73480638486478a005c4a5000a3e4c03184b31f1e3c5c085800b1cd208cc7108f4d208e14d40a88f43109e07dc0fe92468017042c7c780050486036406580c901ee03d47c48f4d0396002c16982cd1f323e1c1128295229a4e4c2f0410b800a042c07a825f1e99042e0b38005019239a4109816b1dce042c02f813f028607f419a839880c73e2c06280cb019209347a687651f120b441228eb701ea39a401d808d0486036425980631e2d09367c584a5000a090c06c81cd049a39a407b8f8905a212cc7c78f170016097e0b48ee70167003408580b2849b08cc7c942459f2603bc0788e691e9a08ce1268f8e8453114c7c9422384463b9a0d6c0ef1d6e03d47a68e491dce036405182450342069426b80e59f563d0a002c0e51f2603647c782291d6e06b407b80f51f123d340028f8d08a2011c7cb85ef016e1d7c3ae910d1c6644fc9918245094a135c60b4005835a08a475b8f9300aa109411981ad01ee3e241148eb71f263e3c22c824301b200147b78e150d921a9412f8482800b06b41148eb71f1e03946e78dd104c203d47a68f9308b2090c06c91f7182e14a426b84810eba4304719913f048a20ac72480051f223b9c2718223030a00a47a18ce5032109862128055096212b439783fb0c5906b61148eb71f1e39a40d68f9308b2090c06c826125f5098e252932284c300ec35a86bd227e1a94051824f89f212020d6c0e504523adc7c9844d1f2211448d28f8c815b3adc7348f9308b2090c06c81dd015a084c37d875f035a3e34127848101ba113412ecf431c8a3e42127c5311f25091606c8e49014620ac12241ad835a1e4a114c0e5048603bc0788e691e9a084c8f18f9301ca3e3c0778e6901e23d3412684590486036406586bd0d4a08a424285290a49093625284b30e063c5a114c0f31f12097c7c94221870a0e942c780c310b5084e7a682131cd1087612e8eb6840b117410240e581ca07e67c98f950a5e3d3407a80f9050103967ca8f8f04ba3adc0728f4d01ea07be099824d1f2104ce07a8e6900763e4c22d82430e963e4c065845122fa3e32072c08d00d63e4c22d824301b2073c0728133222202b473480f704be3e22072c0e51f26116c12181d91cd203dc7c482cd1f0e093c3af875d221a38cc89f81ef1f220f3c22692bb1ab210d42538f4309ae423c78b41ef9f2607bc70a8f6f043a4be20f7c45112be0f447c641d99f26116c12180d9015a) (ReplayFast.packedGroup 6 0x3847c7806b00823d340b383c31dce010c94a8f43034e057407d803100a63e2c0e987af1f0e0b8400c405382ba00ac1d980d50ea5011e252801b000a3e3475b80411e9a059c32a81df008e3b9c021805303423e5c0168149018a1d4c3dc84bb1f1e030c20b854d1ca602bc7c8846d0ad9031675b80051f1a006c023805303423b9c02181df094a059c9e1833b01873e5c01680011f1e105c7298f910fb601547348d5f0ada0296173846d0f19014e77381df06b201047a681670002081c1d183b31f164f0c0cc833b1e86069c8e08f8705c20a6a026ce690076017c2528dd107a60f541e891631f223e3c2de933320a1011e0028f8d02ce003408392a2803700147c680411e9a11f4140401580764d4c35a913f01c2028c3a581a10a520822002c005001f10747cb40059d6e1144023800f002a0014026809b1f220f2c1f6800d0056006c0b38813028604a4773404d9cd2114402380411e9a01bc9bd874b0d6a44fc27c82bc800b003c7348eb70d42001200ac00f1cd23e2475b825b08a21b0c3af86ed1c2a10e414e82a11ede3e649e58f86801f3adc2288047009a006c00e80531ede3e5c2a9800f1f12385437186c3002a4ae2007cf8f08a2011c0208f4d0792003c1f7856d0e7e1fa485d8f952646129c2528085a6e63c5a026c0411e9a3e5c016804d00de3adc13b8f6f08a202143a18f3507923e3a042c45101c21b0c3af824f057901be22e845b1f321fa47ca404d9f2e003475b8451008e03840208f4d02ce00047c4827b0bde01347a181f709061d7489f82bd014a068414e82a10412081c7c38691024a413420082571dcd01362f7802d08a203840208f4d02ce0004026872b0872121c2418f911f3214a422a845b0da23e547c5880b0b360bb40d0818f1f0d01363ae913f057a06840d381411dcd01060b38001008239a40378f1702d23b9c04180511f1e3e347c983c90822003407583f11e8604140268eb7034a114404284ef022d01360378f1702ce05a477380411cd2014400080831f1a3e4c7c783c9082200341f88f43020a023c22c81cb00ce005c0598167008239a400080831f1a3e4c7c783c9082203ac7cb845904ee3dbc79a87430ebe14c424040179f2e0004870829d009a09dc15680171ede3e1c1f383e9042a08d2026cf971f1209ec2f780b5056220ca00bc277055a3dbc7c3804d0aa6085400b40b3811e3e5c7c4827b0bde02d416882cd1f16094c7c3408588a24b8a037cf9702ce01bc0208e691f2603ac97084a50002020c9ab8f8f1f1a3e541138413264614bc886875f26a21c142408f890bd211247cc90bf1f2101be0208e6902ce00047a1806f1dce068c07f80831f1a0214015801d0116103c7c98f971f1e03ac1e480a1015b3e3c035845900021d440a480a70d46000c7c587af1f0d029e7c78f990ada34f42f4914281430004042801d01163e3c7c9845901d6103c0418f8d1e863b9c0d181dd1f2a14bc05e8eb71d760a3a042c00101063e347a18ee70346471c7ca8085081e3e4c11380eb0a5e02f475b804f02be067c35840859dce000404181dd1aea384400681bf1f2e3dbc8e38f8d0aa6057c02584a51f1e089c1e484130ef2048c6db4083884a01544178277247901be0208e6902ce041c00692de808b00340a0404180e6077410982271f1e05bc77393bb020e038c0b3815f094a00349518f8d1ba6010448e87788033023414a92f9053a3e6405082df223d002e0068142800b1af497d4001818a001430f80851e9a000475b80ef1cd200640d0800b02ce05bc0e18ee7066a015c037400b80023adc0778e6900ca03cc7c4800b1f2a02147a681cf1f2614bc041845b000a090c06c91e30d661ae435e86990d4a35240f987051e860bf4155401980023adc0798f8900163e540428f4d1f2614bc22d82430032094437f401980023adc00c80f31f1203bc0058f95010a3d340e78f930a5e001406c84d903da0e940b38f8b06ca070a000c00b1f2a02147a68f930a5e116c12180d9011a08a4240875d0eb61d8489f8699015a13640518001008a00ec2c38f6f1cd209dc7c482f9014d02b60568ee7010a3d3404181a1034a0392056cf9300163e540428f4d0a5e116c12180d9008606a405e8f8d015a468405140ad81063e4c065844d0159021600280cb01921ce407c8eb71f12078404286c30192032c39c8eb701ea39a40418f930f863bfc7c680ad8de63e42042c0851dce032406587391d6e03d4734800b1f2a0014121910d22b20d040b58f1702224dcc2528f8f03f24aec05640858106002c7ca93cf1e86075400280c901961ce475b808d01ea39a401d80f91f123e4c0058f9508b6090c2e682d1059a3e2c1758f868107002c002862b09ae139c04181a1109e0012041c083001607e2041c0831e9a03d40428eb7001607bc7ca40ad82663e42041c0851d6e3e4c0058f9508b6001412180d903ba14bc0e780ad1f16020c78b80bd1f1a030c28887770d4e437c37f910903da3b9c05993ba8187002c7ca84a71f1d02f622891a1057902b60058f951f2614bc0428eb7015a13641d28f8901ee39a40ec8f8e815b002c7ca81cf1f2614bc22d82430dee1bfc3b986a50a261c1433e85e710a23e62042cf9300163e5422d80050486036407780f301e239a47c48f4d00ca14bc0e7801901063e2c06183a505a2136437b87730442)) (q (ReplayFast.packedGroup 6 0x1b47c9800b1dce00140008055084a11f40418f4d02fe3c5c11881cb089a14c437c406d9f26002c7738043000a3e343c982bd1cd21b0c88686d900ce1284096406780163b9c07e80ff1e2e3d0c0bf92e104c63e3a026c4530185004e1e884a501360014000808d009a103c2128f8f1cd202047c98f9701ce0d0422c86b32176101c20580130ada01b42368f1709663e54063878c809b3e4c033804d1cd1019e25283d11f1e019c070800500163b9c021807708b21acc85d8407002601b478b84b31f2a01ac046809b000202f423680d7018f1b441658d731f1502f67c78459094a00140058ee70086038403b86b32176102c037c56d1f2d01b60028e21208e054475c8f4324f23e52026c3d10099019e1e8840f009a16f2031c00505ce0bcc7c48f8b01d2110a02fc4a5094e015c9708f1680b33c5c07e8eb880a7000402a808b1f263e3c7cb841717be014c02b8f9508de14642b6858117d9015e253823880a73e4c7cb8417005a000402985e90bde3e644818f8880a701341ea81f50d1a0fdc20082771ee5013602a83f8808b0684147403b91b247e4063400b801600ec7348f8f008a3e4c2de8459009a3e34073800b0d6214a4002800115d645e475b83d106823e4435e844d26dd0116358800b098e0112026c00b0d6214a4002806711b247e4215403b830a0112005c6b10a5200140d0803b1d6e015c0dc81b51e9a3d0c04781c9009a3e347c980eb03da1bec8ac88d91cd2003c0058f8f1e2e01ac1e48459020a01ba026c001009a014c734404d80763adc0dc8f4d036a3d0c0e486b10a5200140d08f9301d607b437d915900c500ee35881a10a5201647c680bd1cd200ec7a68f930b7a036c002834100da1ae47ca869901a500ee05e80591f1a017c0d086b1035e3d0c01d8f17080a05d47c9804d1a6900ee73485291f2600ec7cb40c58072353201dc1d10076036c002842301860d0422686b30d7a3e4401c86a525e2135c3798ceb08aa3e642f48484817b01647c6800100a5016602c80e11f2501660d086b10a52000406280591f263e3c2078459017903160d080051cd21e4c7c940c38682036c3a3406d81d600141a086b50d7244fc34c8d5d01ba0972028c0eb000a01b2005c10700a205dc00540bf800224441688f990d463e2a053ce69000a1cd203dc02d08b200043af814b0596035c2378f99040a0224169844d1f0e3e241568eb680f3288c991406f81d600149d580bd0dfe3adc35280170901019e000845107763ada02cc18522fd014e0c28082808f251c2c5894280830f243a4910d0d2e1d7c79a8f6f04ee3e2407685ef016d00be017932112e100be2c58058802b001429089571f2900160028f92800f00340308162800b001c00280411e9a4e840b38001000e01047a68015040e00bc05c80bf0d220e8c6e88dcf000a0a3c7c7829d1bd60aec15c8f8923ca01ea017c007000a01047a693a11ba2373c000816700823d340028007002a0a3c73480e70d220e8c7c7845900d60aec6f58f6f05660ae40174015800e01047a6816700020822003cf8f08b201ac00280411e9a059c0008dd1037206c47738f43002a39a42de816b007a3c5c003820f00a6011c7c683c9007a06f4163809502ce058c098806080a701047a6816703aa3e549ad84b3022606ac2904047874639a4073808f1b9e374402383b1076e3e2c7c482d126d1011e02d80010e3a3dbc3d88d33056600be7c490891f0d001e00280411e9a005473480e703623d0c0de8f8f08b201ac0008dcf1ba214d429b8f950cf607540038f8d00b61c7469990e100f63e241599159140e3e1a003c00500823d340d88f4303723b9c00a8e690a6a3e540ea8529007a16f407f808f1f1e0f24073845900f2483c3a586c10d7a0b2c22480070d4a1ce47c8848508da17047cc4015800a01047a681bd1f1e11640b380011b9e3744708804f081e00bc00a8f1701063e347cb80470a5214d429b8f950cf6129c991910d0ebe4d446998f88808f059c00080411e9a083c017c005009e01047a68dcf1ba2006400dcd33076d00667cb8f4d1f1e11640358f8903623d0c04781bd037217bc00c83b51f16074c16880b4803309ec6e78dd1005d00560208f4d000a059c708840f009e06c47a181bd1f1e116403580011b9e374496e8083033e14d429b8f8d1f2e058c7ca867b079205240ea80a701660ae42fc8328800b00147c6801b002a006478b80671d6e03840208f4d02ce00046e78dd1010639a40b58ee71aee3e2c0238207277e049c0d081bb0a6a14dc7a1867b1f2a041402940478002059c0208f4d000a3e3400d801500323c5c0418e6902d63b9c6bb8047199a0112023c01b00823d341dc80151e2e373c0008167000a3e3400c80831cd205ac7738d771f16075c0338eb701c2374410481a1035e40bc7a18105008e3e54029c45b0f5e3e1c17082af052d011e070808d00023e3c22c87af1f0e0b84001880b1f323e4416f911f1ab900661b58041216a3d3200ac0051f1a006c00c80531cd2011c2de80411e9a3adc0b3815f005601bc0b180011f2e052400a8f91014a3e642b685810bd2301c6918c0480a7010423e8f4c808f103c0208f4d00323adc0b3801b02be00ac037816300023e5c0a480151f2202942b68581015e13143dc81c4802b113400a40199d6e01047a68167008e006c0ae802b00de) (q (ReplayFast.packedGroup 6 0x4bac4158437090616dc26b918f1f31003e78b800f1f25005e3a691c5208e1af4068928e801f004c7c880031e9a11342248eb71f1a016c8308e8b03423d0c00780e708fa39a2007c00b1dce000c7a6800508fa39a42de803d00ee0314359400380163b9c00280010006073c7c9803301d614bc75b800f1f1a2bac0d081ed0df6437c7c78059006e00cc75b8f8f002e16f40bf8e10802f004c7c883cf22b244347c980eb00163b9c00287e1002e49dc734400f80663adc0018f930a5e004c7c88461039e0014224803b1cd2003c07584810ec21a6402281ec806f3e3c2078047006e3e32023c0131f220f3c0018f930a5e03ac2308005089200ec2408e690ebe005c88687e0806f103c0198eb700063e4c29780eb039e00140008425014e1bec04081ec802f000c280800b00be129c02b806680073e3c00182411f25000e002800b1dce3e540258e69007a038c03b86b322b2011c7c780331d6e016c0018f1703960142001cf95008e00cc75b805b012a000c00b8bdf1f1e004c7c8845f079e00140058ee7009639a401e80e300ee1acc85d84090c8a456403580930002373c6e880510392088c0e68f431f16043c69d86a306d23e643978571006e08442e781010206183c73a4051812a004c7c8845f00d6024c00086e1059602fc06b8f8908de3e6404482ad1f0d012e0238017000600040198eb700a602040198eb71f2603ac023807900aa01cc00b80131f223e3c1e7845f00d6024c025846f1f3201447c481711f2e4bac886807a80a30b4c2f680b480970254075807300263e441e7845f00d6024c00280010a3e035c26b82cb237e485c0f387591c66471434c84350812018c23c8171016a3e22019c00b00663b9a023c0131f223e3c22f83cf002e3e3402880470eba1ad4025840900d6077404980051f260264075899d1cd201948df80798392072c11f40658bce15a416585c11f3211bc2f140519f1a000c0098f911f1e117c0058ee7000a14a47c980eb089200ec2408e690eba1d8489f86991c923adc1478e11034205fc9d58f168097005c0098f911f1e117c3a4910d0ebe011c2948f9301d61124240404780263e447c98e33038e159a00bcf8f00263e44005804b1dcd000e7c780131f22002c773840f0006011c00b804b894a12cc95d80791e2d011e0058ee700063e34025840f00263e447c783cf08be001429484c5098e3e4c075844909021d7c88687431f2e1d141f78569008d000e20780131f223e3c1e7845f00d6002c7738005000210947c98e691f2e03ac01e8077005a029c35990bb081215b43518f8b039a4d740018f86802f3e340098f911f2611240758f8f1f2e005c05b875f0eba443471987450ace15b426b918e802f00b400085ef0bd23e2448f8f988027002c77380171e9a004c75b803383520132009c0171e9a004c7c6800b1dce00140008f9301d600cc22a846b08da3e3c7ca80651f3210440e7852f03da06840d1828f21923d0c734801d11b223e4028819d0d661c1426b87730b7e144a03cd049221100ce7c78079002e002c0418e69051e02ec019938c81073e4c00b8f4d0a6200147c9845900d601e400b8f4d0136002c773800101ae0b2c0418f430067138c93c803320e5020e04781c9034604aa03cc0171e9a3e4c075800b1dce00147ca81cf0a5e3b84032cf8f0dee019400280131f1a1bec8ac88d91cd244347ca80171e9a002c991805f00ae027c033c0a11e2d0196009800f1f19005e7c98f8f000a004c7c680171cd223648ac80e700ca01e40418eb700ce3c5c9b9808d003a3d0c047808503aa3e542358d82810b116404d800122220b2c06b846d1f3202241698f87055a3e22033c45900f2010400280131f1a005c73488d90d66435c8ac80e700ca000475c8f950a6a4cc44058f430596023c0e891108083002c77380fb01fa021200bc0831d6e004c7c6809b0002013c0c3808b081e3e3c7cb806b0792116400b804100ce10242b6846d0da202b47c590d7014a3e242f782d1257a0a747068f4303a602ca052c09b000a000405287e91e2e3ae47ca40ad8792002c773804b0e7e1d6c79a83ef1ede162413b80b701da3e2200bc1870002020c75b804f01163e3c22c80131f1a0f240358f97081e026c0058ee721923a2c0d08f43011e03fc00b80b903aa07447ca80ad1e2d0276000804f00163b9c7c6804b000a4c8c02090c91d1643840d08f4313ae03fc4ad83e7025901e60098f8d000a027435988d91cd2061c03c409d894a004c7c690bb26463e3a03cc4a501063adc0098f8d00163b9c002804f1c22103c7c78f9700d60f24991845900823a2c7a1808f01fe01e400b8f1703aa12cc7ca408380263e3404184a5013a061c7c78f93009a0384228932308b210440d0910d0ebe15e4986409d8106027473480db1cd212940098f8d00163b9c0028f8f1ba6053c35990bb21ae1de40608227251e07a2041c00b1dce020c7a181a70099020e0468f1726fa3e540058ee701fa004c7c680051f263e3c20884591d72129c37391c50ef1004e0058ee7000a020c75b80131f1e3e4c02680e10352069c7a68f4308fa39a42de814f0d66023478b809f26fa3e52046c10f26e5020e1e8805b07fe00043d8823d0ffa45f402d8001219211ac0cb902a81030684575406d994601da026c06d1cd23e4c0058ee7008600142de804c80db) (ReplayFast.packedGroup 6 0x9c413a846d1b76345470984471c1d002e07c80410c5e3864055800308aa103c0578043000209c413a8dbb1a2a002c191820f1c2614a412c80e723f2011a005c01f0c6219dc337862f0cea18cc005896900360adc3e28175028234dc6c48d6d03424bec359803909de0062021c56f1c15000e309861102aa065406b925b0006010a023c4850902179c27d89688083131c358403f808235b200fc01f0096011c1388dbb1a2a00fc2b484a51c16357c7094047808e007a025c01f0093184c30882750b05011e30986110b0501162ed89ff1c39010e30886170c5e0b94173836d12aa27fc71640419a2a05b46d1401f9c32007c318862f00462fea00fc01f0c5e3864018ce0b000215bc05580ae803f09d400f84c108ee345470c84231c25007e191827505c619dc33786750c663454020826f003e00c40a1801b02ba35b40b5839b0dea3812020c2750c5e34541388dbb007e386419284a5029202bc705856b083638744f98e131c1e039c9cc403d801a0182008c011028900ee87d8ad4805f116c0ed8395032600ba01bc15b14f10096012831a806700940f3402f804a4652015c43b03120862013c4c90d61009642084fb1075008e25c86b0803735446a9867a8017006c006800b02520f8498d931c803700bc4ba896b0b2a02ba00cc1d125e1005e10d86b08027052433040078aca157c2a3823a800b001c34680050a71001e2d6868d0bfa181c237802d0329001634685ad0bfa001423690c6800b001c12585ad22ca008c29a8bd3068a008c00280070d1a16b43038277051636ac39e8271064646dc17b85fd224e14d400981dd0c6215442f381a11a0206ec0d98719073a06dc2eb8f77081e12e408e88a50c6a005c0a490cf045d005e70f800100d2005c05785a125fe15bc3c782d71fb63b147ec80e11ae5001634685ad0c0e001c1388323004617f489380130092006438c8d4b0bae001200cc68d0b5a181c0038277051636ac8db89b5064600341c140179fc601c45d840138b5a004c2af868d21f2181c00b90b5004e11b493d4017899216b4009855f08fa14d4262868d0c0e03e489390f90976001c3188d1b02ae1cf48818db502c638941cf820708da127c0d081b30e0208da009c68d0ecd001e2d686310d1a005c7b984c90a6a1884303815701f2081c00b8f730c421a342d68d1b0976131429a86070c62055c00c82f721f216d48dc847d0c4e06cc2738013062a19243698007167d004e1cd8bdf085a004a00cc21b002f005c0fd80350ab9005e34692890b5a1a3402e8139163e03e48de8e25040e11bc23681b309d201d458940159c2204f2009c347010e3fe420d8e7e801f1314358400b95720242003c38b0f9d0016057895525fe3f2a001c0c905ce4cba000c0071f1e004c7c8800b1dce00147c982432576471435e80011cd200f40cd4001802a06840268eb700063d34121800f03f606c40de911300263e440038f8f25761d2436b8f930002067c23e809d1f2d003e00a80031e9a06840268eb7036206f47c9800f1b9e374400b80e701da39a47c4911300364b7200bc0131f22001c7c792bb238a1af400a80031e9a06840268eb7037a06c47c9800f00163b9c002800124ee39a488992dd21c20c5c00c4015800e003c7c780031e9a004c7c8800b1dce00147c98015207e39a42de803d01ce01b200acf93000e3e3c0098f910a5200541478eb701c21134120932a802b3e4c0098f911f1e117c73485bd00063d340098f9100163b9c002803d01ce00ec03b8f8d0d7a1a94240844d20c23ada003c015094a000c7a6800f001600046e8937302fa00ac0898111000e046200ac4a500063d3400780131f22002c77380050342005c734803d26e605f4020808d02263d0c00a85351f2a3e4c2de81d509c2039c55240158a5a005200bc4a500063d340078013001600046e78dd102f6058c970815f019a34e47a1802b003a022c03092dd098a13ac0018f4d00263e4400285351f2a3e5c270814912c1003e0098f911f1e0f3c22f80031e9a00046e88f17002e003c25284a71f2a061c29a8287041e068401980951c22103c00680611f263e5c00c80250fd23e62019c04d1d6d003e00b800f00163b9c78b80fd00263e447c783cf08be01ac0018f4d012600cc95d80370dbe38cc89f882b086e135c0228f9509c23d0c02381a103623adc02180a301be02a42e98f89053a084414491811f0d011e0018f4d081e4d540ce40459f1e004c7c883cf08be3c5c0078033081a00dc36f8e331056135c89f90c1002e011c025804504aa15a40018f4d00163b9c00286ef1d6e013c8a993930bb5012e0018f4d034201447a1804b040245ba028c1a100063d340058ee7012e06c43f48eb71f12010c06f80a28097002c77380fd0efe41c47c540479f1e004c7c883cf08be3c5c007803300de1032022c0031e9a0004106403780263e447c78f17001e00cc1e7845f081a002c77380fd000a000475c815126523e547a18f8b012e1a8c037403380163b9c07e80131f220f3c22f800500021d243a68e33208e10dc0a98eb902a24ca41ac8f951e863e2c04b86a3165e373200bcf171f1e004c7c8800b1dce0014734803d006616f400b92ba806739a40078f171f1e12942538f950b76000c7a6853500163b9c01e80131f223e3c1e7845f000a3e4c07380770d661af485d86dd0d4a)))) (q (q (ReplayFast.packedGroup 5 0x105c23b4033883211da018c42308ed00be20d8476805b107423b402b882611da012c4d70a4d0026275800880030004015401980021572009c00116d9002e0008b7e800b139c00440018002063435880250156465c3da8727003200040058005006a08ac27d803a800b00940558019000200141ac802d09fa13ec5b48dff0d220e8c8cb87b320421eec355863702c2474c68e8c3300260b4422d81db072a03b410087330fea00ca016c359004a0064000800509f600b451c8dff0156465c3dd86ab04160bfc8ed81610b6a363c5d4402d8156465c3d990210f761aac31b8a37106e2d1c5a4816123a6347461982fb060200ba012c8970033000400c911d0016000401a822b08d1006600080050242176c0558fee800300045bb800111f9002e0f2800d12721ac40068019031a0094513800b12462abc2dc8161204a0bdc17f83850de22cea012c00d101900660068001091d002e00086b1000a002a009d1970f66408483d8858800304bc00c80130f6a1e0c0008149004a00dc2aa849d005a155c27d87b320421eec3558795053a2dbc31b8665042e2da45b5883900622ce201bc4fb0a7e2da2012c01909f6000401683a300261ecc81087bb0d56052414e8b6916d620e40128b6e80332d74016807f0002004c3d990210f761aac3da879502920a743588abd167600648588b7d045a20fc5c0803116f5006600987b5000200343dd86ab02922ac455a8019155d0006000800909de13c45ae4001805a01fc1c085af00021ac2018c63723e2302c6198d1d273e0c0c0ed845b1b0900b694d812f029200c4305802c80631ed4009812e805b003453b812f029213ec01b402986b201f45b7401f8c4a28f46f1401b898a060a00cc7950f0614fc0588de68003000408f400b801a123a004cb6109f62dca001c3e508ed00063588e13000211dc70c84171c15000670c80031be6384c0058529001218c431785ef084a382c704876f000209cc6dd8553015633ca004c0090017000c55f400980123864055862f0089002670c80031be600242f78e12801315a468a800b081e384c00c878f0d6e42ec35e8e0b26a6002437e4019881e15a4055859e801718c423b801f0846002a001ce190006006400d401f8842107468f401b88ee18c471c841d1c61006670c800308ee18c4209841700170fdc71a4003805a18bc0208e190006007c00c801b001609d4018401b808218bc05582188033000c31780411b463864207801f0092345400580e3043247840a486b902c601fc34c8d6d0342033c9d5400b9b4619dc33786751a2a00fc0b780290035000e309861101f238640558003001615a47058583229e) (ReplayFast.packedGroup 4 0x601380191c22056401c8d4103fe00740108001040646ec91e40018012003c01380191c2200340008fc11d823bb484f845114922892000c02b09f6000201cc00f002a007c29c81bf1ea605cc2278000806700640094029802a1ac2000c00100722c32001c02b000600ca000c001005100ee000813a8073000403e400ba746002a019c001168900c600086f4805f0004515402b80020f7a013c4c90015007e344800a801f00041cd40098016003c004401b804e002a004c00b004e0022003c00b000e158c33887668013002c00086b10d1212ec00f8fd90036440c004818124e204ec7e3401f801612ec09b401b9fa63f640158fe6803313140054017802e002a00ac4bb00150006358800b09920002009c0091cde00247ee80311fb10026004802f006a39ca004c0331ced001600491d50009002e00584fb0025000625d84c5001a0004100837b1b3e00543f68ccd051600f485e4001898a0034000814100233be477880351de9000600680010022132439440118032000634882010a72221c08d820106f607040c580010d22004455e8d9f0fda0554235851b007a18645cc8cf521da007a000c11b04020dec0e0801b0d22004494a8abd067e02ec000401b8d22004455e833f098a4f2470887b1003500ce0198fe6806f134c09a84de806b)) (q (ReplayFast.packedGroup 2 0x60423e80c901ee04f41c0802f007622bc60a82948003009c00c8159002a007c007800104ee20a401b801d000e0024010803b00063f3a000c0270032005400f800d000245fc96f904b21b2032c084810d0a72009400240018012009c00c8e11005600e499b80008057003c0138019006200867e0802d1f95) (q (ReplayFast.packedGroup 1 0xe01484db00031ac40068001004e050400c872900210006019800300020064013818100121e8c7e180351f95000e00c8027002a002c708800d0002) (ReplayFast.packedGroup 0 0x2e000401180030025000600d81630001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33611 : (runProg 6 (evenMask 217) (s33611,get4 s33611 0) p33611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h64 h79 h84 h92 h93 h99 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R (R Z7801 u99 99) u116 116),(R u1 Z3 1)⟩,⟨Z800,Z5021,Z800,Z800⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5697 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6528 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4514 u102 102) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R Z5339 u29 29) u93 93) u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2052,(R Z5772 u106 106),Z2052,Z2052⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6854 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4783 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1198,(R Z5456 u102 102),Z1198,Z1198⟩,⟨Z2401,(R Z5872 u127 127),Z2401,Z2401⟩,⟨Z3488,Z7175,Z3488,Z3488⟩⟩,⟨⟨Z583,Z4922,Z583,Z583⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5550 u29 29) u93 93) u106 106) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6240,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3775,Z7531,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5055 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R (R Z5715 u102 102) u106 106),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6572,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4568 u106 106),Z268,Z268⟩,⟨Z1079,(R Z5367 u102 102),Z1079,Z1079⟩,⟨(R u46 Z2154 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3325,Z6917,Z3325,Z3325⟩⟩,⟨⟨Z452,(R (R Z4820 u29 29) u93 93),Z452,Z452⟩,⟨(R u84 Z1225 84),Z5479,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6012 u104 104),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3548,(R (R Z7251 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2692 u20 20),Z6308,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3827,(R (R Z7625 u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4383 u29 29) u93 93) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5732 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3030 57),(R Z6652 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4664,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,Z5405,Z1124,Z1124⟩,⟨(R u108 Z2277 108),(R Z5819 u117 117),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3373,(R (R Z6992 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z489 u106 106),(R Z4853 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1288,(R (R Z5514 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u57 Z2518 57),(R Z6084 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7305 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4974 u29 29) u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1656,(R Z5601 u102 102),Z1656,Z1656⟩,⟨Z2832,(R Z6376 u99 99),Z2832,Z2832⟩,⟨Z3866,(R (R Z7733 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4429 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z5304,Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z5750 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6784,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4737 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5426 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z5844,Z2310,Z2310⟩,⟨Z3425,Z7073,Z3425,Z3425⟩⟩,⟨⟨Z543,Z4881,Z543,Z543⟩,⟨(R Z1365 u28 28),(R (R (R Z5534 u29 29) u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2608 u116 116),Z6172,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3692,(R Z7454 u99 99),Z3692,Z3692⟩⟩,⟨⟨Z770,(R Z5005 u102 102),Z770,Z770⟩,⟨Z1723,(R Z5655 u102 102),Z1723,Z1723⟩,⟨(R (R Z2875 u117 117) u127 127),Z6452,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4006 u102 102),(R (R (R Z7754 u28 28) u92 92) u104 104),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4218,(R (R Z7821 u99 99) u116 116),(R u1 Z7 1)⟩,⟨(R Z806 u79 79),(R Z5035 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1788,(R Z5701 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2939 57),(R (R Z6538 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4526 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1030,Z5345,Z1030,Z1030⟩,⟨(R u57 Z2086 57),(R Z5776 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),(R (R Z6876 u104 104) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4794,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R (R Z5460 u102 102) u117 117),Z1206,Z1206⟩,⟨Z2408,Z5968,Z2408,Z2408⟩,⟨Z3500,Z7189,Z3500,Z3500⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4938 u29 29) u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1559,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1559,Z1559⟩,⟨Z2667,(R (R Z6254 u28 28) u92 92),Z2667,Z2667⟩,⟨Z3783,(R (R Z7578 u28 28) u92 92),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5207 u127 127),Z859,Z859⟩,⟨Z1871,(R Z5719 u102 102),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6592,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z272,(R Z4582 u106 106),Z272,Z272⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5372 u102 102) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),(R Z5792 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,Z6937,Z3333,Z3333⟩⟩,⟨⟨Z456,(R Z4828 u106 106),Z456,Z456⟩,⟨Z1232,Z5494,Z1232,Z1232⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3566,(R (R Z7256 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z663,Z4957,Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6324 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3835,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4396 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R (R Z5258 u102 102) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,(R Z5736 u102 102),Z1925,Z1925⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z5410,Z1128,Z1128⟩,⟨(R u108 Z2287 108),(R Z5824 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3380,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z4858 u102 102) u127 127),Z493,Z493⟩,⟨Z1319,(R (R Z5518 u29 29) u93 93),Z1319,Z1319⟩,⟨(R u121 Z2542 121),Z6112,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R Z4981 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5612 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2838,Z6400,Z2838,Z2838⟩,⟨Z3881,(R (R Z7738 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z5310,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1997 7),(R Z5756 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),(R (R Z6808 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4741 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2345 u110 110),(R Z5851 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3437,(R (R Z7108 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z547,(R Z4888 u127 127),Z547,Z547⟩,⟨Z1386,(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),Z1386,Z1386⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,⟨Z3707,(R (R Z7472 u99 99) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z777,(R Z5009 u102 102),Z777,Z777⟩,⟨Z1730,(R Z5664 u106 106),Z1730,Z1730⟩,⟨Z2884,Z6472,Z2884,Z2884⟩,⟨Z4026,(R (R (R Z7762 u28 28) u92 92) u104 104),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4270 u102 102),(R (R Z7832 u99 99) u116 116),(R u1 Z15 1)⟩,⟨Z811,Z5039,Z811,Z811⟩,⟨Z1819,(R Z5706 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2949 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5353 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2105,(R Z5780 u106 106),Z2105,Z2105⟩,⟨(R u126 Z3306 126),Z6902,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4799 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z5465 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2423,Z5984,Z2423,Z2423⟩,⟨Z3519,(R Z7197 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4942 u106 106),Z621,Z621⟩,⟨Z1571,(R (R Z5563 u29 29) u93 93),Z1571,Z1571⟩,⟨Z2672,(R Z6268 u99 99),Z2672,Z2672⟩,⟨Z3799,(R (R Z7591 u28 28) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R Z5212 u106 106),Z884,Z884⟩,⟨Z1885,(R (R Z5724 u102 102) u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4602,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1108,(R Z5379 u106 106),Z1108,Z1108⟩,⟨(R u108 Z2221 108),Z5797,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3341,(R Z6944 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z469,(R Z4838 u102 102),Z469,Z469⟩,⟨(R u57 Z1250 57),(R Z5502 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2469 46),Z6052,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,(R Z7263 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z680,(R Z4962 u117 117),Z680,Z680⟩,⟨Z1635,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1635,Z1635⟩,⟨(R u126 Z2816 126),(R Z6344 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R Z7665 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R (R Z5267 u102 102) u127 127),Z910,Z910⟩,⟨Z1937,(R Z5740 u102 102),Z1937,Z1937⟩,⟨(R u121 Z3058 121),(R Z6704 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4697,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5418 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5831 u127 127),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3386,(R Z7002 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z515,(R Z4865 u106 106),Z515,Z515⟩,⟨(R Z1337 u92 92),(R (R (R Z5522 u29 29) u93 93) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2560,(R (R Z6130 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3651,(R Z7429 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),Z4994,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2843,(R (R Z6412 u28 28) u92 92),Z2843,Z2843⟩,⟨Z3915,(R (R Z7742 u28 28) u92 92),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4478,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5321,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5763 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3201 126),(R (R Z6842 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4748,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5435,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5857 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3446,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4892,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1391 u92 92),(R (R (R Z5542 u29 29) u93 93) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2625,Z6200,Z2625,Z2625⟩,⟨Z3722,Z7492,Z3722,Z3722⟩⟩,⟨⟨Z782,(R Z5013 u106 106),Z782,Z782⟩,⟨Z1736,(R (R Z5671 u106 106) u127 127),Z1736,Z1736⟩,⟨(R (R Z2899 u54 54) u64 64),Z6492,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4046 u127 127),(R Z7769 u99 99),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4289,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5711 u102 102) u106 106),Z1825,Z1825⟩,⟨(R u121 Z2954 121),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4562 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5362 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R (R Z5784 u106 106) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨Z436,(R (R (R Z4815 u29 29) u93 93) u102 102),Z436,Z436⟩,⟨(R u84 Z1220 84),(R (R Z5469 u106 106) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨Z3534,(R (R Z7228 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4949,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2680,(R Z6288 u116 116),Z2680,Z2680⟩,⟨Z3806,(R (R Z7596 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4377 u29 29) u93 93) u102 102),Z35,Z35⟩,⟨(R u84 Z892 84),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,(R (R Z5728 u102 102) u117 117),Z1895,Z1895⟩,⟨(R u57 Z3020 57),(R (R Z6634 u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4636 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5393 u117 117),Z1118,Z1118⟩,⟨(R u108 Z2273 108),(R Z5810 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3355,(R (R Z6972 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z480,(R Z4848 u127 127),Z480,Z480⟩,⟨(R u121 Z1271 121),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6064 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3616,(R Z7278 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z689,(R (R (R Z4968 u29 29) u93 93) u102 102),Z689,Z689⟩,⟨Z1652,(R Z5587 u102 102),Z1652,Z1652⟩,⟨Z2827,Z6360,Z2827,Z2827⟩,⟨Z3861,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5291 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5744 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R (R Z6754 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5422 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2297 46),Z5840,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3415,(R (R Z7043 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z529,Z4869,Z529,Z529⟩,⟨Z1341,(R (R Z5529 u29 29) u93 93),Z1341,Z1341⟩,⟨(R (R Z2585 u54 54) u58 58),Z6148,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),(R Z5001 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5646 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2858,(R Z6432 u104 104),Z2858,Z2858⟩,⟨Z3982,(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4494,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5330 u29 29) u93 93) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2044,(R Z5768 u106 106),Z2044,Z2044⟩,⟨(R u126 Z3208 126),(R (R Z6847 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4770 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z5444 u106 106),Z1184,Z1184⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5866,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3470,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u108 Z576 108),(R Z4897 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 Z1541 126),(R (R (R Z5546 u29 29) u93 93) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,Z6224,Z2652,Z2652⟩,⟨Z3754,(R (R Z7522 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z796,(R (R Z5017 u106 106) u117 117),Z796,Z796⟩,⟨(R (R Z1760 u102 102) u106 106),Z5687,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2908,(R Z6508 u99 99),Z2908,Z2908⟩,⟨Z4074,(R (R Z7777 u99 99) u104 104),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R Z7806 u116 116),(R u1 Z4 1)⟩,⟨Z803,Z5026,Z803,Z803⟩,⟨Z1773,(R Z5698 u117 117),Z1773,Z1773⟩,⟨(R Z2928 u104 104),Z6532,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4516 u102 102) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5341 u102 102),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2053,(R (R Z5773 u106 106) u127 127),Z2053,Z2053⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4787,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1202,(R Z5457 u102 102),Z1202,Z1202⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3491,(R (R Z7178 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z585 108),(R Z4926 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1547 u93 93),(R (R Z5551 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6244,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3776,(R Z7532 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5056 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2959 121),(R Z6576 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4570 u106 106),Z269,Z269⟩,⟨Z1082,(R Z5368 u102 102),Z1082,Z1082⟩,⟨(R (R Z2160 u44 44) u58 58),Z5789,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨Z453,(R (R Z4823 u29 29) u93 93),Z453,Z453⟩,⟨(R u84 Z1226 84),(R Z5480 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6024 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3550,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z653,Z4954,Z653,Z653⟩,⟨Z1606,(R (R Z5574 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2735,(R (R Z6310 u28 28) u92 92),Z2735,Z2735⟩,⟨Z3829,(R Z7632 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4384 u29 29) u93 93) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5733 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z3031 57),(R Z6656 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4672 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z5406,Z1125,Z1125⟩,⟨(R u108 Z2278 108),Z5820,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3375,(R (R Z6993 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z490 u106 106),(R Z4854 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5515 u29 29) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2524 57),Z6092,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3635,(R (R Z7322 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1657 u92 92),(R Z5602 u102 102),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2834,Z6380,Z2834,Z2834⟩,⟨Z3868,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4430 u106 106),Z88,Z88⟩,⟨(R u84 Z945 84),Z5305,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1993 7),(R (R Z5751 u102 102) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3103 108),(R Z6786 u99 99),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z339 7),Z4738,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z5846 u127 127),Z2336,Z2336⟩,⟨Z3427,(R Z7080 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z544 u79 79),(R Z4882 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1378,(R (R (R Z5535 u29 29) u93 93) u102 102),Z1378,Z1378⟩,⟨(R Z2610 u116 116),Z6176,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3694,Z7455,Z3694,Z3694⟩⟩,⟨⟨Z771,(R Z5006 u102 102),Z771,Z771⟩,⟨Z1724,(R Z5656 u102 102),Z1724,Z1724⟩,⟨(R Z2876 u127 127),(R (R Z6456 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4010 u106 106),(R (R (R Z7757 u28 28) u92 92) u116 116),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4246,(R (R Z7824 u99 99) u104 104),(R u1 Z12 1)⟩,⟨(R Z807 u79 79),Z5036,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1790,(R Z5702 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2946 57),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z189,(R Z4529 u102 102),Z189,Z189⟩,⟨(R Z1044 u29 29),Z5346,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2091 57),(R Z5777 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R Z6881 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4796,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5461 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2413,Z5972,Z2413,Z2413⟩,⟨Z3501,(R (R Z7192 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨Z1560,(R (R Z5559 u29 29) u93 93),Z1560,Z1560⟩,⟨Z2668,(R (R Z6256 u28 28) u92 92),Z2668,Z2668⟩,⟨Z3784,(R (R Z7588 u28 28) u92 92),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5208 u29 29) u93 93),Z864,Z864⟩,⟨Z1873,(R Z5720 u102 102),Z1873,Z1873⟩,⟨(R u121 Z2963 121),(R Z6596 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R Z4586 u106 106) u127 127),Z287,Z287⟩,⟨Z1103,(R Z5376 u106 106),Z1103,Z1103⟩,⟨(R Z2213 u44 44),Z5793,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,(R Z6939 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z459,Z4830,Z459,Z459⟩,⟨Z1235,Z5496,Z1235,Z1235⟩,⟨(R u46 Z2456 46),Z6040,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩,⟨⟨(R u46 Z665 46),Z4959,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5578 u29 29) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6328,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3837,(R (R Z7646 u28 28) u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4397 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R Z5260 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z1926 46),(R (R Z5737 u102 102) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3046 121),(R Z6680 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5411 u127 127),Z1129,Z1129⟩,⟨(R u108 Z2288 108),(R Z5827 u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3382,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z499,(R Z4860 u106 106),Z499,Z499⟩,⟨Z1322,(R (R Z5519 u29 29) u93 93),Z1322,Z1322⟩,⟨(R u121 Z2547 121),Z6120,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7367,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z4982,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5614 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2839,Z6404,Z2839,Z2839⟩,⟨Z3882,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R Z5311 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),(R Z5758 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R (R Z6839 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4744,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5431,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2346 u110 110),Z5854,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3441,(R (R Z7118 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z548,Z4889,Z548,Z548⟩,⟨(R Z1388 u92 92),(R (R (R Z5539 u29 29) u93 93) u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2619,Z6192,Z2619,Z2619⟩,⟨Z3708,Z7478,Z3708,Z3708⟩⟩,⟨⟨Z779,(R Z5010 u102 102),Z779,Z779⟩,⟨Z1732,(R Z5665 u106 106),Z1732,Z1732⟩,⟨Z2885,(R Z6476 u104 104),Z2885,Z2885⟩,⟨Z4030,(R (R (R Z7766 u28 28) u92 92) u116 116),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4272 u102 102),(R (R Z7835 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5707 u127 127),Z1821,Z1821⟩,⟨(R u121 Z2951 121),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4552 u102 102) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z5357,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2121 121),(R Z5781 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3315 u127 127),Z6908,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4807,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z5466 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2425,Z5988,Z2425,Z2425⟩,⟨Z3521,Z7199,Z3521,Z3521⟩⟩,⟨⟨(R Z623 u29 29),Z4945,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1572,(R (R Z5564 u29 29) u93 93),Z1572,Z1572⟩,⟨Z2674,Z6272,Z2674,Z2674⟩,⟨Z3800,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5218 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R Z5725 u102 102),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6604 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4603,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1112,(R Z5380 u106 106),Z1112,Z1112⟩,⟨(R u108 Z2222 108),Z5799,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z6945,Z3351,Z3351⟩⟩,⟨⟨Z472,(R Z4839 u106 106),Z472,Z472⟩,⟨(R u57 Z1251 57),(R (R Z5505 u117 117) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2486 108),Z6056,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩,⟨⟨Z681,Z4963,Z681,Z681⟩,⟨Z1640,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1640,Z1640⟩,⟨(R (R Z2821 u102 102) u117 117),Z6348,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3858,(R (R Z7671 u99 99) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4409 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R Z5270 u106 106),Z915,Z915⟩,⟨(R u46 Z1939 46),(R Z5741 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3059 121),Z6708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4698,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5419 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5832 u117 117),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3388,(R Z7007 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z517,(R Z4866 u106 106),Z517,Z517⟩,⟨(R Z1338 u92 92),(R (R Z5526 u29 29) u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2576,(R (R Z6132 u28 28) u92 92),Z2576,Z2576⟩,⟨Z3661,(R (R Z7444 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),Z4995,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5639 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2848,Z6416,Z2848,Z2848⟩,⟨(R Z3935 u106 106),(R (R (R Z7743 u28 28) u92 92) u104 104),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨Z141,Z4482,Z141,Z141⟩,⟨(R u84 Z999 84),(R (R Z5327 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2036,(R Z5765 u106 106),Z2036,Z2036⟩,⟨(R u126 Z3203 126),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4749,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5436,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5860,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3447,(R (R Z7131 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4893 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1392 u92 92),(R (R (R Z5543 u29 29) u93 93) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2632,(R Z6208 u99 99),Z2632,Z2632⟩,⟨Z3750,(R (R Z7502 u28 28) u92 92),Z3750,Z3750⟩⟩,⟨⟨Z783,(R Z5014 u106 106),Z783,Z783⟩,⟨Z1741,Z5682,Z1741,Z1741⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6494 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4058,(R Z7771 u104 104),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4291,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5050 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R (R Z5712 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4565 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5363 u102 102) u106 106),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6912 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z440,(R (R (R Z4816 u29 29) u93 93) u106 106),Z440,Z440⟩,⟨(R u84 Z1221 84),(R Z5470 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2432,(R Z6004 u99 99),Z2432,Z2432⟩,⟨Z3545,(R (R Z7248 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4950,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5569 u29 29) u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2683,Z6292,Z2683,Z2683⟩,⟨Z3818,(R Z7610 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4379 u29 29) u93 93) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R Z5729 u102 102),Z1897,Z1897⟩,⟨(R u57 Z3021 57),(R (R Z6636 u99 99) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4652,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,Z5397,Z1119,Z1119⟩,⟨(R u108 Z2274 108),(R Z5815 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨Z483,(R (R Z4849 u102 102) u106 106),Z483,Z483⟩,⟨(R u121 Z1276 121),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,Z6068,Z2507,Z2507⟩,⟨Z3619,Z7294,Z3619,Z3619⟩⟩,⟨⟨Z690,(R (R (R Z4969 u29 29) u93 93) u106 106),Z690,Z690⟩,⟨(R Z1653 u92 92),(R Z5588 u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2828,(R (R Z6362 u28 28) u92 92),Z2828,Z2828⟩,⟨Z3862,(R (R (R Z7695 u28 28) u92 92) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4423,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z5294 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5745 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6761,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4711 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5423 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2299 46),Z5841,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3417,(R (R Z7058 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z535,Z4870,Z535,Z535⟩,⟨Z1358,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1358,Z1358⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6152 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3689,(R (R Z7450 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5002 u102 102) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),(R (R Z5649 u117 117) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6440,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3986,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4502,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5333 u29 29) u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2047,(R Z5769 u106 106),Z2047,Z2047⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6848,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z387,(R Z4774 u106 106),Z387,Z387⟩,⟨Z1186,(R Z5453 u127 127),Z1186,Z1186⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3471,(R (R Z7136 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z577,Z4901,Z577,Z577⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5547 u29 29) u93 93) u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2657,(R Z6228 u116 116),Z2657,Z2657⟩,⟨Z3756,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3756,Z3756⟩⟩,⟨⟨Z797,(R Z5018 u106 106),Z797,Z797⟩,⟨(R Z1761 u102 102),Z5693,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2913,Z6512,Z2913,Z2913⟩,⟨(R Z4082 u106 106),(R (R Z7780 u99 99) u116 116),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4194,(R (R Z7810 u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z804,Z5031,Z804,Z804⟩,⟨Z1779,Z5699,Z1779,Z1779⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6534 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z185,(R Z4518 u102 102),Z185,Z185⟩,⟨Z1023,(R Z5342 u106 106),Z1023,Z1023⟩,⟨Z2055,(R Z5774 u106 106),Z2055,Z2055⟩,⟨(R Z3237 u61 61),(R Z6866 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4789 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5458 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2404,Z5960,Z2404,Z2404⟩,⟨Z3495,Z7179,Z3495,Z3495⟩⟩,⟨⟨(R u108 Z587 108),(R Z4927 u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1553,(R (R Z5552 u29 29) u93 93),Z1553,Z1553⟩,⟨(R (R Z2664 u99 99) u116 116),Z6248,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3780,Z7538,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4326 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5197 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1859 108),(R Z5717 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R Z4571 u106 106),Z270,Z270⟩,⟨Z1088,(R (R Z5369 u102 102) u117 117),Z1088,Z1088⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩,⟨⟨Z454,(R (R Z4824 u29 29) u93 93),Z454,Z454⟩,⟨(R u84 Z1227 84),Z5483,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6028,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3551,(R (R Z7254 u28 28) u92 92),Z3551,Z3551⟩⟩,⟨⟨Z654,(R Z4955 u102 102),Z654,Z654⟩,⟨Z1614,(R (R Z5575 u29 29) u93 93),Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6312 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R (R Z7633 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4386 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z5237 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5734 u102 102) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3032 57),Z6664,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4674,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z5407 u127 127),Z1126,Z1126⟩,⟨(R u108 Z2285 108),Z5821,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3376,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4855 u102 102) u117 117),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5516 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z6100,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R (R Z7353 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4976 u29 29) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1658 u92 92),(R Z5606 u102 102),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2836,(R Z6384 u104 104),Z2836,Z2836⟩,⟨Z3875,(R (R Z7735 u28 28) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z5307 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),(R (R Z5752 u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6790,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4739,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5428 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2342 u110 110),(R Z5847 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R (R Z7085 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R Z545 u79 79),Z4883,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1379,Z1379⟩,⟨Z2611,Z6180,Z2611,Z2611⟩,⟨Z3696,(R Z7456 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z775,(R Z5007 u102 102),Z775,Z775⟩,⟨Z1726,(R Z5660 u102 102),Z1726,Z1726⟩,⟨(R (R Z2877 u117 117) u127 127),Z6460,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4014,(R (R Z7758 u28 28) u92 92),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4254,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u1 Z13 1)⟩,⟨(R Z808 u79 79),Z5037,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1791,(R (R Z5704 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5347,Z1046,Z1046⟩,⟨(R u57 Z2097 57),(R (R Z5778 u106 106) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3304 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4797,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),(R (R Z5463 u102 102) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2418,Z5976,Z2418,Z2418⟩,⟨Z3503,Z7193,Z3503,Z3503⟩⟩,⟨⟨Z606,Z4940,Z606,Z606⟩,⟨Z1562,(R (R Z5561 u29 29) u93 93),Z1562,Z1562⟩,⟨Z2669,Z6260,Z2669,Z2669⟩,⟨Z3789,(R (R Z7589 u28 28) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,Z5209,Z873,Z873⟩,⟨Z1876,(R (R Z5721 u102 102) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6598,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,(R (R Z4588 u106 106) u127 127),Z290,Z290⟩,⟨Z1105,(R Z5377 u106 106),Z1105,Z1105⟩,⟨(R u108 Z2216 108),(R Z5795 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3337,Z6940,Z3337,Z3337⟩⟩,⟨⟨Z462,Z4831,Z462,Z462⟩,⟨(R u57 Z1239 57),(R Z5498 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2458 46),Z6044,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R Z7260 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u46 Z667 46),Z4960,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5580 u29 29) u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R Z6332 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3839,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4399 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z5261 u102 102),Z908,Z908⟩,⟨Z1928,(R Z5738 u102 102),Z1928,Z1928⟩,⟨(R u121 Z3047 121),(R (R Z6684 u104 104) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5828 u117 117),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3384,(R (R Z7000 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4862 u106 106),Z503,Z503⟩,⟨Z1331,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1331,Z1331⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R (R Z7413 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R Z4991 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5615 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2840,Z6408,Z2840,Z2840⟩,⟨Z3884,(R (R Z7740 u28 28) u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4472 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z5312 u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z5761 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R (R Z6840 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4745,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5432 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5855,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3443,(R (R Z7128 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨Z551,(R Z4890 u117 117),Z551,Z551⟩,⟨(R Z1389 u92 92),(R (R (R Z5540 u29 29) u93 93) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2620,(R (R Z6194 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3713,(R Z7482 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z780,(R (R Z5011 u102 102) u127 127),Z780,Z780⟩,⟨Z1734,(R Z5667 u106 106),Z1734,Z1734⟩,⟨Z2888,Z6484,Z2888,Z2888⟩,⟨Z4038,(R (R Z7767 u28 28) u92 92),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4274 u106 106),(R (R Z7846 u104 104) u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5043 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R (R Z5709 u102 102) u106 106),Z1822,Z1822⟩,⟨(R u121 Z2952 121),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5360,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2123 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4813 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R Z5467 u106 106),Z1217,Z1217⟩,⟨Z2426,(R (R Z5990 u28 28) u92 92),Z2426,Z2426⟩,⟨Z3524,(R (R Z7205 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R Z625 u29 29),Z4946,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2677,(R Z6276 u104 104),Z2677,Z2677⟩,⟨Z3803,(R (R Z7594 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4366 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5221 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5726 u102 102),Z1893,Z1893⟩,⟨Z3018,(R Z6610 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),Z4614,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R (R Z5381 u106 106) u127 127),Z1114,Z1114⟩,⟨(R u108 Z2225 108),(R Z5806 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3352,(R Z6957 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z477,Z4843,Z477,Z477⟩,⟨(R u121 Z1265 121),(R Z5507 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2487 108),Z6060,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3611,(R Z7267 u104 104),Z3611,Z3611⟩⟩,⟨⟨Z683,(R (R Z4966 u29 29) u93 93),Z683,Z683⟩,⟨Z1642,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1642,Z1642⟩,⟨Z2825,Z6352,Z2825,Z2825⟩,⟨Z3859,(R Z7687 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4416 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5273 u106 106) u117 117),Z917,Z917⟩,⟨Z1977,(R (R Z5742 u102 102) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z6712 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5834 u117 117) u127 127),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3390,(R (R Z7020 u99 99) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R Z4867 u106 106) u127 127),Z519,Z519⟩,⟨Z1339,(R (R Z5527 u29 29) u93 93),Z1339,Z1339⟩,⟨(R (R Z2581 u54 54) u58 58),Z6136,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),Z4999,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5640,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2849,(R Z6424 u99 99),Z2849,Z2849⟩,⟨Z3974,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4486,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5328 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2038,(R Z5766 u106 106),Z2038,Z2038⟩,⟨(R u126 Z3204 126),(R (R Z6845 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4750 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,Z5437,Z1177,Z1177⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5864 u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3449,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z573,Z4895,Z573,Z573⟩,⟨Z1393,(R (R (R Z5544 u29 29) u93 93) u106 106),Z1393,Z1393⟩,⟨Z2634,Z6212,Z2634,Z2634⟩,⟨Z3752,(R Z7510 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z784,(R Z5015 u106 106),Z784,Z784⟩,⟨Z1754,(R Z5683 u117 117),Z1754,Z1754⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6496 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4065 u29 29) u93 93),(R Z7774 u116 116),(R (R Z4065 u29 29) u93 93),(R (R Z4065 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5053 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R (R Z5713 u102 102) u106 106) u117 117),Z1830,Z1830⟩,⟨(R u121 Z2956 121),(R (R Z6566 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4566 u106 106),Z247,Z247⟩,⟨Z1076,(R Z5365 u102 102),Z1076,Z1076⟩,⟨(R u46 Z2141 46),(R Z5786 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3322,(R Z6915 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z443,(R (R Z4818 u29 29) u93 93),Z443,Z443⟩,⟨Z1223,(R (R Z5472 u106 106) u127 127),Z1223,Z1223⟩,⟨Z2438,Z6008,Z2438,Z2438⟩,⟨Z3546,(R (R Z7249 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R Z650 u93 93),(R Z4951 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5571 u29 29) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2689 u20 20),Z6300,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3823,(R (R Z7616 u99 99) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4380 u29 29) u93 93) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R Z5227 u29 29) u93 93),Z897,Z897⟩,⟨Z1908,(R Z5730 u102 102),Z1908,Z1908⟩,⟨(R u57 Z3022 57),(R Z6644 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4654,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1121,Z5400,Z1121,Z1121⟩,⟨(R u108 Z2275 108),Z5817,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3359,(R Z6980 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z487,(R Z4851 u102 102),Z487,Z487⟩,⟨(R u121 Z1277 121),(R (R Z5512 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),(R Z6076 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7298,Z3620,Z3620⟩⟩,⟨⟨Z692,(R (R Z4971 u29 29) u93 93),Z692,Z692⟩,⟨(R Z1654 u92 92),(R (R Z5598 u102 102) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2829,(R (R Z6364 u28 28) u92 92),Z2829,Z2829⟩,⟨Z3863,(R (R Z7716 u99 99) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4425 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),Z5296,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5746 u102 102) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6780,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2300 46),(R Z5842 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3422,Z7059,Z3422,Z3422⟩⟩,⟨⟨(R Z540 u79 79),(R Z4875 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5532 u29 29) u93 93) u102 102) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2596,Z6160,Z2596,Z2596⟩,⟨Z3690,(R (R (R Z7451 u28 28) u92 92) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z758,(R Z5003 u102 102),Z758,Z758⟩,⟨Z1712,(R (R Z5653 u102 102) u106 106),Z1712,Z1712⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6444 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3990,(R (R (R (R Z7752 u28 28) u92 92) u99 99) u116 116),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4506,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5334 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2048,(R (R Z5770 u106 106) u117 117),Z2048,Z2048⟩,⟨Z3231,(R Z6849 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R (R Z5454 u102 102) u106 106),Z1191,Z1191⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5869 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3472,(R Z7172 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u108 Z579 108),(R Z4903 u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1544 126),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6232,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3757,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3757,Z3757⟩⟩,⟨⟨Z798,(R Z5019 u106 106),Z798,Z798⟩,⟨(R Z1762 u106 106),Z5695,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6516 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,⟨Z4086,(R (R Z7789 u104 104) u116 116),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4200 u29 29) u93 93),(R Z7817 u116 116),(R u1 Z6 1)⟩,⟨(R Z805 u79 79),Z5034,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1787,Z5700,Z1787,Z1787⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z6536 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4524 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1027,Z5344,Z1027,Z1027⟩,⟨Z2056,(R (R Z5775 u106 106) u117 117),Z2056,Z2056⟩,⟨(R u126 Z3301 126),(R (R Z6867 u99 99) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4793,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R Z5459 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2407,Z5964,Z2407,Z2407⟩,⟨Z3498,Z7185,Z3498,Z3498⟩⟩,⟨⟨(R u108 Z590 108),Z4929,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1558,(R (R Z5553 u29 29) u93 93),Z1558,Z1558⟩,⟨(R Z2665 u99 99),Z6252,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3782,(R (R Z7568 u28 28) u92 92),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4330 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5198 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5718 u102 102),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2961 121),(R Z6584 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R Z4578 u106 106),Z271,Z271⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5370 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2207,Z5791,Z2207,Z2207⟩,⟨Z3328,(R (R Z6936 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z455,(R (R (R Z4825 u29 29) u93 93) u127 127),Z455,Z455⟩,⟨Z1228,Z5488,Z1228,Z1228⟩,⟨(R (R Z2453 u79 79) u127 127),Z6032,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3564,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z657,(R Z4956 u106 106),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5576 u29 29) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6316,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,(R Z7641 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4392 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R Z5257 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u117 117),(R Z5735 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),(R Z6668 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4682,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5409,Z1127,Z1127⟩,⟨(R u108 Z2286 108),(R Z5822 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3378,(R (R Z6995 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z492 u106 106),(R Z4857 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R (R Z7356 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R Z704 u110 110),Z4979,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1659,(R Z5611 u106 106),Z1659,Z1659⟩,⟨Z2837,Z6392,Z2837,Z2837⟩,⟨Z3880,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5309 u117 117) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1996 7),(R Z5755 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4740 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5429 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2344 u110 110),(R (R Z5849 u117 117) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,(R (R Z7097 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z546,Z4886,Z546,Z546⟩,⟨Z1384,(R (R (R Z5537 u29 29) u93 93) u102 102),Z1384,Z1384⟩,⟨(R Z2612 u116 116),Z6184,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3703,(R Z7459 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z776,(R (R Z5008 u102 102) u117 117),Z776,Z776⟩,⟨Z1729,(R Z5663 u106 106),Z1729,Z1729⟩,⟨Z2878,(R Z6468 u99 99),Z2878,Z2878⟩,⟨Z4022,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4266,(R (R Z7830 u99 99) u116 116),(R u1 Z14 1)⟩,⟨(R Z809 u79 79),(R Z5038 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6546 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4535 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5352 u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2099 57),(R (R Z5779 u106 106) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3305 126),Z6892,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4798 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z5464 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2420,Z5980,Z2420,Z2420⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩,⟨⟨(R Z620 u29 29),(R Z4941 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1563,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1563,Z1563⟩,⟨Z2671,Z6264,Z2671,Z2671⟩,⟨Z3793,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5211 u102 102),Z882,Z882⟩,⟨Z1879,(R Z5722 u102 102),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,Z4594,Z294,Z294⟩,⟨Z1106,(R (R Z5378 u106 106) u117 117),Z1106,Z1106⟩,⟨(R u108 Z2219 108),Z5796,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3339,(R Z6941 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z467,Z4832,Z467,Z467⟩,⟨(R u57 Z1245 57),(R Z5499 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2463,Z6048,Z2463,Z2463⟩,⟨Z3579,Z7262,Z3579,Z3579⟩⟩,⟨⟨Z679,Z4961,Z679,Z679⟩,⟨Z1634,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1634,Z1634⟩,⟨(R u126 Z2813 126),Z6340,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,Z7652,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4404 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5266 u102 102),Z909,Z909⟩,⟨Z1931,(R (R Z5739 u102 102) u117 117),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6688 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4696 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5416 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z5829,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3385,Z7001,Z3385,Z3385⟩⟩,⟨⟨Z514,(R Z4863 u106 106),Z514,Z514⟩,⟨(R Z1336 u92 92),(R (R (R Z5521 u29 29) u93 93) u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2556 u117 117),Z6128,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R Z7418 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),Z4993,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5616 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2842,(R (R Z6410 u28 28) u92 92),Z2842,Z2842⟩,⟨Z3886,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4474 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5316 u102 102),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5762 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4746,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5433 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5856 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3445,(R (R Z7129 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z557,Z4891,Z557,Z557⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2623,(R (R Z6196 u28 28) u92 92),Z2623,Z2623⟩,⟨Z3716,(R (R Z7491 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨Z781,(R Z5012 u106 106),Z781,Z781⟩,⟨Z1735,(R Z5669 u106 106),Z1735,Z1735⟩,⟨Z2897,(R Z6488 u116 116),Z2897,Z2897⟩,⟨Z4042,(R (R (R Z7768 u28 28) u92 92) u116 116),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4278,(R (R Z7848 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),(R Z5046 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1824,(R (R Z5710 u102 102) u106 106),Z1824,Z1824⟩,⟨(R u121 Z2953 121),(R (R Z6560 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4560 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5361,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R (R Z5783 u106 106) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z6910 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4814 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R Z5468 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2428,(R (R Z5992 u28 28) u92 92),Z2428,Z2428⟩,⟨Z3528,(R (R Z7217 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨Z1584,(R (R Z5566 u29 29) u93 93),Z1584,Z1584⟩,⟨Z2678,Z6284,Z2678,Z2678⟩,⟨Z3805,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4369 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),(R (R Z5222 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,(R Z5727 u102 102),Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z6632 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4624,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1116,Z5390,Z1116,Z1116⟩,⟨(R Z2241 u99 99),Z5809,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,(R (R Z6961 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z478,Z4846,Z478,Z478⟩,⟨(R u121 Z1270 121),(R (R Z5509 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2499 108),(R (R Z6062 u28 28) u92 92),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3613,(R (R Z7276 u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z684,(R (R Z4967 u29 29) u93 93),Z684,Z684⟩,⟨Z1646,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1646,Z1646⟩,⟨Z2826,Z6356,Z2826,Z2826⟩,⟨Z3860,(R (R Z7688 u28 28) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z5276 u106 106) u127 127),Z935,Z935⟩,⟨(R u7 Z1981 7),(R (R Z5743 u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),(R (R Z6738 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4706 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1143 7),(R (R (R Z5421 u29 29) u93 93) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z5836 u127 127),Z2295,Z2295⟩,⟨Z3413,(R Z7036 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z522,Z4868,Z522,Z522⟩,⟨(R Z1340 u92 92),(R (R (R Z5528 u29 29) u93 93) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6144 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R (R Z7447 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5642 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2857,Z6428,Z2857,Z2857⟩,⟨Z3976,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z163,Z4490,Z163,Z163⟩,⟨(R u84 Z1008 84),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2042,(R (R Z5767 u106 106) u127 127),Z2042,Z2042⟩,⟨(R u126 Z3206 126),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4768,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5443 u102 102),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5865 u117 117) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3469,(R (R Z7134 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z574,Z4896,Z574,Z574⟩,⟨(R u126 Z1539 126),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2635,(R Z6216 u104 104),Z2635,Z2635⟩,⟨Z3753,(R Z7520 u116 116),Z3753,Z3753⟩⟩,⟨⟨Z795,(R Z5016 u106 106),Z795,Z795⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5686 u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6500,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R Z4068 u29 29) u93 93),Z7775,(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4314 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z5054,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R (R Z5714 u102 102) u106 106),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4567 u106 106),Z267,Z267⟩,⟨Z1077,(R Z5366 u102 102),Z1077,Z1077⟩,⟨(R u46 Z2143 46),(R (R Z5787 u106 106) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3323,Z6916,Z3323,Z3323⟩⟩,⟨⟨Z446,(R (R Z4819 u29 29) u93 93),Z446,Z446⟩,⟨Z1224,Z5473,Z1224,Z1224⟩,⟨(R Z2449 u79 79),(R Z6010 u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3547,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4952 u29 29) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5572 u29 29) u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2691 u20 20),Z6304,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3824,(R Z7624 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4381 u29 29) u93 93) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R (R Z5229 u29 29) u93 93),Z899,Z899⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R Z5731 u102 102) u127 127),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z6648 u99 99) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4656,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,Z5403,Z1123,Z1123⟩,⟨(R u108 Z2276 108),Z5818,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3372,(R Z6990 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z488 u106 106),(R Z4852 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1282 u93 93),(R (R Z5513 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2512 57),Z6080,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z7302 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4973 u29 29) u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1655 u92 92),(R Z5599 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2830,Z6368,Z2830,Z2830⟩,⟨Z3864,(R Z7732 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4426 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z5301,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z5747 u102 102) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6783 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4734,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2304 46),(R Z5843 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,(R (R Z7072 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z541 u79 79),Z4876,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1364 u28 28),(R (R (R Z5533 u29 29) u93 93) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2607 u116 116),Z6168,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3691,(R (R Z7452 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z764,(R Z5004 u102 102),Z764,Z764⟩,⟨Z1720,(R Z5654 u102 102),Z1720,Z1720⟩,⟨(R Z2874 u117 117),Z6448,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4002,(R (R (R Z7753 u28 28) u92 92) u99 99),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4510 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5337 u29 29) u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2049,(R Z5771 u106 106),Z2049,Z2049⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6851 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4782,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R Z5455 u102 102),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5871 u117 117) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3475,Z7173,Z3475,Z3475⟩⟩,⟨⟨(R u108 Z581 108),Z4921,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u126 Z1545 126),(R (R (R Z5549 u29 29) u93 93) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2661 u116 116),Z6236,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z799,(R (R Z5020 u106 106) u127 127),Z799,Z799⟩,⟨(R (R Z1763 u102 102) u106 106),Z5696,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2926 u116 116),Z6524,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4098,(R Z7794 u116 116),Z4098,Z4098⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33611 ok33611)
