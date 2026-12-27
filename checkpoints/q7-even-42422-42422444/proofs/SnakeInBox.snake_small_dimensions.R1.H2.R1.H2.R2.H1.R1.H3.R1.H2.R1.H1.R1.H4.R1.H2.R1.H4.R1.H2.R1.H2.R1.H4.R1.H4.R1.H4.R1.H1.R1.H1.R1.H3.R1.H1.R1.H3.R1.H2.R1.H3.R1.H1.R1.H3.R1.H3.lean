import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s15750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6272640659568023879692) (lf 155653) (lf 155653)) (lf 3557179428) (lf 15772442787) (lf 131948911951916)) (node (node (lf 81605370723245044590002182) (lf 10335617050) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 125907840311429) (lf 62129789796432) (lf 1144026463994478644)) (node (lf 10067542152) (lf 114362968211596) (lf 3244315) (lf 8855491097756464660534)) (node (lf 819750800901554310) (lf 14967005335) (lf 1080963975456096310) (lf 8634085149367948017748))) (node (node (node (lf 1409359877) (lf 7231979437793722482700) (lf 1409359877) (lf 1409359877)) (lf 34088820293674) (lf 7449665575) (lf 1053952271081603116)) (node (node (lf 3288473609) (lf 8781415882289246978086) (lf 3288473609) (lf 3288473609)) (lf 44535120453701) (lf 2023651) (lf 1080987063388209204)) (node (lf 2147647500) (lf 16040845519) (lf 3342675) (lf 123153356161082)) (node (lf 90068884532267569981440010) (lf 50033349713947) (lf 1026930675532202056) (lf 1080983765390327898))) (node (node (node (lf 581639) (lf 104463537258516) (lf 581639) (lf 581639)) (lf 1564833) (lf 60480320979018) (lf 125352379449388)) (node (node (lf 1812127763) (lf 111063962566726) (lf 1812127763) (lf 1812127763)) (lf 114912455598217) (lf 66528440295513) (lf 100063611666486)) (node (lf 14966841503) (lf 132506252353737) (lf 119856096297004) (lf 954873080219074632)) (node (lf 7449468971) (lf 140202833862875) (lf 1080980466318344203) (lf 7453151213295266594824))) (node (node (node (lf 221195) (lf 6125057707475405668378) (lf 221195) (lf 221195)) (lf 46734412161093) (lf 110621361578709332567638062) (lf 8053538868)) (node (lf 116558232961156) (lf 8043708269824413548682) (lf 3227907) (lf 8412670160794827784246)) (node (lf 15235080355) (lf 1794259) (lf 128652189450292) (lf 1080973869785677896)) (node (lf 1450129) (lf 53332622901328) (lf 1144037459983581280) (lf 81373255860236)))) (node (node (node (node (lf 1138821) (lf 8781397853597086302220) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 57181383442500) (lf 954863182198259756)) (node (node (lf 1695889) (lf 84669375381530) (lf 1695889) (lf 1695889)) (lf 8412634141899923931268) (lf 16175186128) (lf 1053958868151468084)) (node (lf 3959676955) (lf 5302214727) (lf 3260711) (lf 954873077803057210)) (node (lf 11879620745) (lf 122059885166742) (lf 123154631229498) (lf 9371972926716181774420))) (node (node (node (lf 9463472261) (lf 7453376395475658784780) (lf 9463472261) (lf 9463472261)) (lf 34638576148527) (lf 7584161893) (lf 112158239719468)) (node (node (lf 9731940489) (lf 11409227818) (lf 9731940489) (lf 9731940489)) (lf 57729796874311) (lf 1859763) (lf 1080989262411497524)) (node (lf 4228112411) (lf 62128917192781) (lf 3309935) (lf 131949449314362)) (node (lf 128654337392778) (lf 50033282596890) (lf 954875280517398604) (lf 1026943868396666976))) (node (node (node (lf 1630343) (lf 855765298966937620) (lf 1630343) (lf 1630343)) (lf 1597507) (lf 131407411765419) (lf 139646433427500)) (node (node (lf 14161191059) (lf 13556711498) (lf 14161191059) (lf 14161191059)) (lf 1663051) (lf 8121024600) (lf 8265042165009354391606)) (node (lf 15100813471) (lf 8855378520966094717072) (lf 8053424139) (lf 8634058121173113978952)) (node (lf 16040468655) (lf 140202833862815) (lf 1008926172627337306) (lf 93467615510536))) (node (node (node (lf 1269899) (lf 7010501423015074758682) (lf 1269899) (lf 1269899)) (lf 46734412128261) (lf 140203907735759) (lf 1008916274136809524)) (node (lf 1252030385236402182) (lf 1679437) (lf 3178761) (lf 8265123229802647207990)) (node (lf 1351717) (lf 48933972369429) (lf 8053489675) (lf 954875279242330188)) (node (lf 1466419) (lf 15101313184) (lf 1144039658134208523) (lf 7453160222693544607756)))) (node (node (node (node (lf 1204363) (lf 765688908372852748) (lf 1204363) (lf 1204363)) (lf 105015642742935) (lf 125909316706469) (lf 100063611633708)) (node (node (lf 1695879) (lf 7453340377673756033056) (lf 1695879) (lf 1695879)) (lf 1630279) (lf 16174940336) (lf 1008926169741606964)) (node (lf 119857371897994) (lf 14027448519) (lf 3244331) (lf 1053952271081603130)) (node (lf 11141415048) (lf 1108007568218308758) (lf 8053538823) (lf 9372026969911710318676))) (node (node (node (lf 11074117765) (lf 1071933684510949388) (lf 11074117765) (lf 11074117765)) (lf 12819292319) (lf 7584161865) (lf 116556286296108)) (node (node (lf 11879456905) (lf 909820590197129258) (lf 11879456905) (lf 11879456905)) (lf 57729259986953) (lf 991351) (lf 128650914381876)) (node (lf 10805829787) (lf 123709085573321) (lf 100064886702087) (lf 8265060189303468556360)) (node (lf 26941055082509) (lf 122060489179290) (lf 1080976070084001868) (lf 1053967665184194660))) (node (node (node (lf 1188989884648439812) (lf 7453223278585886048278) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 13624713411) (lf 129207784521898) (lf 1080963973643681844)) (node (node (lf 1220629) (lf 7674737355146901635140) (lf 1220629) (lf 1220629)) (lf 58829979607107) (lf 69826907979838) (lf 900819989085880374)) (node (lf 2885984291) (lf 6107603027) (lf 100064886702132) (lf 8634085142770878251080)) (node (lf 12819226791) (lf 17114587343) (lf 1080983766665396314) (lf 114358336749576))) (node (node (node (lf 3020005381) (lf 93468823470106) (lf 3020005381) (lf 3020005381)) (lf 125907840311491) (lf 1144046262788374734) (lf 109959216431156)) (node (lf 1499287) (lf 42336164282380) (lf 3162383) (lf 981884782378696758)) (node (lf 55528357404677) (lf 46734747664404) (lf 100064886734902) (lf 1026932873280389196)) (node (lf 3557187603) (lf 1859683) (lf 1144042957541720170) (lf 84671790792716)))) (node (node (node (node (lf 1597587) (lf 111060070252556) (lf 1597587) (lf 1597587)) (lf 1107989974220062870) (lf 15369535652) (lf 954873077803057196)) (node (node (lf 1140957193) (lf 8781415881189735350308) (lf 1140957193) (lf 1140957193)) (lf 13490512067) (lf 811091) (lf 119854821228596)) (node (lf 2214764557) (lf 14966972619) (lf 3342663) (lf 1008922871206674490)) (node (lf 32438613270563) (lf 66526963769417) (lf 918844280247222283) (lf 8855464095949909688410))) (node (node (node (lf 13221798021) (lf 693635712381304852) (lf 13221798021) (lf 13221798021)) (lf 140200551833775) (lf 66528037642313) (lf 1144034160575987756)) (node (node (lf 14027202705) (lf 111063425695806) (lf 14027202705) (lf 14027202705)) (lf 48933703852041) (lf 974903) (lf 139646433427508)) (node (lf 12819095707) (lf 114912724066449) (lf 9328607276) (lf 8043735289215570313288)) (node (lf 26391299260428) (lf 53332690034767) (lf 1008922874092453972) (lf 1080992561483350122))) (node (node (node (lf 13490069641) (lf 87971265249306) (lf 13490069641) (lf 13490069641)) (lf 15235375299) (lf 69826572574827) (lf 116553870164020)) (node (node (lf 5704425477) (lf 936859779073704010) (lf 5704425477) (lf 5704425477)) (lf 129206509478091) (lf 140204243140798) (lf 8412634131997808754742)) (node (lf 12013838499) (lf 1745107) (lf 119856096297012) (lf 8855464086054305038408)) (node (lf 1369121227842879504) (lf 53332690018385) (lf 1026943867054456843) (lf 882780300735184904))) (node (node (node (lf 112159850864778) (lf 104463939911706) (lf 112159850864778) (lf 112159850864778)) (lf 125908377215173) (lf 1144046262788145326) (lf 1008918473160097844)) (node (lf 10805764233) (lf 114362968260804) (lf 3211543) (lf 1008906380142968886)) (node (lf 1368103) (lf 14295908500) (lf 981884783653765174) (lf 8412697198885266473044)) (node (lf 12282388643) (lf 15772459235) (lf 116553870114860) (lf 693631314334793740))))) (node (node (node (node (node (lf 286725) (lf 7305658327697637818380) (lf 286725) (lf 286725)) (lf 3557179412) (lf 1053967672365564066) (lf 8053489708)) (node (node (lf 1187979) (lf 130852219371546) (lf 1187979) (lf 1187979)) (lf 125908377182341) (lf 62129789796400) (lf 981901273039798324)) (node (lf 10738647176) (lf 1695823) (lf 3178785) (lf 1080963974181027894)) (node (lf 11879637157) (lf 14966907031) (lf 100064887242806) (lf 1008922872817385556))) (node (node (node (lf 2483101701) (lf 7453340366678639755276) (lf 2483101701) (lf 2483101701)) (lf 34088820293658) (lf 531485236149370950) (lf 109959216431148)) (node (node (lf 5435957257) (lf 111061815083046) (lf 5435957257) (lf 5435957257)) (lf 57729259987013) (lf 2023635) (lf 123153356161076)) (node (lf 2214846491) (lf 1712209) (lf 3277145) (lf 1080989262411497530)) (node (lf 95668988559498) (lf 51683154083914) (lf 1053952273296474184) (lf 1144034160576233562))) (node (node (node (lf 1122439) (lf 111060607123476) (lf 1122439) (lf 1122439)) (lf 12819243169) (lf 60480320978986) (lf 1080992560946429996)) (node (node (lf 10134659219) (lf 114362497499206) (lf 10134659219) (lf 10134659219)) (lf 936859236700815496) (lf 66528373178456) (lf 7527172402059630149686)) (node (lf 1318945) (lf 132505178546321) (lf 123154631229484) (lf 9371900862525073948744)) (node (lf 4228243495) (lf 15101321423) (lf 116556286296075) (lf 84671522357256))) (node (node (node (lf 352267) (lf 6272631660065350516762) (lf 352267) (lf 352267)) (lf 55530505183301) (lf 140203907735787) (lf 918844280247222324)) (node (lf 1237015) (lf 8634004080183119200394) (lf 3252619) (lf 8855392018564662329398)) (node (lf 12013887651) (lf 1728707) (lf 131948911951883) (lf 9372026963314640552008)) (node (lf 1974449) (lf 53332622835744) (lf 1080989264223535204) (lf 7010429357724455305228)))) (node (node (node (node (lf 1204357) (lf 93467883945996) (lf 1204357) (lf 1204357)) (lf 34638307581975) (lf 57181383442468) (lf 981884780365135916)) (node (node (lf 1302667) (lf 93469226123296) (lf 1302667) (lf 1302667)) (lf 8412670170696942895236) (lf 16175186096) (lf 1080980466318344244)) (node (lf 6107389979) (lf 6375989323) (lf 3309863) (lf 981894675969933370)) (node (lf 96768164659336) (lf 135254830104726) (lf 128652189450298) (lf 8855491114249139077204))) (node (node (node (lf 10000343173) (lf 891789699013197836) (lf 10000343173) (lf 10000343173)) (lf 34638576148511) (lf 8121032805) (lf 981901273039798316)) (node (node (lf 10805715085) (lf 11409358890) (lf 10805715085) (lf 10805715085)) (lf 44535120453641) (lf 1728691) (lf 125352379449396)) (node (lf 6375596059) (lf 62128917192777) (lf 3252619) (lf 139646433427514)) (node (lf 26941055131685) (lf 122610245066955) (lf 981896878281670732) (lf 9371972933313251541088))) (node (node (node (lf 1122313) (lf 6051225692985136201750) (lf 1122313) (lf 1122313)) (lf 5033730115) (lf 130857656139978) (lf 900819985864507444)) (node (node (lf 10403111059) (lf 13556842570) (lf 10403111059) (lf 10403111059)) (lf 50032947060803) (lf 2089087) (lf 8412616117599299239990)) (node (lf 1319057) (lf 8855446076609906966672) (lf 9329115180) (lf 8855419050058031251528)) (node (lf 11745452199) (lf 17114587355) (lf 1026940568519524363) (lf 8781415865796572561416))) (node (node (node (lf 1400971) (lf 738675007189975066) (lf 1400971) (lf 1400971)) (lf 97926090784102505085681668) (lf 140203907735727) (lf 1026930672914726964)) (node (lf 12282159251) (lf 42336231399437) (lf 3227913) (lf 8412697182392592056374)) (node (lf 29140078338083) (lf 48933972254741) (lf 9329115188) (lf 981896877006602316)) (node (lf 3691421747) (lf 123709957996704) (lf 1144039659006836836) (lf 6051225687487578062860)))) (node (node (node (node (lf 1335435) (lf 765688909446594572) (lf 1335435) (lf 1335435)) (lf 855784546461073558) (lf 15369781444) (lf 109955995090988)) (node (node (lf 1695903) (lf 7674755349754201849888) (lf 1695903) (lf 1695903)) (lf 4899528771) (lf 974947) (lf 1026940568519524404)) (node (lf 2214813717) (lf 14966989007) (lf 3178801) (lf 1080973869248479290)) (node (lf 11812520072) (lf 53332287332425) (lf 9329115194) (lf 1144030862041350228))) (node (node (node (lf 13221601413) (lf 84672327663636) (lf 13221601413) (lf 13221601413)) (lf 17114325175) (lf 8121032777) (lf 1144030862041055276)) (node (node (lf 14026940553) (lf 8781559999676346351658) (lf 14026940553) (lf 14026940553)) (lf 57729796874309) (lf 8121147447) (lf 1144042956669141044)) (node (lf 12819112095) (lf 132506252353743) (lf 116557561364487) (lf 8412634141893413404744)) (node (lf 26391299309604) (lf 120410617757850) (lf 112158239719435) (lf 1080989262948466788))) (node (node (node (lf 1188989885118226438) (lf 93468555034646) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 14161584323) (lf 1071985919098699946) (lf 100063611633716)) (node (node (lf 3556941843) (lf 891820485338775620) (lf 3556941843) (lf 3556941843)) (lf 99740291179273090748661770) (lf 140203773386943) (lf 9371846809433940754486)) (node (lf 2886000675) (lf 6107586627) (lf 3892740107) (lf 8855446071655795523656)) (node (lf 16040452263) (lf 17114587295) (lf 119854821228555) (lf 9127657480))) (node (node (node (lf 5167751181) (lf 765696604954247194) (lf 5167751181) (lf 5167751181)) (lf 125908377182403) (lf 1144046262788374702) (lf 1144024264971190324)) (node (lf 12282159251) (lf 43985633050636) (lf 3211535) (lf 9371927874227233570870)) (node (lf 15369281699) (lf 48384216432660) (lf 900819990360948790) (lf 9371972922318135263308)) (node (lf 3959873587) (lf 827491) (lf 131950724448368) (lf 7010456379322219577356)))) (node (node (node (node (lf 1597603) (lf 9395961868) (lf 1597603) (lf 1597603)) (lf 9076653868811560468630) (lf 7449944135) (lf 981894675969933356)) (node (node (lf 2214731789) (lf 111061680865316) (lf 2214731789) (lf 2214731789)) (lf 13893181639) (lf 811059) (lf 1144034160575987764)) (node (lf 2147696660) (lf 16040714443) (lf 3195211) (lf 116556286296122)) (node (lf 58827831877675) (lf 1549291054346960968) (lf 954873081494143048) (lf 1026940569861783642))) (node (node (node (lf 73735) (lf 7010483405318030360596) (lf 73735) (lf 73735)) (lf 140200551833759) (lf 1925227) (lf 1026943867054456876)) (node (node (lf 7674638256168252833928) (lf 12751405118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 57729796874249) (lf 2089207) (lf 900819985864540214)) (node (lf 14966579355) (lf 132506252353741) (lf 109955994976263) (lf 8412670170690432434248)) (node (lf 1433647) (lf 69825498701915) (lf 1026937272601968724) (lf 1144042956669255786))) (node (node (node (lf 1646729) (lf 7010483408616565243930) (lf 1646729) (lf 1646729)) (lf 1613893) (lf 62129856929839) (lf 123151745237044)) (node (node (lf 5704687637) (lf 936859780147445834) (lf 5704687637) (lf 5704687637)) (lf 129206375243971) (lf 1148553160883421374) (lf 8855355989767643299894)) (node (lf 15235063971) (lf 14698586323) (lf 123154631229492) (lf 1026930674257133640)) (node (lf 1450159) (lf 53332690018337) (lf 1026943869671735392) (lf 7674737322161552801800))) (node (node (node (lf 112159649513604) (lf 108861986488346) (lf 112159649513604) (lf 112159649513604)) (lf 117111478853765) (lf 1144045712696787118) (lf 1053954470104891444)) (node (lf 10805747849) (lf 936861435992506508) (lf 3227927) (lf 8855464076158700388406)) (node (lf 10846928735012479320070) (lf 117112082825364) (lf 1008906381418037302) (lf 8855419056655101018196)) (node (lf 12282388627) (lf 15369789635) (lf 119852807651372) (lf 7010483400919983849484))))) (node (node (node (node (node (lf 286739) (lf 7453232280287582666764) (lf 286739) (lf 286739)) (lf 29140413874196) (lf 1876069) (lf 139646432870444)) (node (node (lf 1302673) (lf 855768597501820954) (lf 1302673) (lf 1302673)) (lf 8412670172896167502018) (lf 62129386946608) (lf 1008922871206674484)) (node (lf 10738630792) (lf 5436465227) (lf 3244321) (lf 9372026953419035902006)) (node (lf 11208532105) (lf 16577716375) (lf 109960491499578) (lf 8855464092651374805076))) (node (node (node (lf 4630585349) (lf 855760900920426508) (lf 4630585349) (lf 4630585349)) (lf 32438948806682) (lf 531485236149370918) (lf 1144024264971190316)) (node (node (lf 3288604689) (lf 8781442906086034505770) (lf 3288604689) (lf 3288604689)) (lf 40136939708425) (lf 2023603) (lf 1144037459110920244)) (node (lf 2214846487) (lf 53331750395977) (lf 3318163) (lf 125352379449402)) (node (lf 1053937981793255562) (lf 51683154083866) (lf 1080973871060746312) (lf 8634103170363527299168))) (node (node (node (lf 1237127) (lf 9932832788) (lf 1237127) (lf 1237127)) (lf 1450145) (lf 58830449360938) (lf 128650914381868)) (node (node (lf 10403094675) (lf 13288407110) (lf 10403094675) (lf 10403094675)) (lf 114362699792520) (lf 8121139304) (lf 7822320307239519846454)) (node (lf 1297089471455674384) (lf 132506252353681) (lf 131950724382764) (lf 8265123239698251857992)) (node (lf 11879702699) (lf 17114603743) (lf 116557561659476) (lf 693629115311538184))) (node (node (node (lf 614411) (lf 6493992588950267789338) (lf 614411) (lf 614411)) (lf 55531042054213) (lf 132507192090831) (lf 954873077803057204)) (node (lf 10256632915856606773254) (lf 8634058124478226456714) (lf 3260675) (lf 954863184614424630)) (node (lf 15235113123) (lf 1728659) (lf 131950724382772) (lf 1144024264971583560)) (node (lf 16174686353) (lf 53332220182560) (lf 125352379449355) (lf 5682272791614206427148)))) (node (node (node (node (lf 1335429) (lf 7305676342096147333132) (lf 1335429) (lf 1335429)) (lf 531458844581576726) (lf 55531914428452) (lf 1026920777309929516)) (node (node (lf 1433739) (lf 104464342564896) (lf 1433739) (lf 1433739)) (lf 8412670172895966150788) (lf 132507124760752) (lf 116556286296116)) (node (lf 85232590957989897410068490) (lf 7449731147) (lf 3162411) (lf 1008916274136809530)) (node (lf 11812520100) (lf 135254024700054) (lf 131948912001035) (lf 1053958869091172436))) (node (node (node (lf 13221568645) (lf 8781541968785162420236) (lf 13221568645) (lf 13221568645)) (lf 69823216705591) (lf 7047258185) (lf 1008922871206674476)) (node (node (lf 11879456909) (lf 8781505956480817807402) (lf 11879456909) (lf 11879456909)) (lf 57730333745223) (lf 135255098540210) (lf 1144039658134208564)) (node (lf 6375596055) (lf 123709085573325) (lf 3187075) (lf 7822338331533634011208)) (node (lf 26941055131661) (lf 122060489244874) (lf 1026932874555457612) (lf 1053965466160939104))) (node (node (node (lf 1188959098322862084) (lf 6272586621870053474326) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 5033746499) (lf 130857656139946) (lf 981884780365135924)) (node (node (lf 12013756563) (lf 13959495760) (lf 12013756563) (lf 12013756563)) (lf 58829040083011) (lf 69826908110942) (lf 8633977046484216512566)) (node (lf 1843361) (lf 8855446076609906933904) (lf 139647305891884) (lf 981894677983346760)) (node (lf 12819226795) (lf 140202699612367) (lf 1026940571136852058) (lf 108860778528776))) (node (node (node (lf 1663115) (lf 738675008263716890) (lf 1663115) (lf 1663115)) (lf 117111478853827) (lf 140203773485263) (lf 1053952271081603124)) (node (lf 1237139) (lf 43985633099844) (lf 3260681) (lf 8634058111277509328950)) (node (lf 55528357404707) (lf 48384216547396) (lf 139646432870411) (lf 1008918474770874444)) (node (lf 3959857203) (lf 123709957996704) (lf 1080992562758418538) (lf 6125012663782550487052)))) (node (node (node (node (lf 1597579) (lf 8781415867995595816972) (lf 1597579) (lf 1597579)) (lf 1107989974220161174) (lf 15369781412) (lf 131948912001068)) (node (node (lf 1695919) (lf 909815091565248544) (lf 1695919) (lf 1695919)) (lf 5302198343) (lf 974931) (lf 1053962166686400564)) (node (lf 2214813709) (lf 16040730831) (lf 3350935) (lf 109959216431162)) (node (lf 11812503688) (lf 66526963769429) (lf 139646432919563) (lf 8412724223781565628506))) (node (node (node (lf 11074183301) (lf 7010456383720266088468) (lf 11074183301) (lf 11074183301)) (lf 17114325167) (lf 66528037642341) (lf 1080983764853276716)) (node (node (lf 11879587985) (lf 111062486171696) (lf 11879587985) (lf 11879587985)) (lf 44535120437257) (lf 1040503) (lf 131949449314356)) (node (lf 14966595743) (lf 123709085556937) (lf 9328558124) (lf 8633995070778330677320)) (node (lf 26391299309580) (lf 999919527894007962) (lf 112159515148364) (lf 9372026978707803340900))) (node (node (node (lf 1187977) (lf 10067181590) (lf 1187977) (lf 1187977)) (lf 13624729795) (lf 1957999) (lf 1144014369366392884)) (node (node (lf 5704425491) (lf 936856481612562500) (lf 5704425491) (lf 5704425491)) (lf 113813212455107) (lf 140204243271902) (lf 7822338321638029361206)) (node (lf 11208532131) (lf 6107586579) (lf 9328607284) (lf 1008916275747618888)) (node (lf 16040583343) (lf 9371954918371161129118) (lf 119856096542810) (lf 7305793433487435923464))) (node (node (node (lf 79174300680324) (lf 96767358402586) (lf 79174300680324) (lf 79174300680324)) (lf 117111747322053) (lf 1080995317913600174) (lf 954875276826345524)) (node (lf 10805764245) (lf 114912724082885) (lf 3244303) (lf 8412724203990356328502)) (node (lf 15369281669) (lf 117112149942421) (lf 918834388870463542) (lf 1053954471044661324)) (node (lf 3959840803) (lf 7181475939) (lf 139647305891960) (lf 7231817308207136849932)))) (node (node (node (node (lf 7158066364012550996100) (lf 9396092940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638576050203) (lf 7449944103) (lf 1008916274136809516)) (node (node (lf 3288473613) (lf 7453367401470543560740) (lf 3288473613) (lf 3288473613)) (lf 927851487757353094) (lf 679987) (lf 1026943867054456884)) (node (lf 2147696652) (lf 14966972615) (lf 3342667) (lf 119854821228602)) (node (lf 58827831861283) (lf 1794139) (lf 981894679258415176) (lf 9371972930014716657754))) (node (node (node (lf 188423) (lf 7231844334202947633172) (lf 188423) (lf 188423)) (lf 1144019320927797406) (lf 61030076604459) (lf 123153356161068)) (node (node (lf 1543675923) (lf 12751536190) (lf 1543675923) (lf 1543675923)) (lf 114912455614661) (lf 17114783927) (lf 1008906378532044854)) (node (lf 12819095703) (lf 123709085556881) (lf 109960491499564) (lf 8634031099575349706824)) (node (lf 3288719403) (lf 15101321435) (lf 1053958870366240852) (lf 1144046255204139120))) (node (node (node (lf 1138699) (lf 7231844337501482516506) (lf 1138699) (lf 1138699)) (lf 46734412128323) (lf 8523751535) (lf 125351036928052)) (node (node (lf 14295408787) (lf 999910174259609674) (lf 14295408787) (lf 14295408787)) (lf 129207314784459) (lf 3162371) (lf 8043735279319965663286)) (node (lf 11476983971) (lf 14295916739) (lf 125353654517812) (lf 9371972920119112007752)) (node (lf 16174686383) (lf 53332689952801) (lf 1053965467436007520) (lf 891787499989942280))) (node (node (node (lf 139275) (lf 111061009776666) (lf 139275) (lf 139275)) (lf 125907571875973) (lf 1974385) (lf 1080976068271767604)) (node (lf 87970997764232) (lf 114362968260748) (lf 3277079) (lf 1026920778652483638)) (node (lf 12282290339) (lf 117112082825364) (lf 1026920777309929483) (lf 981901275053113428)) (node (lf 100067571941522) (lf 15369789603) (lf 123151745187884) (lf 7231844329804901122060))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 747674510937079820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3557064724) (lf 57731139018789) (lf 900819985864507436)) (node (node (lf 1433745) (lf 7674755346455666966554) (lf 1433745) (lf 1433745)) (lf 7822338331541218279556) (lf 132507191877809) (lf 1026937269984591924)) (node (lf 1269787) (lf 6376005711) (lf 3162407) (lf 918844280247222330)) (node (lf 11879637129) (lf 135254830104774) (lf 116557561364538) (lf 1026937271326900308))) (node (node (node (lf 4630814725) (lf 7453367388276404027404) (lf 4630814725) (lf 4630814725)) (lf 1564735) (lf 531485235746488358) (lf 1080976068271767596)) (node (node (lf 5436219409) (lf 111062083518506) (lf 5436219409) (lf 5436219409)) (lf 48933703852103) (lf 1859795) (lf 1053967664244621364)) (node (lf 2080595991) (lf 62127843418185) (lf 3285391) (lf 128650914381882)) (node (lf 128654538793098) (lf 51683154018330) (lf 109960491892808) (lf 8855464099248444571744))) (node (node (node (lf 1368199) (lf 7453340371076686266388) (lf 1368199) (lf 1368199)) (lf 12752126112) (lf 131407411962059) (lf 131949449314348)) (node (node (lf 12013707411) (lf 114362765934666) (lf 12013707411) (lf 12013707411)) (lf 114362699776136) (lf 8121139288) (lf 8043681236124437119030)) (node (lf 1319071) (lf 8265082710607389065360) (lf 8053424135) (lf 8412697192288196706376)) (node (lf 11879702695) (lf 15101321375) (lf 1144030862913814612) (lf 693629116385280008))) (node (node (node (lf 1155211) (lf 90170288537626) (lf 1155211) (lf 1155211)) (lf 55531042086981) (lf 132507192090799) (lf 981894675969933364)) (node (lf 1252017190627065862) (lf 8634058124478159274122) (lf 3326211) (lf 9371900852629469298742)) (node (lf 8338730055520019054755) (lf 1744981) (lf 8053489671) (lf 8855392030659290234956)) (node (lf 16174686353) (lf 15101313232) (lf 125353654681700) (lf 82472767504396)))) (node (node (node (node (lf 1597573) (lf 7453250294686092181516) (lf 1597573) (lf 1597573)) (lf 531454995955236886) (lf 57181383196708) (lf 1080963973643681836)) (node (node (lf 1695883) (lf 111061412429856) (lf 1695883) (lf 1695883)) (lf 8412670172896167501956) (lf 132507124760752) (lf 1144030862041055284)) (node (lf 86871821664394) (lf 14027448523) (lf 3195179) (lf 1026930672914726970)) (node (lf 96768164659336) (lf 135254830006422) (lf 131950724382778) (lf 1080980466855444564))) (node (node (node (lf 10000375941) (lf 909804097522712588) (lf 10000375941) (lf 10000375941)) (lf 12819292335) (lf 8121098345) (lf 1080980466318344236)) (node (node (lf 14026940557) (lf 8781541985277836836906) (lf 14026940557) (lf 14026940557)) (lf 48933166964745) (lf 8523817079) (lf 1080992560946430004)) (node (lf 6375858207) (lf 132505178595533) (lf 3219847) (lf 8043699260418551283784)) (node (lf 24741897609229) (lf 122060489244826) (lf 1053954472319729740) (lf 1080987063925211232))) (node (node (node (lf 9740205138888510980100) (lf 84672461881366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 13356277955) (lf 130857655943338) (lf 1026920777309929524)) (node (node (lf 7748434236364146507923) (lf 852056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 58829979623499) (lf 69826908110910) (lf 8855337975369133785142)) (node (lf 15100813457) (lf 1728595) (lf 100059182432267) (lf 8412724213885960978504)) (node (lf 16040452267) (lf 140202699612319) (lf 1053962168901124186) (lf 111059801817096))) (node (node (node (lf 3020038157) (lf 91269800181786) (lf 3020038157) (lf 3020038157)) (lf 125907571876035) (lf 140203773485231) (lf 1080973869248479284)) (node (lf 1302679) (lf 43985633099788) (lf 3293449) (lf 8855419040162426601526)) (node (lf 55528894341157) (lf 48384216547348) (lf 100059450884107) (lf 8855464088253328293964)) (node (lf 3557187619) (lf 15101198496) (lf 128652189565034) (lf 6272586616372495335436)))) (node (node (node (node (lf 1335443) (lf 104463000387596) (lf 1335443) (lf 1335443)) (lf 1107986125593821334) (lf 125909249589412) (lf 8053538860)) (node (node (lf 7600842271574581133446) (lf 8191264183819008819232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12027628456416746422278) (lf 974899) (lf 1080983764853276724)) (node (lf 1812111373) (lf 13893198023) (lf 3178821) (lf 112158239719482)) (node (lf 1400875) (lf 66526426865737) (lf 918844280247222279) (lf 1008926171352268890))) (node (node (node (lf 13221666949) (lf 7231817312605183361044) (lf 13221666949) (lf 13221666949)) (lf 17114325151) (lf 62129454227529) (lf 119854821228588)) (node (node (lf 14027071633) (lf 11812012080) (lf 14027071633) (lf 14027071633)) (lf 57729259970569) (lf 8523800631) (lf 1144046255204073524)) (node (lf 10671579287) (lf 132505178579145) (lf 100064886702124) (lf 918844283200045128)) (node (lf 24741830492172) (lf 1826911) (lf 981901276328181844) (lf 1144039658134372452))) (node (node (node (lf 13490069641) (lf 7453340372176197894166) (lf 13490069641) (lf 13490069641)) (lf 14161633475) (lf 7584211051) (lf 109955995090996)) (node (node (lf 3556941829) (lf 936857581124190278) (lf 3556941829) (lf 3556941829)) (lf 120410416455883) (lf 140204243271870) (lf 8043699250522946633782)) (node (lf 11476967587) (lf 12470404363979179180050) (lf 112159514787892) (lf 8634103157169387765832)) (node (lf 1450033) (lf 1843297) (lf 1144034161448697946) (lf 7674728314962298044424))) (node (node (node (lf 918813498284261508) (lf 792718202718519322) (lf 918813498284261508) (lf 918813498284261508)) (lf 125907840344261) (lf 9372026984762365821102) (lf 981896874993221684)) (node (lf 10134659209) (lf 114912724033677) (lf 3162391) (lf 8855446061760190873654)) (node (lf 125355399856260) (lf 14295908548) (lf 954863185889493046) (lf 1080976068808933452)) (node (lf 3959840787) (lf 876643) (lf 109955995041836) (lf 7674539165976971395084)))) (node (node (node (node (lf 872488965) (lf 130851279847436) (lf 872488965) (lf 872488965)) (lf 32439015923739) (lf 7047012391) (lf 1026930672914726956)) (node (node (lf 2214731785) (lf 7453376408669798318116) (lf 2214731785) (lf 2214731785)) (lf 1646665) (lf 64877763379250) (lf 1053965465221333044)) (node (lf 1744994316) (lf 16040714439) (lf 3277139) (lf 1026943867054456890)) (node (lf 90068884478223274941366282) (lf 52232909840411) (lf 1008916277022687304) (lf 1053962167626055770))) (node (node (node (lf 319495) (lf 765693306419363860) (lf 319495) (lf 319495)) (lf 1564849) (lf 58830516477995) (lf 1080989262411497516)) (node (node (lf 1812111379) (lf 13154189380) (lf 1812111379) (lf 1812111379)) (lf 110514274869385) (lf 2023607) (lf 1026920777309962294)) (node (lf 14966579351) (lf 132505178579089) (lf 116557561364524) (lf 8855392028460266979400)) (node (lf 3154468903) (lf 123710025195727) (lf 1080980466318344199) (lf 7453115184498247565320))) (node (node (node (lf 106507) (lf 720660608680460314) (lf 106507) (lf 106507)) (lf 55531042021443) (lf 8523735147) (lf 131948912001076)) (node (lf 14295408773) (lf 129207314768067) (lf 3195139) (lf 8265096208204882935862)) (node (lf 12013854883) (lf 14295916691) (lf 128651921014836) (lf 1053952272021405768)) (node (lf 16174686383) (lf 53332287299617) (lf 123154631426144) (lf 936823496263729160))) (node (node (node (lf 385041) (lf 10335485978) (lf 385041) (lf 385041)) (lf 125908377247941) (lf 62129454063665) (lf 112158239719476)) (node (lf 10738647188) (lf 112713499443340) (lf 3293463) (lf 9371972910223507357750)) (node (lf 12282355879) (lf 14295793812) (lf 1053942377691824182) (lf 8412724220483030745172)) (node (lf 29140480991253) (lf 15772442819) (lf 128649974415404) (lf 7231862344203410636812))))))
set_option maxRecDepth 524288 in
private def p15750 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbba093c35107510206032830d0101032e17282e704a20c0205fc135016e24da014c02900ed028e1b083ac813f04dc065810e80ff12ec26b407d86c20ef41d64051818a04c4087404d812a0d22012c40112a9008e1e283e68003229c43e8001009a026440c80230002013404f8941111d008e000804d0046014404f802480a3000402680a300fa01fc45188c7108602fc01088b902a600fc10e81a10a2213ac270805104920a7c14988c102130c44024404d90fa000402683530f9e03ec084412386b20dda026c35305720134084c8190136223a026c8c91031001623484d48003229c0118001000a21f2012c243111d0016002824312a50016121888f129e02b44924001800221f2001c4bb078a1362000c89b114606fc0a980230002038c0018129000a208c00f804d09d224e408481a0800b04a409181bf02a625044238021024e0132001c0231146226c00081bf02a6000c00281a1043a208c08b884701ea04544484005837e018c01f85110a1e13ac279804d000a0c0c012801f053e0a5441381ab1051000e01188a31136000c45c412789d213d449c850b034212e410f820c800706fc0a98063007e08740d085110a1e24cc27584f3000601340028303004a0a7c14a889d0356227a000c1bf02a6000442b821d034214442758003009a214400f87e8800306fc0938001041622e23f4c9330fd1226e44d887c920311b426a489b8f9e226c464895091f70fe420948c9822e03ec42148b588c6113a44dc9311031049e094812710ad048e0948123112114be1f9840c814b0504052452d86b22462295c465012d008e45a8023114d02960ea88fa80770fe4228402390fa00ec08a8022807721f440c802312621f3c091894f014a249405788c700762322294c829083e20ba293c90109c914961888346837b07b4110417b80360a22050c1f30445027622883f9080205da011c023013a02844518153037a20640d6801f02f5008e44780230139084e0ac817683b30c7c0d5c24f0091008e109889b014206f40d58022813b0764292809d1031149644782130319148e25d84d483b3228c1a98819035a054c03181d889fb0cdc248435392621f3a0cfc50b09fa14220a8c0af05ee01da011c151004605ee0cf817b00990b4e25d83c509a9086605b8346842700c405540538426129410c403b8076014a0ecc1bd03b109ae1a9826a817b049405e405180760142027c03b009d067e031819e821b0184086429780ca0b4a020c041052d039e01e80e681d300f4074451586520bb20d0c0630341138629584e0810314b404043578a2a0d5a290c5250a51139e29384e68a3f149c29144df8a5e137a1abc52106ad139e28f8356800f139c00344e589ca001a270c4e1000d137e26f80068a1700fc2854509818200f428444dd80d61372474c06b12050b8603682e080f7019c03d42e380da0b8a0c0c0470301068e03581a2834b01ac0d241a780d6069a3e0c06b11d106a603581a880ef019c03b407980ce01e2087c069021d07660ec819e8f7f12e424f42b98f82045c3df405387be0ae4029495587fe0072055c0ab00eb019c03a49539032254608a888e929f044c421404d807601324a6c3d50a3b0d841d940e58a2a147205ec0bd01c9033e07580ce91d701ac475494b8742127a49bc313012d24a60ed80968a370d04248450b837e24a227bc52f0a350b9603682e485cf01b417344f1808e071c04b44ef86761242029c053126e05120bdc4eb0a2102062788080800700ec00140058076014a001c0230099000601d80010a4a142c0bd8005000613da000c03b09de13fc0004949839211ea28cc5150a3113ce27980809267019c05689328a1b05341f7429d83da080a0ecc50d053a07624a3c33b091d251621584c4928707cc1168222928302ac492493f83da088a49ec315012d24c60548930927707b410049398a5a143249bc50509d714ac2754935812608f2499c03100e9143e297850e9263019c01480748003013400080e4925f01b4187809689f714ac27d492580ce2492271c03d09c5249e040892709d1142609380e48a0f074410b44f58a5a141a088c0690221138e060808109ea138c27d80e689fb13f4293850889ef039402684f70a5a13a2495c06b125523fe03688fe925b0fd4220492b839a069a494c15302f5144e0ec80810a26249e29684f0924b00bc03a4923810a021c11e4921896a133a48fc4af0989247625f80f103f2085248dc4390985246613a8376922f057c0b084ac922b0154081491381e2085a488c4b10866130a487c10b0235243625784d09217056400e490986a20e92483c4b709a124160688202858b016c1624517867e123a201c4030959077e0f381df012d100e00b8019080513760e681a286ab09fc17c426b86a20d5413580070a2e14b426e490382ae068a47ac25511e90a76296851282b7056c1c6404980920a72480c52709f9056e09a84bb07a902460478091003905660ac815b09590e261c48049062e0a7247fc31905cd23f62448491039223ee190809691f31284253838a91ef072423c48f580da0c5c170438f871e128c1c448f391e20e22477c06d04a223ba478c31100920af4127829c91df0bd418782e091db0b3c1d148eb839e069a474c15d0345239e25984c691cb0d741af801c91c7131c470c4970401237e193832b0ed9) (q (ReplayFast.packedGroup 6 0x1ac01d8067002a002442543a1845a22b2115c1f300ce01a41d085af0b9e08aa1d0c4b3011a01b4033806b002601a401d845107e20604000845300e6127c3f883a10b6e17442e6843509c7099c20444538b52127c1a885aa860b05bc49d422983c6124204cc537004214f404c85770fee15e408583590452019c03580690ff221cc0d681af10ee21ac1228189020508a61cc8573123215d4039811f023a03440a180fe813314f41eb8537004207cc114830511ce114c4b0810b0132155a229c06d00d21fec1f1c3610b8e22ec1da4305804214dc29e8305045207cc259808d011601b403583e30446042c229823d06b212ec1c584d3089d114e3fb83d7011e022c036806b06b2138c1ea85d711f2133c22a845287c71fdc01085370a7a0c1411484b3044e0f8c085882506b2138e25d838d09ae0a4422a84630ba210d41f9842287c7008429b853d04520266113853703e608942028021011a019c004801300d206040bb8098860b08a40f984b307ae0c143fb83e30b9e088c42f83990a7d0f8e0f9819b07ea08841128443044e042c22a807f10490c1603680690b7a066c1fa8225093e042c1a783b30b6d08a625983d700da019c02e806b00d2131c1cc82290a7e00ec2dd85a10fee0d642e68919021616b4115c0730fe108a60f9819b044221c4429880b114e08ac114806f022a138c182830b07c514fe033806912be168c3fb83590b9e24643f687f08a7b0e5429e80db062114f61ca88e70aa114de29b853d096614fc2a0854310b2042c2dc4541872a131a29ec53700421fdc2a0810b03e612cc4a182230a9a089c263853d0006150a29ec3d70a7a016c413810301a2050c08d485983e6250c111854d044e000a425c2ff05fa0cd414547f383d6080a3f6c0730b5d02663f681af013221a23f6c7e50fda082c3f9484980da019c19d82fc90830fd4205483f80da01a41e083b090770e541884839859e11023fbc06d00d21fda40dc3f503360b3c22247eb80ce01ac03487eb10c606b443247f786b60eca04cc8610416212a010c08d0116223401087f7013208f43fd858312ce175204cc06700d2026443c80f510351fde44680210a3a1754085822700da019c035858303e608b42fa84bb0006135c22a88390be6152c112819b0bde1fdc01d85e705fa10a419184808fef17cc2ef808f0106019c03485b506961fda41cc58303e6118c2f7854b106b066c11247f7865201cc3fb453d8a860e6429e48338afe08b42f848258bae08b42bc481787ee20460cd84428b9f042c2e747fb80da01a43f1c36107960ed22dcc06d0a8201f42a1453580da01ac45a409980ce01a440b40218a3a22340718535013215e40f98021044e25aa299c14d11b9008628e8579104e14cc11685d7000617244b085b9004220e22dcc06700d608744088117107d14ce03385330b7205344b08849022e20922dcc7e31076045c3fd453380ce01a444288350fe6258408c814d10b502660458535104e22340468099029a0fa446e83b7047a14cc033806902160f7c2e3822d1082216a299c57707bf042c48440998a6a209c446806700d2216404c895d07bd026641385b903e6042c111802180d203e4413806d00ce0174113822d045208ac44a8395073214cc2e384bb09b20e0c3e1887d0fe220cc43d80210132013c184892690bf089c45448598a6a2164446483980ce01a442f883890b3042c033806910b21fc408c88328b7301a42dc855b0216036c419496b8966083242fc85f02321fe24b4c10b127d259e0f985578216088a29ac0d10a3a223429a857903e6080c2ac453581a2223429a810b0a6e15440f6811f040a06bc1124535911a042c008888d03e6034400480e106b20ddc101806900d621c403387f10012004c29a8073035e155c433827f02ed25961a682fc92c70eec1d2451d80da01a428e49618b6e0e542e4495f8b7a0e542ee495d8aee0e542bd48bb876e08b448648a980d601a443f88a9043a22ea4adc39511cd2566036806705f924161a8836e91bb0f141f4489788c6123a44ac06700d20f7a446c5930ae222542aa81eb120a019c03483df020a016c2c28397111922562c9806700d2053407a858907be0e54446c8270b0d210641a81190fe51f8e08981150fc5205e43c8817022e210240dc817022a22321efc84510fe045c40d4221833608820b1c16302ca12b21eec29305cd0f661ec88dd07ba22521ecc3d907be225a4abc0b512ab04d404b41c5838a23a24a9c42f086610ac3ac4951863e1352230c43d08c10a3e18b828e915b066c22c88ac929f0fcc20540c5818a043a4a0c277082524e61ad8376924b073c474428f84aa0122142c285001e0a3a481c251050d23260f58200918f0d6c1bc48c185ba01f245cc35b06f9228e22a84cc913f03c444ec4bf0721226e25f82149123078c245488f86b20dea42bc27906fd214602d8104908f0d041f74843876e1332414c4a7082a104c01c8253050d209e1ac837890470edc486481984fe105a3f4c4bf0f9f03c410a451187f2112a287c2dd0759142e1fd841289eb12fc078838a89d70ff400e44e980b60b1a1a9c4af098d0c461b78495098d0c0e249840885730ff41fd801c852b0d6c1d6429386c20eba124c34507d5090e2358096837f075423a41a181b6047a0a9c3f9082904de1e584d8826307b411241298652) (ReplayFast.packedGroup 6 0x1f5a176c2cf05d9258e1a8896291e705d420c46f98df20e4c36847eb81ea23ca334c6690ce21a8c1c9868c8cd319a43f583990cc919a633483970d09265e36f83970d912596033806d0106023c4b24995844e136243cc87905fd264e12882e28937126c1004991865201cc177498f82de0adc103498d84fe104a4c5c6f11313254c31b498788661312144c35b06ee231c1288037051126161fe81730829260e13f837692232444335498184b603441be497f8fe603441bc497d92b6193a4bdc4b1098d25e622f84b5099925de039812092eb0e5437a497382de21024b8c49d040913ae20c8415050213aa4b7c25b09d1110624c8440929312244a4849092db0e5c21983a089fb078c27e4441888212224b5c33b07d5259e3f986f492c30e5c473495f866e122225cc4b9128914be0b7852e88831154220495d829a0fa24a9c16f1191249e41d87aa92331154448490380e606da178c07305e101de018807691a707ac45348d1885614da45dc169083122de06d87f0915b0d4c359483b81b620ea454c8e70ca9229e0b48200913b21941714895861e0b8a3f8c7f106e122361ca8352862f095418b82e2911711544964885897612b243cc2e7061e0c02028c05107d121de068829c90eb07ac102487386c60072437c33b07cd0e3e078838e90db12cc262486b81b60a723ebc7d70889219612c886490d30e541cb875090cf02dc1a6486584a2104a431c4350905218621a84c88aef15dc262485f8636150c173485b87e610a4204485986a20dc23dfc3f303d61efa146c3510519214e1b284ac909b0d94079889c9097036c1b7483381b61fca412c0db0f1d208e0b482069043036c101480b81b6081a3fcc393072a1d6a0e5c0db06e505760ae81cb03491fc624e82028723027c1c847ed895e12cc32a47eb87260e5433847e58856168a2dcc36109e90a8e19185b882570ac4151410d825604323ecc429129d1f060e587c08faf12641d445f180c2018c09845e187ee11122eec16f036d175e1de83e68ba308cc1cf45cf815e01e22e4c4bb06c20f2c1c345c787960a4a2dec03501c116ee13382ca8b730aac15a45af8cd6036c39d40a992a61d6a014c0a9005116b61ad83ae8b5704ec06245a9872a130a239c3ff05b6112a0aac155030111c6238809508e5168e25884c48aff034444742b781a2209a15ac57f056a0adc46b42a385520a8a2c0c2a10fb115fe46882bb11a515ee0b782068aef125c10142a385461f5a2bac4a709420e322b9c4af099915c61a8836c8ab705bc207455787e610222aac4b508ba13322a8c2cf05dd02460488048863f0c7c024454d84a20b821cfc4bd09ad04361cf810c8a870d8c12c84ac8a7b0a0c01a8416867b053c19e83ea837f06fc16943e3904e237407a83e28a6f12c4261453186b2149e25f84ac89e70fd42044495892a0dba26fc4bd0466136222dc361075a0a3c1c843b18816124c26243a1895e130a185c3f90076249422542d1882a104c01c8902859701cc179428d87760e8a13ac45707ee1102115c26f04fa0072096c03300f501be0378593025a163c2b884b3041710bc262412d802602340c0812c835b016c0ca412d83c601bc2b8818d02d223242aa4071915620740d688b680df04b4038806f011e0234045806b0a96082c42485f3045617543fb883f0a7a08f42fa8477074217ba115c54b03e6042c11588350bdd08ae2a5806d00ce0024035801300d200ec2f382fd066a169c216856b02ee05bc436420b80da019c03580690b6a01cc105819b0bde00ec13a822b0ba909d62f385b5011a022c033801500121fdc41f85c5051a08f42fa8267045a2082105c06700d6202a096c06f00e207cc096820b0fee17542a585b500ce01a4039822b82161fc2105c7f70baa152c047808300da019c004806b0026082c2f7803b089e179c17f82fd04ea0d34243856b02ee042c0b787ea8417152c0cd87f70baa042c112412d80de01c40f985c5025a082c2f7822389720fdc24f420b80da01ac22883f10f7d066611384d6825b01b4034834f06a20ecc2ea411d83e603661168220817b0fcc24f409d894e0e4204cc06d00d20ec2038c58300df008403685370132082c2bd809d00de01f42bc406f8aee14c4033805d00d601a40858351024e0e94037857500e60b2c3f787e5023e04740cc80d901aa149c05e406f8616042c298806700ba01ac03488490b0214f42bf819b05a21fbc426822500de01c4096849b03ee07d422184df08b613ca04ec7f70af2042c04e41af835e047a04ec06d00ce0024035806910e21fc40cd81af0afe0274433420b804214dc04c822b0fee082c2e487f70ab20a74068814d01fd082e033806b00d2042c0f988710fe2213c0d681af10ea219c111820b030621ba1f1c359078a12ec1c5422b8a6e0264115819b03e6019c035822507c6202c08a814d11150f8e0f9819b044a042c110822d0bc21fec2e4422b8a6e0264036806b0456177401d85db060a156a115c53700da019c034822b0b7a14f42d480730fe2042c2db883f07c508ae29b806d00ce01a411585430b5e01cc3f885cf107e0ec42f888331045150e25984c7072e168c29fc14d066a0fba115c5370a7a08aa229c05b020508ae0f984b300da019c0358069089e114422a84a707e20ecc229822b00e61fc4231810b104a133c2eb453d80da))) (q (ReplayFast.packedGroup 6 0x169c1c9836c852308cc00140f983c6146a000c06900960054004801300220244148806d00d603e442485b50a961f2c21d887d0a6a17b422785e7013617d41f8851b08aa12d40eb8427037210340bc82eb00011f2e2a580690526175442485b50bde0b3c2c9819b0bc103e6034808f0526175404685f30852179c43e85ef08ea115c16985f5096a152c1fb856b0b2601b403581ed033620d44a588b2809703e42a585930096002400987cb03c606540bb887d112217bc22a88168f97152c2c985f30852179c43e85ef0f930fdc22b881082c7058c26b42b585620ad20d8c96504ee279a07cc8830a9621f42f7806b0b26066c3e488830f96152c43e85ef00de164c0cd808f011a019c03588a1030a03e423a85f308ae229440a81b1113103e62898415097a08cc254824701f20852450c8830f96152c43e85ef00de164c0cd808f011a2284448847b0466255e12388af81f2014a450c88310fa17bc047808d00d611d42f98457114222ba3e5c88310fa023c046806b03c617bc2c984750be6152c0cd84570f9622bc0c388a1883e2282444c8d30829063e0c0818e9107222444148dd885217ca444c5e7085a016c2d348838012004c2f384290be6078c0bb81948bdb01b403584508b1f15142f6819b0b1d0efe19b82fc876b0d841da43b3803600640fe410181ba03b40804081876602041d642d785ae0efc1d6487d80d601b401d487b8796148a42ec1f101a6080a422c8450d19213e215842f0d512116133867e907b0a6c1c6435786ae001a41bc00305a608de01188dd046a08dc23447fd84860b4a3fcc3d100091fd606d87828fcf1e1c3fc87a88f8b0e5c3e247c78e9e1fe439d47c587321dfa3e1c46b0915185607181008b5705a449d450583ba05fc0c94383870612221a1c3430921140e25b822d099d13ee22a89a687230e441da44ed876616ac1d6419988aa06621d8c16f0761137622a848082f700340bd4217842e00721c1c32112ad0d9e25d83d309b10bde4e78233073e091c0a5824285830d6425f80f107190ab61dd857284230d6427a41bb872a15c20d3c827006e0dda0b1c47108ea0c8426c414593da1362092c3e7016e0fa2089c125022e044c3fe41258fea046442e4115906e045441e409b8bce152c0b7856a809f058c0d1402982c6137200fc01f022a026c0148143104e0fa42d5804f0286040c1c1887a809f013c15782ad0f8d013e3e282b11111007e0a1882707d2026c01483d70b56045404d8845009e13b400f404f86ce147c1cd401f8f86007c02740e987e21142073c30f13250306300829d0c29020609d810e807b08441234029828600a405983ee8053050c1f48029013e16ac07f4029828600f41f7882701ee00a43f38115104e03dc01e884e80530bdc014403d828604941eb81450a0a140c27d80e901c60fbc07f83e906260b04021820913fa091c03785ab034e02940dd803d05ea22441a4403d807a039c060887d0102220a4fec2090626010c0ed806f078e025a01fc03d007e083a43fc3c1075d211608c8115108a16ac43f49fb81e2040a4fcc1d302a900e601c8176935b10d44d649f786320b824e8c71f045a1bd24e6c413139a0bd44e842d9869a0b6417f49cf828e08c4123451383c612442458415062a0fe423d81d303190c1e1b2838c814f029c1838512926f00e44e740a38796028a272c24b004e13920d3c0b30086050449b4041861209340204165834e068c0b2844a93eb0fe422649f388c6122a4f8c46308992356164844a854b0a9446a49ef8826261411543c987920faa234c0b71279090e234824292af07244ab49ed846e08d404b49eb87820faa434c05b01e204023c0c8690e7a0e643c049e98776241a4f3c06700da0bfa429c0f3071a27641c542179382214a04cc06900da022c4a6809881d703ac10b49e58956226a4f1c1d309150a0614088f293c30fec13984128df30a0c479416787fa05cc0be81f902cd060e0298183082a12a425082148d931b2437c4363897e0d8a348c6850ae21a424efc19b02610a4e1de8292891b271424649cf80da273a293c3610a4d27464e88152934302144d049dd82ae06a24e8c3f905a2275a4e7c25100391c664e7870d072e1c624e7c39513a1265e4e7860284af095c17046c9932e0e6436449db83aa11ea4ecc31d00911f363e6864893af0fe4288845102ae27320dbc19b036d0426084831f09191b2636286c9072a1b424e1c4911386122a4eac71b12761a324e9c1ed044127461cc8708939f19840cd86b08f9b1eec0cd872a85770aa415d87cc90a712fc42949cd88a2119c0d149cb8c3a0e5430c49c183f227020a8c03302a12726311863d072618c24e3c0ed01f92716043808908f5270e18a8346938307ec00e49bf897e0d940fd84ac937b03c402946f98df21b9247fc0c7019212b2229c3970d1d0b56078845281970bf406582d511fd26ee25784b30e0926de13389b69373191c0b786b4936f099439b49b587ee110a4d9c8e706a61bfa072c0e5052d222e167888a936310ac4a7499b876e266a4d7c1eb096e127a489c4bf122526b62638493081526ae0b787d893530edc26849a787ea110a4d2c29b08e9268e1c5838d063a0f524d0c093068d267e0e7807e85cb0c64172436386c612b24cec31905c5266e22a84d4933311642404287801a006c14347d7859e) (q (ReplayFast.packedGroup 6 0xa1c1ac8885047a209c07d824682fb00b415f817d049e02441b289d909e90eae1d5831904ad0d8e25f838d0aea12ac10bc363042d0dee154837a819303242de489987f2226201bc5bd006e105a452c345091d056e09c815a88030ffc20082a88a0f141c47c461d872e0e5430e48a18152233a3dec7bd08521eda423c8a511412036031805f10190f9e1a0884707060f9a459c055031520664c184a710310f6e1a8810b12120dbc1ed890e915b1fcc36043e583da0f9410148a78976093c18680488ff309dc47d47eb86b2209c16082a9049e0dda358c3590582084418e81ab06ed1a9e4e0801d080214c234fc3bb12191a2618d82e08cdb042c4a1465987860fa22e4c659072e195a2b9c019001e0382015c02b01c1141e4ec857486e30edc099408d811a270425f850706e108de11b84d88ac30d44425405180a2209a1f2c0d110d10dce43b88c685e721dc413411984c20c941c9837307ca0464179440382b6100c087409f86c20f2c2e384bb013e0e2a2afc9270f11014614983bd00a1116e1e585c70976116a223c46310f50c361e889508553037406f801c84b3096422341c1861a0702025c2a9009511ee05c847a8a8312ec3fc4235846a267a24bc03512150c5e2628493092e10244c08202824b1ac4092869f09620c5c2a08688862f0c5c358855f0ac210cc336842b0ae61a9a18bc5a30d610a561e585c9062e0a5234ac32b0902266c1f0467b897613641c38235134916c622e848088b7027c22d43cd83ce0d0a002c3cd000915ce42b827901ba037c15c8412824b0494358448984da0dda1d2c17f08e904ce08583a4824b257445381250b62247a073c93901ce0a52092c4890ae6157c2b0812507d2000c09987fc8ae71ac42b9866d091222b41cb86890bff209c1ac87eb06ed15ce1a083e7091312241de86948913122419d867b068219b42b9868904c217fc2b846b384b60b2a2b9c35906ee096c244833b0cf60c8c2b945ff89120d04336833b0cf60c8c35883970d120d641bb825b0ae70b2c2ff44898912115435883b7078a15cc35948a7878a1aca452c45d08be1ee2450c7bd08ae1eea23dc31508f52266228844b039e11e21c1c38309210e261ad8827077a01f412880e7071203d41f647eb87ce1fac1f4489383da0812271c3f309c516e61e585b891070f2c43cc3610a1d126e24d840a90e710dc21a8764902b27b41b38242851709dc20c4287802e006c14384eb0515203e23185d0861f0c3c17047ef82fa244a230c0c910e5014e23080528f87052c48a46af82fe08bc4de427b882623ec1fd887882030a6425f835904f60afc4e081011226245c00e447388c601fa054c0a9086610c421687b28353006c0d181a9039e11ca2fac329090117b623184d683bb07743e145cd93de261415c822b11e514ae233852a843b22f4455821d110116de036831912a916c621786ae8b1f07b40b789df0336177408b82048b0f0d644c1458188aa27d22a2c1eb114e054a29ac0af00e902a6054842b08521d82238c47108f20c6c228452587f2105a243c0b9090d14760e88180888f0c6c22383dc890f072449e447b890e0d32230c187048d110602180b1012d06960e7831b08920b8c00d81a481cf0bd407343d983ca12440598194877f0d641c543719382226a017c02f01c100de01b80e083830704230415b819a043a045c4670915012e1558580800301bc025800103c61244045839d011e0dc426f8233048e053407887e9095612a420988f102b50dc6000804b112221f4047808d08f50bae12d888e80970004004801303c605dc0ca805b009500061b8808b10fa000417483bf05d5000643e808b073a019c00a83bf0b6200042d2827710f100062198000836f01cc0db43bf885e0002025c001009610cc2d0408b877e002400880e101150efe00087f707b21fdc04580d10ab2208c3fb8001083209e41df412180e6036c090408b8a3a000404583d988561732045c51d0ab2209c04585b6877f10cc2ce408b81b6022a175c5450b1e0bac2d843718002012c21785e285d701b4033806b00d201cc40787ef059e042c2c54099866e0baa045c203093a07b410381690832096c1b88586809710ac000c04b0002022c1df85250b6a1fdc2ea85df00da11041db83bb0bea12ec1ac882701320e2c07a85ef059e0f6444983db11b11106045804b00020efc29285b50fee17542ef84410be620542f682cf0bea02642f74441888217bc29a85ed0be911063fb85d5059e110447648158a2a204612d81228f9709e409145ed80da01ac4bc85ef089e12d445145258106149415e8122877f2564025808f002a012415e89e68117022c04c83bf0bda256402587cb011e005402447cb89760264047808d066e11d426a45ed8bde16d429184550ff60fdc41c85d4877f022c04c85ef0b8a0edc3fd85d506a20efc47685b4877f00042e2808b009600543fd85d506a20efc0048013002202444af85f3085206c42f343bf8096023c00a87fb0baa02642f780090026004404883b7011a01b4033847511da0efc2da42eb80da019c13b82fa813321f429a88dd0bcd022e000808f011601b40348099129a0bac2f684a1071603c401042eb894e17b204cc04b00020bac047809885d717bc2e285d506a2177c2fa83bb05d5109e0cd89a685d701b403388ed0b6a0bf44f382bd04b6) (ReplayFast.packedGroup 6 0x419d886f07060e221e7c34509210df6234837c853710ac1e74147800203c402d86af0f8627ec0a3809705360e3c05f82c488b7137c19085d08817016c0a689fa846f0f1411b40eb83f603aa1f2c42f0f4d0f3e054842f079d085e12b8216879f1c8c1f286a886ff1e1441d86a8862f075c242429386520b2a08dc00500661d94368871505261d5408d80bd06fd046e019811b0da10a4e38a80050eca046c33680510e99007e413812301a2007a08dc741106619c205ec22d13d100ce05e811b00660a4c18b83cf014219b433389530c350f3e116874f0d3e02843a34317879e1c3a149c0bd023600cc14983170e1d0a4e11684b3135217fa019c11b017a102c149845b0fca00ca239c14d071100ce019894288b71c2441986568817239c05e411b817a00143ae867312a6189200fc11b003e047a1d3c14d048d02f636580bd0d750a4e3f287c68067041c149803287130cec1f7437f8e9a02861168907076e028408385ac839b23041c440278152247c00286d3004e21b20dbc45d0a0500ce0858746804f00143ae88730ec5008e23181cd0bd90016002875b0066008c38a86230936009c0db875f033609ae27d8890836f169c231817d03ce145a013c7150c461cdc0db875f004e116c3a64027873a00a2002c37f0066009c239880f09be001413583cb0cce163c3a4426b89be0f2c30d40058b0a0014385402786fe00cc2498473101e137c2e883b708aa042c099849d074e08940328027106a04940cec16f1361009e24c853b0c42067441c842b0aae09ac013840a88e7124c1bf84b9017b192c18286068053118c25d835908e6135401480bc89270dfc0198493101e1c44215865712e6184a249c37f0d760f3e32b89530c250dfe275870e800b12f426f8005079e077c17b43178cae263c3094137897604da0e6c1cd017900ce18b87610fca00ca18bc02300660c5c338871509360adc4494317804600cc21a84c5092612cc204831704b608cc2e8845510c6075c1bb837f048e03d44f24317886a0c5c32540338eb6168c01984eb8cd60bcc011431786b20c5a11bc23709a90136043804c89b70f4404b44a391d624ac26d449b893619c20c6c18d0882064224dc16f0c4505f62a0817c874707841d14497815a01e211dc85f05f5010e021823a86c7010c1b14237808608da10bc043042d0dee021837a8803010c200448f80861faa243c0430d4d11a602184968553010c15443e780860f9a046c04301190e0e02183828203010c0804461808616da213c04308c1108e021852a82fb010c0be43ed808624ba1d5c043126d0ea602184868573010c15c43a3808624a217bc04305ed0516021814486e3010c3fe4303808627b215fc04308d1090e0218242854b010c2e6425780862702115c04309d5087e021822a817f010c05f40a5808602920efc04303bd057e02188fc812f010c04b401d80860072055c04311c9008e22d80228083099c18185a88047010c020802301561c242cd873b0c3215040be833f03ce123c22a8463084e1cf2055c0430082008c055821f02be07dc2a082a5072a1d342d3810b02fa0cfc0f3848f08c6095c3af42a58086087c2a087450b3e05f4085833f03ce123c231875104af20d40f68668843f010c424883683ef1c6438a40ab83ee087c05588d104ad02ae055875a84af16bc482421f8e16158432b41f78e8e23443a641f582de126a011c0230e7e1cec3a08665086a0ec430c40238152008a019c70f086a1c4a011c02303ea00cc055c6710c4605bc15f88928067010401181f500661d2c1a880ab0d9e0dc426f40ab83ee010c2d28836806700cc33383b10c3500ce1a8821f0466137c2e883b708aa0e8c240848305920c8c0eb824705f20bf401980aa843f21b4303864b02de156c4d6836b112507de25985a90ea507d6389871503ea12cc35d823300061c6443041f5808616142d488370e19008e3ad875910da1b2c2e884b108aa16a4240874f0646008a0e6c1cd02ca095c01440bd916a0a944f8404187560fb4396872f0e0e1cdc1a887330b32165c1f9842b0962128c39a884109e602f42ba821f004e097c0fb81f508aa001c1d484230a320102251c7370e6612c421584630ae90fb61d584a3008613c427a859d0e721d3421584b10b521d142a0817d078a0d140a783ec89eb13c412284f50e7a14f42e886c503e601fc11382210c3114f6445873c89eb13d43af881b0c4513d621584e289e31d1c1228757059e0fdc222819b0c3d128e1d5870f0e2a1c2c384826709461c44167857109e224b2251c70b0e12118c2518570843f0fd42ba849f08aa087c4d344f188aa128e1698718875702a427a80a90a7a13c212bc4a304ae0eac480453d8152138c29e45758b520b4c398453d808602a42d0873b0eb612c42d488370e9d13d62d1873689e3168c3a0412d850614f41be407b80f604b4018852486eb1d044db875a804b010c01242bf81b61d02152c3ff13ed09162318890808f0f2c1c54045817213c2021c043008e01141228102808f011c02181928547078c054404b80961f7c15288d6809f112c22881cf009d012e151804b0fb90a1e0b4828a847723fc1ba8496830f12ec453838c830b08ec1b3417d902a27b403f41618f4a066c38f415f8c3a272207dc2bf005a093c0c2804302fa061c024808f012a024c0c0815f02c2)))) (q (q (ReplayFast.packedGroup 6 0x10bc15f803f006613c41c140e3885e00fc19182bf0066013c07182791272161c100860f0db61c040df86ee81c70afc4bd84c1007e039c01980fd0a5a12ec1ac81eb09f6080c0688163111e089c15e820d01c60e32125c0d1117100fe15f8033007e0cd4125829f085e0df214fc24b085e0a1e15f8135809e04d2125c033007e0cd42178109857e00cc0278109050e0de20dfc0730aa100fe21780e7057e00cc01f8331037d00fe15f804f007e0e3c328403f857e0c8c027810905da12cc0f5803f03d620cc42e87670c5e1e2c2e0807302d60b2c11182ef04960b3c27384e481fb013c21586fa81cf00cc07e852d01ce00cc07e828b057e0cd4027842f02d2042409286510d6e117c281865e8213232437b86e3072a042207ec03301ce1f2c07e420183d605d645d820081fb10bc019804f057e0d8c19180fd053e180433e807305de0b2403e8174853f0f5c4dd829f11ce07ac464803f1066217431785c10ece0e6c0b582cb00e6147c27282ee81fb173c191860f0ca21b8c36d870101fa01cc2b982ef112a0b3c03e86ee86c7173c27d836306d20e041c7c68b12b61a821c0c8330c5e1e443c5876700e6117c40f43698ca20bb637b883b0dc50bae0a6810481cf10bc073838106d1039e1b4804f057e26ec19182eb0c02049433e86a90d6e0b2c039840705de240c0ba843d1086039a175c2bf06d2013c4dd8323071e1fcc06888c705d60e7c4a986430c4e0bb431a439f873e1dba1c7c3230c1e1bec36d87010e0a05bc039890305de10f416784cd0dde0edc0734369857e0c8c0198369066a0de21b4c369071e180433e86a90b761a2a1c7c1eb11920e3c0b78407116e18ba1b4c04f0df6013c30783690b761b6a1cfc2cb0c7d0e3e4108784870710ac3544379857e10ac1bc43818a5a00ca0dfc1bf00050dfe370883b0c9d0df635083950d150de61bf87a686e30414061810286d3013c37184350dc10d8e18a847686bf02ac1bc848905510d7634e83950d0d027604e841286af0d9c121807e86871dfc37a88330d390cf63c483950f550b36180803109d90afe019804f056b016c0aac1e3032a064c4f18154856705a40ffc1e3035907de4d082be806707dc219842b0cd607fc01941f7856600cc0fb829992fe129c44441f7886607dc159804f0c0e261402784330d861b3401989e100020aa446384b905321b1a0fbc1f7056710ac2198033009e1d5c36581eb04460d3c4bf4299859e096c17841ff86fa27840008985094107de2c38032823b0b3c1668356806707dc219897b0066049414c85f70b920e0c0cd86630bc20b24167807d0ccd00ce01982bb03d6208415940338982013c0198383105207fc30c87090d8a1cf44ef811d056907fe40581690832105412d83f10fe20da40ff849e8577013c21786ce856b041c085874310fe1ce20fbc43312f6272c0fb8781033619a402786c903d6208421783f70e7e246422142b3885e1cfa158c493118d056e1e0815b09b10a6e02789bb098d0a561e385fe82570ad409587d505661f6a10cc2bb0fa20ac446142178552209a0a3c003078a0cf418140fd8c1e03f436d413591ce1942084c0db12e2212a07ec07301b61f82064c8e70de902fe05f8246818327d401d846d05c1013e09a80c901fa04240278219042e09e442b852d052a104c0688125028e0fc4222842f0182066c32f4219819204d40848359000206142a082390df2077c4f08985012e00741a184ea828f10bc0ba4109828e042407e82988213032407e8135000206142a0823903be0a6c10c809709220d0c19181091052096c4538669113e0edc1e583e10d210ae61c0821a81fb051c07e4283882226fa07ec0fd06b203241ae8283000209cc12b853109d60ae207ec13506ba03f41e288a7071d0866000854106e106ee1b284ea81fb03f41ae825b026a16e40dd40fd826a15040c280010472025c064829b10520d74453889f03be122c2698491043202cc07880fd07b21fa4068816903d208121aec0c90826106400083fb0a0a129c2754109897a00040c28541082623cc0ef84a907f60ae4245810901e621342698214847308e4235839e853310bc219866e84a70ddc20c835d06be14120bac67d024a0b3c34b404f897e00041fc815311f613d44c285050756094c027413581e212fc06480010a2e05d40b982170816016c4348103084e0d8c1c5883d053204d412b808d07aa149c05f8411058d085e064851702e605d40788001079e0d8c209824f042d06ee21784330e961d4c0dd873e8a2f051c07880c90a0f0f3c20a4505930a05d400e44a181561282196c32d07d513ee043809506951286154837886fb002c141849b13c2000420984a709420df227ac3f9137d1196232854c89e309e425c44ed80ea24cc24644eb897e214a25cc9e10002104c25383fd06f5126e0008419082a0a0c15c4271803a0ae4138841284571064138822a879f0fec283432f867e0cbc04b437186e2077c1e7429b83ba0004109c1850a82077c04b833f0921032624d80010192084c07882110f860292109c49b0536078c4e78247097214140e988ae81930a6c0f189cf093612fc07886af0922000418a82bf012e02cc1ec80fd006a032410944b98002124415f8246893b16b418c84928937224414d416582ca113a249c35b09d911a61ad84ac819713bc05680ca8707) (q (ReplayFast.packedGroup 6 0xb164c2815309ea275c1d588fa835323a40d442bd87f2273205fc23903c608cc26f80bf09210a864518510853727d4092429581b61e32144c0db0c61090e085869883f310b40fc420f88521ad20fcc32b0b61076e0188534837f090c3d783030ec106b647a830f05890646357823308b60d9c1d18445012d05ee0fc87ee819f0d9406741798a5a1ac20b0c463112e17b426a8141065d04ee08589628203201c210882a81d30014231895e81c705ec01c40458592065c228403d92fa1a1a015c04f0b4500a601583c10fca00f4014839f008a0f042e8845508b6137c119804f0962038c0eb81e103b6120c2f1828681c711541ea824702f205fc3e083a50296109423080e8808b078c0d682f7000a0e642ed402987821f9425880450052038c42781910151038e1e087e50056011401480e310da0a8436c860d00821bea014c7e5007a00ac1e081e3035a00141bc8399051218ec38f8795097600a4085813b02220584438404587821f9425880450986239c0dd40ff80e60b3c41740b9804600ca020c329063d00fe068810b023d00f601583c1008202e401e803e817301041a984af009e0f0407f8045017204041cc80270323016c0c88179037607ac3f9820f01a218520ddc04f0735040601580ff008201141e083e481730f04427404180560f0407f8041123e1eac29b839904020f043b987ab03fe1ed419483170bd60e344e78101017103fe21580411022155a05cc93907b1010601583c1008a010405c80ff02930d74217844281ff213c1a9855e8173010401583c10172247c19e40b9817201041e083a1057a1e2205cc04107820e8435640418056011402080b9009e10d407f81bf12a60e4207fc435053502e61d88041808a0f044278045005601041d0843d0172075c22e8862817306b433440418d4a1a3c0208680808b00ac01ec1e3035a0ccc4e1402b808a00ac0a682d5017200f2015c04503c6146c35881e30a36053407f89fb037600aa070c04f123d01161ad800102920d24286895d062603840c88195052a01121a4c14907820d6c1a480a886b705241ad850d12ba0c8c1db882701a20f8c091825b0aee1fb421384470c0a0b2c340444789a2121411381d7074d109e33e82cb0c01038602d80e086b70f041ad891f0a660e321adc3c106b614cc1d8c3b1123e15dc06d863286b7247c1ad85330d590d6e299891f084e18121a4c14d001b016c006433380aa07840ca40e181660d22006c2eb06e2003407041498b46078c0198491066622442338001068a025c0a4835b014a0fa21adc1e300661244199889108ce00041a280970292091a16fc35b05bd06ee00c81ba8053111c014410182020b02225c095113111160a58246887b10f433e44438f4e20ec3c2443d8d4201043454427898a0ec43f643b38766150a1a0c3410bad108e22a88d486f70d641bd440787f2114423289f487ff038408243f188be205a128c3a51379031615888c712720944062433184e60dda01ec14d07de0fa4189834901661f0c01e818a806f23fc01b40b992ba143405c833087b30d6425f80f113450f564ab818a81ff053407880fe872320cc317412b829204aa15ec0db05790c7e359812285871314147c1530065012e02582c300090836147831f089d06660cd82210332110a0eac88309760d841e5887b09b2075423a820d06360e421e9c197059200ea1e8c8fb006508d611a88e886eb0d844424219843200121b6c36d06e90f3e08587d683a71144225846f11d1045631880730ed1044e08981150fc106060c0851d03a504ee475892b09ad044608881390276136200ec01d084e030c1c543c182a60a7a0d4c4230899009601281a9003907663fb81d887030fcc212408181020e0217cc53505f10e7e02784c8873710bc37d402388c612ec223802309a90c0623182d285130a2415841d9804a11a20e3c28f03b2112a040c0170101003600681c685b30b64180430d8f1a0c3438d42db87fe06a60d482da871f021c044847886f31f1c3e287e686db0db41bc8786871b21b437f438382161df20e3c195038e06421c0c451029e112a1bcc26104ca1dc21b6c26304ca1da21b4c54b0336164a1b1c43910d9090e46f8242807f00fc3de42df80320b7c040403f885e00fa0e7c1a3039d0b6e16d845086630c4c1a442ab8092012a121c7610e6e0ca43aa41cf88e211320a7c1cf034504ae0a78242809704ac025421984321f4c46682ab11890c360cd863086070c943bb42ed812a24d2171c32704c20b2a15fc36d09321022129c27904a50af624a84c283a7074c26b42a192ea1b8214fc0330b45011e1b084bb008d07361f8841682bf14b40e681228197032c0af428787a6136a0e3c1c7030108de25d8236823b129408e420d89760c32100c0050eb9056e0ad89c882d722fc46282a11199056e4e5861d073218b2062c49305c6024c062849c823b12ac0ad887e821321b436440e78066247a071c86d0de9035e019886c81a700cc264407f80fe0f44181403f88561ed2019c033007e1432019c42f0066039c0698279007e13a2069c2bf01c6042402782bf12f606fc46481eb040600cc01f84e904b6208406980d70ece16fc3c585c1044618bc178816b023906fe37b83950dc5039e15f838306f20afc1ac897f01f9038e34586a1072a0a1a01fc0e301ce0f8c01f40e381c6) (ReplayFast.packedGroup 6 0x3e422a82ad0bb1017e02f806280c3017c030806380e2158a030c05d007208a4448806100da013c1e888ef11e205444fc806880c30f0401c405f8072082c258803880bb0194030806300ba153c2a981f30449017602e80650072017c259806b00e317c42c6406b841600e202fc06100c604c42b7405d8072017407085b90ada018403181310b29017602f805d00d601b62d1803880d72244114803900660a3c1e883f913f2071c0a8806905ba01aa02fc0390fca017408d857d096610cc036405d89fa00e415a804f01c201c402e805f078101c63f2803880bb017405f85e880db131401c405f80be0f3403b881c80cb00ac01cc03900c2017c2e9811f01a2019441385c280cb0184032812680d7017c031806d00d6200440181a508362022036c06900be018c40981a5020101ae02f841d083e20b4224880c80d3019402f8529100900e62b4806100be15240d085c3023e092c12d806500be018c2ee85e505e209fc2d9401d83c608cc03380be8033090c3304017898a03f4464884e8023113434484508017002c14180170072002e0fd80f3113603ac00c800b011a005c00884bf060e007418e80fb02820dc404b80b50329005604c84bd0a82061400a81df0502122c4f98069082601d425480f300d60852034c54101320a0416080f1013201a4414818680d70a3404e4069802a08e4109401582fe0ba443e800100da0054008800900d6004c034847d0132132c104809101e2215444088ab11962314284822b033e093418484f909fe13dc2908297038210fc19740678002019c0358069043a01c429c409982ba02640d8815d01321fec047808300da01a41a5821b02ce15ac2ef85d50b2617cc2da81ed059e0ca41018887022e04a210dc87d024a162c18f85ee8133057404c815d02ff21f403682a502cf00042d1415d846605720acc04f02b105760ae84a9097a1f3a0aec41305ae08cc0ae827d04de095c25e821f01e60d9410d838b02fe0a1a0aec4bd04fa09bc12b83fd095a08cc168816702ba0ae425142d784660b5c16884bd010e058a16bc3cd06ad051616b84bb028a01fc237828685bf036c3274027885210b401341bb8066056207ec0fd086a06ea16bc089011e11b403f41d981be037416f825703b10b4643e830e8587011c35a42bb8cf6148a14dc8c902d20b0a0d4c11b0352009c35d893b040305a428941a983521b4423e82ba83531b4c48f86d0823708043ad84af0662046a040c6a301020a7c12284b104161a82040c4b10102251434e4081810223ec0d44081810206a607386a48103096c2fe83f9010219e41e081690089020612d827704fe19a40408690808b240c02282f0812b0fe44eb886505c202540448093035109e646983c0839f073c39083c102d209e435e88c90cb509e6390804f053603444348278853715dc32d42818092229c285427984f21c8438c897a84f31c840e7858906b20f04413837701ba0d6a0e7c71f0fca1c820e2c83f046d04060808830823b047430840ff84f20f42076c3bb07c1032e1fc898c80fb10e448f4051819601f4432805080eb106420983fb0a09014603a814d00a2267444a83ea819725740a680cb0922122c1a280ed014a091a076c07500a2032c24885cf05ca03b2065c05100ea0f0c1e382e503be125c07640ad824a117c35c4075829a0cec03a89eb079225ac4248051019501d619d805101fe02b41408074826b073c32940ff829a0cec4b5805105fa0c644a440ed853e00042a585ef0b6a03fc2ea408b87f6105a028c1e309de0fe420983f9082a04d418083f901160ef4028836101d9022e0458406826b0fe40a9851b08260d040e28406815b02b4246411d862e1bf2076c3ad08260b4417a82d70a1e2522066c455032e0a6a023c29f019a0cf41a4868b0aca04d41cb8047004d033635b80e7067a0f0407682c90cbe033434b83490d16042c09340cd853e033435b8353069208bc1be40cd867a03341fc811d06e90d7612d83d0819b0cf406683d106920df426440cd867a0fe41e083610976171c06680a286b709cc282434989620cf43e589870cdd0cf625883338322131209ac13509910cc602784c4865f12c4212401b8036003c0bb4191909e0642162c2c50c590c7e2d583c0858b1a141628783053e1b7c4a985450efd0b160158782854b01ac00085ef0b6a1fec2ea82cf045622c203fc07f0a450a3619084d313b500d601a80288463209435a40ab8df202aa040c3f905ba0d84040422f877a2572107c3bb051a108c26641cf81b61b920c8c20f0d55059638187e50df5026e1fc887d058a1abc0c8817b039d014e029822f046608c443e8013001205dc047806d02ca11e442480290b26026c49d856a846305340298231045e08cc15283ef02ca0c5404b8345071d0a9607880530462053411783ef0f860fb2081c3a906420faa029c0f1029a014c08141ad8512180a013c1ad0ec2013c013803302a605a436788c90cdd06b62d18760834705a40acc8e10989055e0b48152819b12b40ac80cd0755022e0ab81a3038a022c4ee40ed8076112c474404787f223ec152815304de09dc07681d3008e06b218bc16f0ca50c4e00b800b02ed08ae1b485ee81d712fc07540ab894202ac198403180ea002c018822a819f07ec067430f91f6054c27a826f0a090c0e3dd87cd136909c64c2828104e1))) (q (q (ReplayFast.packedGroup 6 0x344c4879a801b0044006876b0c6e1a6437885870efa036c38e805900c612ec0f5820502d2054c034879e80b307ac06c879f002b055c102400d802218dc34c8015001a1e5c378832903d60b2c12d8174801b004400a86370d321bc40f5814d00aa1df406d82e3040a012c0b4800c80ab143409183230d65004600a806500ba01540028063095e01bc025805900660f4414783f904b609dc13781690022065c03681b3119211fc165867680df10e448d839710da1b72032c05d0bf6182c419862a80bb01543e5804b00aa0014031801500ba182c2c3843900521b5c0b483271206266424081970b021bb202ec015087201540028063053217ec2c380290cee05a41938903133203342404055802a1f9434986eb03d620843bc80550a5a0d8c025405580ba1a4a00ac01500aa01943d0405580aa016421982b500950166002891f00c5015600a807f13161e6a00ac07f00aa1bc43d081eb0c6e01bc03e801500c601d438e80d900b21e7a03ec77d01b60a7438e406f80a21e5c378876b00de1df406d81eb0232012c159820480df01443cb86370ed6175400a825300960c94165851302e6096c4f0837a80ab01fc0028063095e01540148169010601bc46480510af21ba4305807d0dad01be028802902d2001403184af00de025401988c90dba16a4374408385361bba02ac0550dde168c1e8827f04ee1dec4b0804a80ab001403184af00fe014403a804b0106015401986e90732130a041c00500ea01661fc898d00b101fe32686970d32001425987e50d260144040807f0d06020c03a85a900b200ca041c05101021a0c1ca800500c6156401483a1012a00ca03fc051010217ec00280630ab2161c33b807d80fa0e64129804a80fb01f41d080ff009501f619282cb06ba0e8203ac28b066e250413b83f9059901b630589030dad019e03e804a80bb234c0144037806e1f8202bc2df0dc100e622e84b5099e1204266812f0702120c0e1803880ab0804464404b80aa0a7c02b804b00a9015e02a802b00ad01661fc841502e6224415e822880af016402a840500ae12cc26284c707a20a3c02e827f00ce08bc28688ef0615019e13c866880bb101402b84b3098a0a3c0b483d104b60fe413c80450cc5016602a840500ae09e42fb4057800a020a02ac67100aa1d0406d829d0e29015633882f30e29012e3f2811a80631f941a1402f91ce00b61cb8090804b24ec393401b8f6626e44a740178e4a05bc3304005800a006c00b845b0466174402e8250802f005c03780250007051c1e2800304820cb2012c005002e0094016802f04ee0164163402f804a001400b809f0976006c0168089014a00c2016c025000a005c037809f003612ec03f802d005e00c61aa80d300660422017c31b014900b613b8941095200c411d4025800a005c0378025013e00b403f8315069a09dc04b83c0805b01bc25d8005002e02dc059802d0b0e00dc4e38270805b02cc0f0800509760ff40c0818b0976006c00280170112027c05280af08220bfa012c229067e05f200dc005013600141e0800502e6001400b801b05b621f41b285048037001443e83f9097612b40fe8145029601540464017853e027c00283c1046a12ec1fc81d30182026c1d9401386e20ffa004c4d90642135a002c02b000a0024007c02902d212c415a80168013001414f806f028a14b402b814b067207840828371005e02ea002c005001e002403782d3078a05f40958248801f02a42d14005801e0a8c3f28537000a0de41ac843306ee209c453818701ee01d2007c4b1098a00cc4f980a880130a440048013001e08cc22d82f700d9003e22d804f000a006c016800f004a09540d582f905f500b622d804f00920096002801d118a233415388a08037013c014801b01c601240b540138522174422d800508f6004c014801b01c606241554013846624741488013003a116c00780490ba2072423d8233097a058c10c8931005a02c416c40138ba20724148847b0012137c119845b097a027c088814f003a058c16d8025041a095c0098441019e002c0254013827e0852004c2910ba208cc009800902ee00a4033847b12b102961d982e6812f076c13d40838352192a034c1eb07ee088c03483510e39005612285870a822274051824500a20a7c2c38541113a1f2c00a80830002169c2ea85ef0bbe16d41a382cf064a236a00ac7cb00a2005425d80a5130a077404b81e5092202cc0c7408b84e6022a052c587097601440ee89e10a0a025c0f2848b092207dc05980a5138d025e2a08357050e025c09e83be814b278415483fd0826010c20a409d80de05f40f384910166055204cc1a3078102461cc82c4810f038c014402389761714048817d010e079c04c8161004502663c6871b0d1a07b411089df044e04dc1c140918f1e02443c687c90e350246346809113aa05bc0a98786812305a44ea408d818e271a01cc039014d001e01c800680ef00e42704075918a1f4c15788ce80e325ac052894680db219c123406b8f6e1ea405e872480d307b40cc40658fca1e62031c7a30d36018c3ce85a3009e09e43794063833a18e2030c67f00e6180a02fc4530ce50176028801480730174030803900ca1f9406b857c80bb018401c80650fca01742f4857d0966017c26280b9086603a202ec05f00c2017401c87e50b96247c219811b1122) (ReplayFast.packedGroup 6 0xf6a003c52d013e0d44051839d08760ba405c8905003204cc06a81270772039400340138cd21a52008c08101e6010c01f82c30a5a012c00881f9003d004604080f3008600fc16d80a30026004405040438a5a012c16d82c301960cac05d801f086e12140eb8827042e048c0a284bb06b210040218917116503ce161802508ae034c4da80248057034c012843b005626d204ec2630095007600e809c81e3007c0428045060a02ea05bc0bb119202da035c1ed03d6015a01ec7f300790016002806a81d700143fa401f800a007a074c005115901be002806e8037001400d4017800a005a011c00500450186002806081cf001408a40e3800a04d200cc005003102b600280ac81c300140d640d9800a08c206bc0050605034e0028996819f00144dc40cd800a0a22064c0051049031e0028844818b00140df40c1800a0db205fc005061902f60028846817700142b540b9800a159a05bc0050b0502d60028546816700142e240b1800a17ca057c0050c5102ae002867e814f00143bb40a5800a1db2051c0050cc102860028652813f00143464099800a1b9204bc0050c61025600286468123001431e408d800a1922042c0050a9501b600287ae80cf0014395405f800a1e4a02ec0050e2d016e002861680b300143944057800a1b02027c0050e3501160028592808300142c8403f800a1ae201ec0050c2100d60028702806700143014031800a1e3a012c005024a1914018801f02de0092018c005024a00c414a829d0e4d00c600285ef0062014412987ad0096161c00286450e4e1dd403983250596096c062888f007e0032018c0050c8a1ee42c3877500aa01043d6402f885a012a015c0050d7201b4161400f81e2060a002c005005e00ac007402f80ae0012014c3cb0019004e05e80a100190016009800504f200a2002c01300620a3c0b48029005e238c018804f00260a3c0b4860907a2096c002803307f21b243fc8034805f004c01780318062004a017c029051e05a44054005802600140174031813200a2002c013000a23ec12d88b7005100be1e08169037600a2016c22f001900160148005005a004c01583c111a61b9a016c0e700260fe4028802d005e012c1e087f911f605a412d80310c1200d602286d48063004c1e0816902b200a2017c4af00560164371402d805212bc14d4013805600b4009802e805b1f94016803500621b8201ac7e5005a00140708788806308240184013807a14fc02d8851006a004a016c05d005a0c4202ec0db0051011e02d82ea805b00a406d802900ba0e5c025839500521f94016803d05aa259a016c397009600a419a896f0fe100a602f80290fca1a1c016896d009500b602f835300be12bc01487e50d0e0ccc2ae839507ce0202014c02901c2017a014c047010200b4014816901220fe402f88fb04b62234042404780be0144257808c805b024402f8005005a1fe403380468123039c02fc29f00be001401588a880bf00143f286ad0d1e017c1ca82d10102195402884b3011b082c023407590f20032016c075005902261da800c810f22e400640858cea01142fc403d80560534018800f805e14b400740318fca00c401e80050fca157c257802f056a131c0a484c481070984025406b861a036c4cb401f8d56021c03587250106007c00640838c8201ac286832312720ac412d82f505961dc2035c0850dfa020c035800d0e4a1aac1b986ab010f023439240858e4a1aac0f68085011212fc2f388c702f20764062408582f6179c24780830f6e00343d4872502761e1a041c72501061ea41f180908107021c39286ab0c8202140418827013e03440068893021606bc09840878ee219040398725010a1ecc35585330f52021c09487870592036c05183db00190246355808d90d61e1a042c2450f621c94355843b010a003408589df0c8102162f3817d010a150425d8361079616e420187e307660f72044c8210f0d021e3d98771010e022416482b081131aac28a825b10ee22e2043c7b30ee20ca4006810b010e0b2c320408784b6021c0398640810f15fc08f40838d561e1c06d872507b60754006407f8b8e003203ec1c5001901be08e87030fb21bf2016c04b005e0144037802d12f501be0178057853e21f44c280aa805f00143f289b3005e015c3f2807f00de012c1cc88c701a2057c4b34057805e012c02b822f0059015e47387e50dc2015c188402f8fca012c0438083005a01f41bf804b010e00bc041c7e5010e01fc025814d0712020c1cb86e106c61e12043c7e5010e01bc41380d10fe6003435f801f8216007a041c0050fca239c04186fe810f01bc0258827001a1f9400280870732073c3d589d112d1021e06887e511ce0a7435f40838742239c21c816480ff01bc3f2804b005205a4071807f072e232409186e080ff00143f289b280fb1f94064406f80de1f9432784b300961aa448d80050d5a0e64040822f001a19b432e406f8fca012c0378399072e02043438473010e048a037c7e5122101b622c812480d310c40254065864e012a031c26500950176411802880b310e4262401190fa13d41fc8359025a121a006c011000a018c25783310019004600887a10c6e1754006871d017e018c02c83f10f3d0166006871d00b2026c3cd40598c6e0c1434c40118c6e1a6400689ab0f36026c3cf87c90e39003600886990de2)) (q (ReplayFast.packedGroup 6 0x2c0088067002e05a4145804b01ca00e424a800900410046002801702d200340e7800b001e12ec145803500960f841db806909ba1352006c533001a0064002800b08fa080c0f4806700a61fa41138022801b006401e800500ce00140278019000a00b4035805706a2216410289af04b605a40e68016800b07b40028203003203aa002c00510d600740058097000a07b4101893b01a205bc434801f0096026c01040058976006c00283b7004e04ca002c4bb001e135426c8227127e00a400f810b127e041c0de83d701e602240068025000a02fc12c834f13a600441b7402989761364113893f020e137c0078029004a03cc01387bf016500a625d84d9044e24fc08381bd09aa115421d892d000a02fc16483db01110086005847d017a035c03485b0803b002c02f81b7013100560e7832900b9002e005801502d2004a00ac0210052002c00e802f00620052017c021001605a400f802f129d00c6014809f0066007401f805113ae0fe404082c901fe032c055808305e10086014809f0062078c27e849101560c8c0108100806300a400e8015804a034c05689b4801700a40ff8043003e002c0318015006200640a683e910b202e2018c01f00c619a40ad816f005e103a005c01f013e002c04b4015805207fc021801f00c60052014c2c300b221ac0184023817a248200ac02f057d004e49d8055040d00464a0815a801f004400e8013058602ac0198037004a003c29184550bea01bc0c8400f8002027c00783b707be00a2009c00f0082005401287c9002a00440078001015e025c066803b07b6024c0148012802b003c00081ed002a208404b4015801e00040f6802301b6224c0b78015003d010600e800101920a74007402184b6099c010403b81ca020c0e5401b80fe00a40838995127d004600e8011016208dc03640118022006c0488025006f1f24007401b801e009403e801b033600dc1e780aa806f003c00c829c80370064007829d00650046007801b0a660244008801b0a66000404880a500e603ac01b401b803a020400d801900c2000401bc4bb07f201ec01b402191f6007a007c00f00ba016c022801d00b2011c010803b04a6007c00b87d88077019416582ef04b6027416482cf003e009401d8525124a1442010c00f004e013c00e8059008e028c02d804100ba208445b880b034207c40f7826904ba05a400b807702a6140401288ed021a09d2007c0a300ba007403e805900b6073c149825b004203a410380790466005c0a1800f048d0086068808700a9002e01781f4801301d406583b705410006000800b005e048c12d80010aae007a000c827024609cc06e800902d2000405b850480130024005850680132064061849b0116000401080f500160d6407782a900860024286895d0cb201341c2891703190026091800b018a096c0008021055203bc07b80f506b201241c28917032608fc1d1800901190126091800b018a096c00083590092023425d88a7070d0236176824703ae0232024c00b00020d6402483a3070e064c12384bb011d023624280a705960252005c00b00020ad2005c7cb06b20ddc12d801f07e6103412d800b003d02161f9840d0017216c06740018d621f2c41380dd02460b0412780df0016096c0788487004a007c06a801f02460fcc12d8359034e102400080a88017007c4138359003a1ac409181a704b609b40058211076e02342978085015305ec1af408d817600fc243897900490046182801e800f001c0158011005600fc02980a1045a03e2003c4050066006c00340038066001c05d800280df054c0b4899107a6240a02ac0db009d00e607280ec8023004401f403581ca008c0ad402786a2008c04b401b803614cc161803f08ba028c07e802a8037009c29f80a9003e006c3ec816f0a66023405a8039003d009e00f801900aa009c0c884290816033c01a4055803e0064060806f0066006400f80d909c60154081406f8032007c2bd80b500de0a4401c808c80df00643f9806e81b302bc2bd80aa818302542bd82c2816725a402b4047808e016a03cc29d00b625dc02e407180d6080a023c07300b900660a6853300320adc0238071014601e4012802b000a0144135801e80f30adc02980e3045a12dc4d4895c80e3036c00c404781b600fa00cc2b70a66017c04f804703c6075c0278079022e01c400c88f680f30adc070894313be038c029802480e303840da81b9032e00140b789f5003d011e29982b7013e013c0f683a7044e038402f804701b208840128053036e038a023c3a7008e248c45280531389011e15b80e1013e014400f816f074e02cc02380d100e2039c03c82850182044c3ff81390626043a023c0d1008d040e04f89ab006103561fa840d09e60354067403590ea00d2080c2cb006500be017801e81ff12d410740fd8a06014c05040f9807e12dc07c84ce81f7020c16540f9807e117416140f381960222025c32b009503961c9804a81ab10dc025400d875e0032065c2dd001902e61de800c81270d84006408f83a208f200cc0930031010e00e85128033023c0814013803a0aea008c08100220edc1dd807480231554161400781e6001c441800c800f0b0c0408007009610c400884bb0025001e07980070ff20642003c0f3000e1fe400f40078a5a027c05180f3058602043ec855702e205b412f800706d6) (ReplayFast.packedGroup 2 0x4002800b08fa001c001800e800f0014005847d0146002400f8007018e0212004c0050146002c23e802b007e026c0db80a0800b0024002805a8013004c002800d0016013c02a800900ba005409080fb02860b540384009800a013c00681cf00aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15750 : (runProg 6 (evenMask 217) (s15750,get4 s15750 0) p15750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h51 h54 h58 h61 h64 h76 h78 h84 h94 h96 h107 h108 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s15750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6959,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2551 121),(R (R Z5205 u86 86) u90 90)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1757,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5372 u90 90)⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R (R Z1976 u110 110) u118 118),Z3445,Z5503⟩,⟨(R Z969 u115 115),(R u107 Z2228 107),Z4360,Z5770⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7001,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u51 Z2632 51),(R Z5254 u86 86)⟩,⟨⟨(R u7 Z340 7),Z7577,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1819,(R u121 Z2955 121),(R Z5400 u90 90)⟩,⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R u71 Z2023 71),Z3706,(R (R Z5570 u93 93) u124 124)⟩,⟨Z1049,Z2313,Z4492,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7128 u28 28) u92 92),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 (R u94 Z1635 94) 96),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5301 u86 86) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z7748 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1857,Z3079,(R (R Z5429 u93 93) u124 124)⟩,⟨(R u71 Z751 71),Z2073,(R Z4224 u86 86),(R Z5670 u124 124)⟩,⟨(R u7 Z1145 7),Z2430,Z4579,Z6742⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7307,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1723,Z2849,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨(R (R Z491 u78 78) u90 90),Z1919,Z3321,Z5467⟩,⟨(R u65 Z853 65),(R u121 (R u107 Z2121 107) 121),(R Z4300 u90 90),(R Z5705 u124 124)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R (R Z2475 u46 46) u64 64) u176 176),Z4672,(R (R Z6891 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6970,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1341,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5212 u86 86)⟩,⟨⟨(R u71 Z322 71),(R (R Z7393 u108 108) u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1761,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5378 u90 90)⟩,⟨(R u14 Z602 14),(R u7 Z1990 7),Z3503,(R Z5522 u93 93)⟩,⟨(R u84 Z1008 84),(R (R u107 Z2237 107) u108 108),(R Z4396 u93 93),Z5778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7016,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1564,(R u51 Z2667 51),(R (R Z5266 u86 86) u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1824,(R u121 Z2962 121),(R Z5405 u90 90)⟩,⟨(R u7 Z719 7),Z2044,Z3824,(R (R Z5584 u93 93) u124 124)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z2320 u46 46) u61 61) u173 173),Z4516,(R Z5841 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7141 u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1659,Z2761,(R (R Z5312 u86 86) u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1871,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5447⟩,⟨(R u96 Z794 96),Z2079,(R (R Z4247 u86 86) u124 124),Z5683⟩,⟨(R u71 Z1165 71),Z2437,Z4624,(R (R Z6819 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7311,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1730,Z2859,(R Z5356 u90 90)⟩,⟨(R (R Z518 u12 12) u43 43),Z1924,Z3351,Z5481⟩,⟨Z864,Z2140,(R (R Z4307 u90 90) u124 124),(R Z5715 u124 124)⟩,⟨Z1235,(R (R (R Z2503 u108 108) u110 110) u128 128),Z4691,Z6911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6978 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1384,Z2596,(R (R Z5220 u86 86) u124 124)⟩,⟨⟨(R u71 Z329 71),Z7455,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1765,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5390 u90 90)⟩,⟨(R (R Z649 u78 78) u93 93),(R u71 Z2010 71),Z3521,(R Z5528 u93 93)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R u107 Z2241 107),(R (R Z4413 u93 93) u124 124),Z5787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7036 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1585 96),(R u51 Z2672 51),(R (R Z5275 u86 86) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z7676 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1828,(R u57 (R u51 Z3020 51) 57),(R (R Z5413 u90 90) u124 124)⟩,⟨(R u71 Z733 71),Z2061,Z3914,Z5656⟩,⟨Z1088,(R (R Z2345 u110 110) u125 125),Z4544,(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z7209,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u65 Z1692 65),(R (R Z2770 u118 118) u125 125),(R Z5324 u90 90)⟩,⟨⟨Z440,Z7798,Z440,Z440⟩,Z1888,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5452 u124 124)⟩,⟨(R u1 Z817 1),(R u57 Z2089 57),(R Z4256 u90 90),Z5689⟩,⟨(R u71 Z1172 71),(R u107 Z2444 107),Z4640,(R (R Z6843 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R Z7333 u28 28) u92 92),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1744,(R Z2872 u115 115),(R (R Z5361 u90 90) u124 124)⟩,⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z1949 u46 46) u54 54) u166 166),Z3382,(R Z5486 u124 124)⟩,⟨Z883,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4316 u93 93),(R Z5741 u124 124)⟩,⟨(R u57 Z1245 57),Z2507,Z4720,(R (R Z6922 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6995 u28 28) u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1392 u92 92),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5248 u86 86)⟩,⟨⟨(R u7 Z335 7),Z7511,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u107 Z1793 107),(R u57 Z2945 57),(R (R Z5395 u90 90) u124 124)⟩,⟨(R u14 Z663 14),(R u71 Z2018 71),Z3651,(R Z5544 u93 93)⟩,⟨Z1028,Z2259,Z4471,Z5825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7064 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1597,Z2683,(R Z5291 u86 86)⟩,⟨⟨(R u71 Z370 71),(R (R Z7735 u28 28) u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1836,(R u57 (R u51 Z3033 51) 57),(R (R Z5417 u90 90) u124 124)⟩,⟨(R u71 Z745 71),Z2069,(R (R Z4200 u86 86) u93 93),Z5664⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z2403,Z4564,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z7297 u28 28) u92 92),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u65 Z1704 65),Z2827,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u14 Z458 14),(R Z7833 u108 108),(R u14 Z458 14),(R u14 Z458 14)⟩,Z1900,(R (R Z3260 u125 125) u128 128),Z5458⟩,⟨(R u65 Z845 65),(R u121 (R u107 Z2112 107) 121),(R Z4284 u90 90),Z5695⟩,⟨(R (R Z1203 u20 20) u32 32),Z2459,Z4651,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z7353 u28 28) u92 92),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1752,(R Z2876 u115 115),(R Z5366 u90 90)⟩,⟨(R u76 Z577 76),(R (R Z1971 u110 110) u118 118),Z3424,(R Z5492 u124 124)⟩,⟨Z917,(R (R (R Z2185 u108 108) u110 110) u122 122),Z4340,Z5762⟩,⟨(R u121 Z1276 121),(R u121 Z2538 121),(R (R Z5198 u86 86) u90 90),(R Z6928 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6964,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2556 u115 115),(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨⟨(R u71 Z318 71),(R (R Z7361 u28 28) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1758,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5374 u90 90)⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z1977,Z3469,(R Z5506 u124 124)⟩,⟨(R u84 Z997 84),(R u107 Z2233 107),(R Z4364 u124 124),(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R u51 Z2634 51) u179 179),(R (R Z5256 u86 86) u124 124)⟩,⟨⟨(R u7 Z341 7),(R (R Z7591 u28 28) u92 92),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1821,(R u121 Z2956 121),(R (R Z5401 u90 90) u124 124)⟩,⟨(R u7 Z707 7),Z2030,Z3729,(R Z5574 u93 93)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z2316 u46 46) u61 61) u173 173),Z4500,(R Z5837 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7131 u28 28) u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1640 96),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5307 u86 86)⟩,⟨⟨(R u65 Z415 65),(R (R Z7749 u28 28) u92 92),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1867 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5443⟩,⟨Z758,Z2075,(R Z4228 u86 86),Z5671⟩,⟨(R u7 Z1146 7),(R u107 Z2432 107),(R Z4583 u124 124),(R (R Z6769 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7308,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1724,Z2853,(R Z5352 u90 90)⟩,⟨Z493,Z1920,Z3322,Z5470⟩,⟨(R u65 Z854 65),(R u121 (R u107 Z2123 107) 121),(R Z4303 u90 90),Z5706⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R (R Z2478 u46 46) u64 64) u176 176),Z4684,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6972 u28 28) u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1358,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5214 u86 86)⟩,⟨⟨(R u71 Z324 71),(R (R Z7424 u28 28) u92 92),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1762,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5379 u90 90)⟩,⟨(R u14 Z609 14),(R u7 Z1992 7),Z3505,(R Z5524 u93 93)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R u107 Z2238 107) u108 108),(R Z4408 u93 93),Z5783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7020 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1565,(R u51 Z2668 51),(R Z5269 u86 86)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1825,(R u121 Z2963 121),(R (R Z5406 u90 90) u124 124)⟩,⟨(R u7 Z720 7),Z2047,Z3854,(R (R Z5586 u93 93) u124 124)⟩,⟨Z1077,Z2332,Z4524,Z5842⟩⟩,⟨⟨⟨Z141,Z7174,Z141,Z141⟩,(R u1 Z1666 1),(R (R Z2766 u118 118) u125 125),(R Z5315 u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1876,Z3211,Z5448⟩,⟨(R u96 (R u76 Z801 76) 96),Z2080,(R (R Z4248 u86 86) u124 124),Z5684⟩,⟨(R u71 Z1167 71),(R u107 Z2439 107),Z4627,Z6828⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7316 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1734,Z2860,(R Z5357 u90 90)⟩,⟨(R u76 Z522 76),Z1931,Z3353,Z5482⟩,⟨Z869,Z2151,(R (R Z4308 u90 90) u124 124),(R Z5730 u124 124)⟩,⟨(R u57 Z1239 57),(R (R Z2504 u110 110) u128 128),Z4692,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6980 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1388 u92 92),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5223 u86 86) u93 93)⟩,⟨⟨(R u71 Z331 71),Z7474,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u51 Z1768 51),(R u57 Z2939 57),(R Z5391 u90 90)⟩,⟨(R u14 Z653 14),(R u71 Z2012 71),Z3545,(R Z5529 u93 93)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2253,(R (R Z4416 u93 93) u124 124),(R Z5788 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7058 u28 28) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1586 96),(R u51 Z2674 51),(R Z5276 u86 86)⟩,⟨⟨(R u71 Z367 71),Z7677,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1830,(R u57 Z3022 57),(R Z5414 u90 90)⟩,⟨(R u71 Z739 71),Z2064,Z3934,Z5657⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z2346 u110 110) u125 125),(R Z4547 u124 124),(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z7228 u28 28) u92 92),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u65 Z1694 65),(R Z2771 u125 125),(R (R Z5325 u90 90) u124 124)⟩,⟨⟨(R u14 Z446 14),(R Z7801 u116 116),(R u14 Z446 14),(R u14 Z446 14)⟩,Z1894,Z3257,Z5453⟩,⟨(R u1 Z823 1),(R u57 Z2100 57),(R (R Z4259 u90 90) u93 93),Z5690⟩,⟨(R u71 Z1174 71),(R u107 Z2446 107),(R Z4643 u124 124),(R (R (R Z6846 u28 28) u92 92) u116 116)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z7339 u108 108),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1746,(R Z2873 u115 115),(R Z5362 u90 90)⟩,⟨(R u107 Z535 107),(R (R (R Z1950 u46 46) u54 54) u166 166),Z3384,Z5487⟩,⟨(R u84 Z894 84),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4324,Z5742⟩,⟨(R u57 Z1248 57),(R u57 (R u51 Z2509 51) 57),(R Z4724 u124 124),Z6923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,(R u51 Z2619 51),(R Z5250 u86 86)⟩,⟨⟨(R u7 Z336 7),(R (R Z7525 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u107 Z1796 107),(R u57 Z2946 57),(R Z5396 u90 90)⟩,⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R u71 Z2019 71),Z3663,(R (R Z5549 u93 93) u124 124)⟩,⟨Z1032,(R (R Z2264 u12 12) u43 43),Z4476,(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7073,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1598,Z2719,(R Z5292 u86 86)⟩,⟨⟨Z386,(R (R (R Z7737 u28 28) u92 92) u108 108),Z386,Z386⟩,Z1837,(R u121 (R u107 Z3056 107) 121),(R Z5419 u93 93)⟩,⟨(R u71 Z746 71),Z2070,(R Z4205 u86 86),Z5666⟩,⟨Z1129,Z2404,Z4568,(R Z5871 u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z7298,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,Z1712,Z2829,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨(R u14 Z459 14),(R Z7835 u116 116),(R u14 Z459 14),(R u14 Z459 14)⟩,Z1903,(R Z3263 u125 125),Z5461⟩,⟨(R u65 Z847 65),(R u121 Z2115 121),(R Z4288 u90 90),(R Z5696 u124 124)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2461,Z4652,Z6864⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z7355 u28 28) u92 92),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1753,(R Z2877 u115 115),(R Z5369 u90 90)⟩,⟨(R u76 Z583 76),(R Z1973 u118 118),Z3425,Z5496⟩,⟨(R Z938 u20 20),(R (R Z2186 u108 108) u122 122),Z4344,Z5765⟩,⟨(R u121 Z1277 121),(R u121 Z2541 121),(R (R Z5200 u86 86) u90 90),Z6937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6965,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,(R (R Z5207 u86 86) u90 90)⟩,⟨⟨(R u71 Z320 71),(R Z7366 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1759,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5375 u90 90)⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R u7 Z1981 7),Z3471,Z5507⟩,⟨(R u84 Z999 84),(R u107 Z2234 107),(R Z4376 u93 93),Z5776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7005 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R u51 Z2635 51) u179 179),(R Z5257 u86 86)⟩,⟨⟨(R u7 Z342 7),Z7642,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1822,(R u121 Z2957 121),(R Z5402 u90 90)⟩,⟨(R u7 Z710 7),Z2041,Z3756,(R (R Z5575 u93 93) u124 124)⟩,⟨(R Z1072 u86 86),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4504,Z5839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 (R u94 Z1646 94) 96),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5308 u86 86) u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1869 u108 108) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5444⟩,⟨(R (R Z783 u12 12) u32 32),Z2076,(R Z4244 u86 86),Z5680⟩,⟨(R u71 Z1158 71),(R u107 Z2433 107),(R Z4584 u124 124),(R Z6775 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7309,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1726,Z2854,(R Z5353 u90 90)⟩,⟨(R Z514 u12 12),Z1921,Z3323,(R Z5471 u124 124)⟩,⟨(R u65 Z856 65),(R u121 (R u107 Z2125 107) 121),(R Z4304 u90 90),(R Z5707 u124 124)⟩,⟨(R u84 Z1227 84),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4687 u124 124),Z6901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6975,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1364 u28 28) u155 155),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5216 u86 86)⟩,⟨⟨(R u71 Z325 71),(R (R Z7444 u28 28) u92 92),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1763,(R (R Z2927 u116 116) u118 118),(R (R Z5380 u90 90) u124 124)⟩,⟨Z625,(R u7 Z1993 7),Z3517,(R Z5525 u93 93)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R u107 Z2239 107) u108 108),(R Z4411 u93 93),(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7021,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1566,(R u51 Z2669 51),(R Z5270 u86 86)⟩,⟨⟨(R u71 Z363 71),Z7659,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1826,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5407 u90 90)⟩,⟨(R u7 Z723 7),Z2058,Z3866,Z5653⟩,⟨Z1079,(R (R Z2342 u110 110) u125 125),Z4532,(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z7176,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u1 Z1672 1),(R (R Z2767 u118 118) u125 125),(R Z5319 u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z7761 u28 28) u92 92) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1877,(R (R (R Z3232 u61 61) u64 64) u191 191),Z5450⟩,⟨(R u96 (R u76 Z803 76) 96),Z2081,(R Z4252 u86 86),(R Z5685 u124 124)⟩,⟨(R u71 Z1169 71),Z2441,Z4628,(R (R Z6841 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7318 u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1740,Z2865,(R Z5359 u90 90)⟩,⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z1945 u46 46) u54 54) u166 166),Z3355,Z5484⟩,⟨Z871,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4311 u90 90),(R Z5736 u124 124)⟩,⟨(R u57 Z1242 57),(R (R Z2505 u108 108) u128 128),Z4712,Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6981,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1390 u92 92),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z5232 u86 86) u93 93)⟩,⟨⟨(R u71 Z332 71),(R Z7475 u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u51 Z1771 51),(R u57 Z2940 57),(R Z5393 u90 90)⟩,⟨(R u14 Z654 14),(R u71 Z2013 71),Z3613,(R (R Z5530 u93 93) u124 124)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2254,(R Z4419 u93 93),Z5817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7059,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1588 96),Z2677,(R Z5289 u86 86)⟩,⟨⟨(R u71 Z368 71),(R (R Z7691 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1831,(R u57 (R u51 Z3029 51) 57),(R (R Z5415 u90 90) u124 124)⟩,⟨(R u71 Z740 71),Z2067,(R (R Z4192 u86 86) u90 90),Z5659⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z2347 u125 125),(R Z4548 u124 124),Z5861⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u65 Z1698 65),Z2825,(R Z5326 u90 90)⟩,⟨⟨(R u14 Z447 14),(R Z7810 u116 116),(R u14 Z447 14),(R u14 Z447 14)⟩,Z1898,(R (R Z3258 u125 125) u128 128),Z5454⟩,⟨(R u65 Z840 65),(R u57 Z2102 57),(R (R Z4260 u90 90) u93 93),(R Z5691 u124 124)⟩,⟨(R u71 Z1175 71),Z2451,(R Z4644 u124 124),Z6856⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z7343 u28 28) u92 92),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1749,(R Z2874 u115 115),(R Z5363 u90 90)⟩,⟨(R u76 Z573 76),Z1951,Z3385,Z5488⟩,⟨(R u84 Z906 84),Z2171,Z4328,(R Z5748 u124 124)⟩,⟨(R u57 Z1253 57),(R u57 Z2512 57),(R Z4732 u124 124),Z6924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1461,(R u51 Z2620 51),(R Z5251 u86 86)⟩,⟨⟨(R u7 Z337 7),Z7540,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1814 u115 115),(R u57 Z2947 57),(R Z5397 u90 90)⟩,⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R u71 Z2021 71),Z3670,(R (R Z5564 u93 93) u124 124)⟩,⟨Z1041,Z2295,Z4484,Z5827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1605 u93 93),Z2735,(R (R Z5296 u86 86) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1845,(R u121 Z3057 121),(R Z5424 u93 93)⟩,⟨(R u71 Z748 71),Z2071,(R Z4208 u86 86),Z5668⟩,⟨(R u7 Z1132 7),(R u107 Z2428 107),Z4576,(R Z5872 u124 124)⟩⟩,⟨⟨⟨Z194,Z7299,Z194,Z194⟩,Z1717,(R u51 Z2830 51),(R (R Z5334 u90 90) u93 93)⟩,⟨⟨(R u76 Z470 76),(R Z7837 u108 108),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1905,Z3317,Z5465⟩,⟨(R u65 Z849 65),(R u121 Z2117 121),(R Z4292 u90 90),Z5697⟩,⟨(R u84 Z1215 84),Z2463,Z4660,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z7356 u28 28) u92 92),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1754,Z2878,(R Z5370 u90 90)⟩,⟨(R (R u76 Z593 76) u92 92),(R (R Z1974 u110 110) u118 118),Z3427,(R Z5497 u124 124)⟩,⟨(R u84 Z945 84),(R (R Z2187 u110 110) u122 122),Z4347,(R Z5766 u124 124)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u121 Z2542 121),(R (R Z5201 u86 86) u90 90),Z6938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6969 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2576,(R Z5210 u86 86)⟩,⟨⟨(R u71 Z321 71),Z7383,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1760,Z2914,(R Z5376 u90 90)⟩,⟨Z599,(R u7 Z1986 7),Z3498,(R Z5521 u93 93)⟩,⟨(R u84 Z1002 84),(R (R u107 Z2236 107) u108 108),(R Z4384 u93 93),(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7010,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1553,(R (R u51 Z2639 51) u179 179),(R Z5265 u86 86)⟩,⟨⟨(R u7 Z344 7),(R (R Z7646 u28 28) u92 92),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1823,(R u121 Z2961 121),(R Z5404 u90 90)⟩,⟨(R u7 Z716 7),Z2042,Z3823,(R (R Z5582 u93 93) u124 124)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4508 u124 124),Z5840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7139,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2757,(R (R Z5310 u86 86) u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z7754 u28 28) u92 92),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1870 u108 108) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5446⟩,⟨(R u96 (R u76 Z790 76) 96),Z2078,(R (R Z4245 u86 86) u124 124),Z5681⟩,⟨(R u71 Z1161 71),(R u107 Z2434 107),Z4588,(R Z6777 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7310 u28 28) u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1729,Z2855,(R Z5355 u90 90)⟩,⟨(R (R Z515 u12 12) u43 43),Z1923,Z3327,Z5472⟩,⟨Z859,Z2136,(R (R Z4305 u90 90) u124 124),Z5714⟩,⟨(R u96 Z1228 96),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4688 u124 124),(R (R Z6907 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6976,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1365 u28 28) u155 155),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5219 u86 86)⟩,⟨⟨(R u71 Z326 71),(R (R Z7447 u28 28) u92 92),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1764,(R (R Z2928 u118 118) u128 128),(R Z5381 u90 90)⟩,⟨(R (R Z646 u78 78) u93 93),(R u71 Z2007 71),Z3519,(R Z5526 u93 93)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R u107 Z2240 107) u108 108),(R Z4412 u93 93),(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7025 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1584 96),(R u51 Z2671 51),(R Z5274 u86 86)⟩,⟨⟨(R u71 Z364 71),Z7672,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1827,(R u57 Z3019 57),(R Z5412 u90 90)⟩,⟨(R u7 Z725 7),Z2059,Z3868,Z5655⟩,⟨Z1082,(R (R Z2344 u110 110) u125 125),Z4540,(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7178 u28 28) u92 92),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u65 Z1689 65),(R (R Z2769 u118 118) u125 125),(R Z5321 u90 90)⟩,⟨⟨Z436,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z436,Z436⟩,Z1879,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5451⟩,⟨(R u96 Z804 96),Z2083,(R Z4255 u90 90),Z5687⟩,⟨(R u71 Z1171 71),Z2443,Z4636,(R (R Z6842 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z7322 u28 28) u92 92),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1741,Z2866,(R Z5360 u90 90)⟩,⟨(R u107 (R u76 Z526 76) 107),(R (R (R Z1948 u46 46) u54 54) u166 166),Z3357,Z5485⟩,⟨Z882,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4315 u93 93),Z5740⟩,⟨(R u57 Z1244 57),(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4716 u124 124),Z6920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6992 u28 28) u92 92),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1391 u92 92),(R (R Z2611 u118 118) u122 122),(R (R (R Z5233 u86 86) u93 93) u124 124)⟩,⟨⟨(R u71 Z333 71),Z7476,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1787 u43 43),(R u57 Z2941 57),(R Z5394 u90 90)⟩,⟨(R u14 Z657 14),(R u71 Z2016 71),Z3632,(R (R Z5540 u93 93) u124 124)⟩,⟨Z1023,Z2256,Z4469,(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7060,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1589 96),Z2678,(R (R Z5290 u86 86) u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1834,(R u57 Z3031 57),(R Z5416 u90 90)⟩,⟨(R u71 Z742 71),Z2068,(R Z4196 u86 86),(R Z5661 u124 124)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2401,Z4560,(R Z5862 u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z7259,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u65 Z1703 65),(R u51 Z2826 51),(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R u14 Z457 14),(R Z7825 u116 116),(R u14 Z457 14),(R u14 Z457 14)⟩,Z1899,(R (R Z3259 u125 125) u128 128),Z5456⟩,⟨(R u65 Z843 65),(R Z2105 u43 43),(R Z4272 u90 90),Z5694⟩,⟨Z1182,Z2454,Z4648,Z6858⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z7349 u108 108),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1750,Z2875,(R Z5365 u90 90)⟩,⟨(R u76 Z574 76),Z1963,Z3422,Z5491⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z2183 u108 108) u110 110) u122 122),Z4332,(R Z5750 u124 124)⟩,⟨(R u57 Z1254 57),(R u57 (R u51 Z2518 51) 57),(R (R Z5196 u86 86) u90 90),Z6927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7000 u28 28) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1464,(R u51 Z2623 51),(R Z5252 u86 86)⟩,⟨⟨(R u7 Z339 7),Z7546,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1818,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5399 u90 90)⟩,⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R u71 Z2022 71),Z3703,(R Z5566 u93 93)⟩,⟨Z1046,Z2310,Z4488,(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7114 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 (R u94 Z1634 94) 96),Z2738,(R Z5300 u86 86)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1848,(R u121 (R u107 Z3060 107) 121),(R Z5425 u93 93)⟩,⟨(R u71 Z749 71),Z2072,(R Z4216 u86 86),Z5669⟩,⟨(R u7 Z1141 7),Z2429,Z4577,Z6725⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7303 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1720,(R u51 Z2836 51),(R (R Z5337 u90 90) u93 93)⟩,⟨(R u76 Z481 76),Z1914,Z3319,Z5466⟩,⟨(R u65 Z851 65),(R u121 Z2119 121),(R Z4298 u90 90),(R Z5703 u124 124)⟩,⟨(R u96 Z1217 96),Z2472,(R Z4668 u124 124),(R Z6876 u116 116)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1755,Z2897,(R (R Z5371 u90 90) u124 124)⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R (R Z1975 u110 110) u118 118),Z3428,Z5498⟩,⟨(R u84 Z948 84),(R (R (R Z2188 u108 108) u110 110) u122 122),Z4356,Z5768⟩,⟨Z1296,(R u121 Z2550 121),(R (R Z5204 u86 86) u90 90),Z6951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15750 ok15750)
