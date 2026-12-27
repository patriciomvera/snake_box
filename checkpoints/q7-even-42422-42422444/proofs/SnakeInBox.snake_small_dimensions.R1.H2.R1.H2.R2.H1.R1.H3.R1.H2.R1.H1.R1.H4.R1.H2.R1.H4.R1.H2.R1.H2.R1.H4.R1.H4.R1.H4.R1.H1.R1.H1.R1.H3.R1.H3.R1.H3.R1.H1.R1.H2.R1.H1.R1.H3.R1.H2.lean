import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 8191047997842755108872) (lf 90117)) (node (lf 106113677893785) (lf 1026904284635545624) (lf 7305766433879904206896) (lf 106113677893785)) (node (lf 127007083520195) (lf 1035953270701195316) (lf 127007083520195) (lf 127007083520195)) (node (lf 1648379043718709326) (lf 8634103170363527299168) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 9740205143286557491204) (lf 94563100622855) (lf 5903651734897633214476) (lf 9740205143286557491204)) (node (lf 1450121) (lf 8043591149838238384156) (lf 1450121) (lf 1450121)) (node (lf 16040845519) (lf 131949851967546) (lf 16040845519) (lf 16040845519)) (node (lf 136356019618006) (lf 1130494775330652172) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1543675923) (lf 105562445086784) (lf 8191102047635353419796) (lf 1543675923)) (node (lf 132504104607919) (lf 1116978477951549468) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 1117002666804346952) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 1130494776672829472) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 1026943869403299936) (lf 7453223280784909303834) (lf 88520954912905)) (node (lf 4362592287) (lf 1080990365949755436) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 1117024657037197388) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 1130514569895690302) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 810731505138958360) (lf 7305658325498614562824) (lf 1138823)) (node (lf 2886000675) (lf 8633977029991542095896) (lf 999907975907491910) (lf 2886000675)) (node (lf 1477237857281687560) (lf 1080969471201902650) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974385) (lf 1080992568865325162) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 98961147199495) (lf 6494019602851450667020) (lf 24740957921293)) (node (lf 1053937981860438154) (lf 85770363158556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6107603027) (lf 1080969471202000960) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1130485979774369812) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 109960223506504) (lf 909808495569223700) (lf 29139004465171)) (node (lf 483379) (lf 1053936877918699564) (lf 483379) (lf 483379)) (node (lf 745501) (lf 1026930674659786824) (lf 745501) (lf 745501)) (node (lf 3211553) (lf 1103478676735262756) (lf 3211553) (lf 3211553))) (node (node (lf 85772310036618) (lf 131956831510640) (lf 7453340377673756033056) (lf 85772310036618)) (node (lf 175926222913568) (lf 1080962874132086836) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 119855223881812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342675) (lf 1130525565817438282) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 126454038847512) (lf 855758702970912776) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1053925882802634776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 117653516222522) (lf 58829174300739) (lf 58829174300739)) (node (lf 811059) (lf 1130488177992351752) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 98965375664180) (lf 999876090070286348) (lf 774704907278172292)) (node (lf 130304007577741) (lf 981870486714155036) (lf 130304007577741) (lf 130304007577741)) (node (lf 65427317907527) (lf 8265123235300205346880) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195139) (lf 1130488178931875862) (lf 3195139) (lf 3195139))) (node (node (lf 810733705035423890) (lf 117653516222471) (lf 738672809240461334) (lf 810733705035423890)) (node (lf 9002857884217955877012) (lf 1008900880974053420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451407) (lf 136347495596108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 1130514568285077542) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 7084252369413516525592) (lf 7010555471708161441828) (lf 86322065875085)) (node (lf 13624713411) (lf 9150485879449511854132) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1080992560946430036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391845) (lf 7305541231908302716936) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 85767544340491) (lf 6051198665889813790732) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 126454038773784) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 1026943867054456890) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1130512367248523272) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 15436144698) (lf 7010456383720266088468) (lf 1140957193)) (node (lf 12819226791) (lf 85770363371548) (lf 12819226791) (lf 12819226791)) (node (lf 15101255881) (lf 1117019164310962240) (lf 15101255881) (lf 15101255881)) (node (lf 3211529) (lf 1130534358420930582) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 136348770959444) (lf 882787997316579350) (lf 13745439023113)) (node (lf 2039961) (lf 8043744281021662281772) (lf 2039961) (lf 2039961)) (node (lf 1843423) (lf 126458870366284) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 138000118644778) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 9150359763266782461976) (lf 7453376409769309945894) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 126455917477940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234498218) (lf 9150639020528540401750) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539313) (lf 6124994647185017716744) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286727) (lf 3473791) (lf 7453205256490795139080) (lf 286727)) (node (lf 123708011454621) (lf 83571339903000) (lf 7305793463174249873470) (lf 123708011454621)) (node (lf 127008023109831) (lf 1053941277307781172) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192090831) (lf 1080987064327864416) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13490135177) (lf 94563637493767) (lf 6493947545257412608012) (lf 13490135177)) (node (lf 58827831877675) (lf 8855247889082935050268) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079625) (lf 7896107289032050409536) (lf 16175079625) (lf 16175079625)) (node (lf 25233924214) (lf 1130500272888872972) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 1053947875249963072) (lf 7010555462912068419604) (lf 10134659219)) (node (lf 106114751766673) (lf 810742496564248620) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905947) (lf 1008916274136907848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 1130507970812559392) (lf 3277079) (lf 3277079))) (node (node (lf 10805780617) (lf 1117015861950873696) (lf 7010528444612839030810) (lf 10805780617)) (node (lf 8523341855) (lf 9150638997438796218412) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 1026938369496236116) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 1130534361105285182) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 83567984181255) (lf 7010528434717234380808) (lf 1204363)) (node (lf 11476967587) (lf 981868287690899480) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 109956800512058) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723713584) (lf 131956831404144) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 80999653353768227677749252) (lf 98965106884660) (lf 7010555458514021908492) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8265006121918684200988) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 981890277923520576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438225983) (lf 1130493676355878932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29138736029701) (lf 117657073008716) (lf 7453178242589612261398) (lf 29138736029701)) (node (lf 12148170899) (lf 864785692092792876) (lf 12148170899) (lf 12148170899)) (node (lf 696397) (lf 126457259999304) (lf 696397) (lf 696397)) (node (lf 3195173) (lf 1103490771363348516) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 15436070923) (lf 8191237162221244547104) (lf 1286173)) (node (lf 12953575585) (lf 864790090139303988) (lf 12953575585) (lf 12953575585)) (node (lf 127008828350631) (lf 1080987063388209236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 134705073422430) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 1116976279532273688) (lf 8191237149027105013768) (lf 4630683653)) (node (lf 12148056227) (lf 8043744270026546003992) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 15435726906) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 1130493675550572552) (lf 2056437) (lf 2056437))) (node (node (lf 9961593097067841011718) (lf 5100748811) (lf 6272568606372032331796) (lf 9961593097067841011718)) (node (lf 8707709976289488486564) (lf 1053928081825824796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134471) (lf 9150566950839874437184) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 1130493676490096662) (lf 3260675) (lf 3260675))) (node (node (lf 1677910035) (lf 119856096297044) (lf 6494019608349008805910) (lf 1677910035)) (node (lf 1396149972701069334) (lf 1080958476085723180) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 105784551419033653416149022) (lf 126458199195724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 1130534359494672422) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 8043483061248158040088) (lf 7305766427282834440228) (lf 720662262378037388)) (node (lf 14161600707) (lf 981883680853688372) (lf 14161600707) (lf 14161600707)) (node (lf 1621357445551784008) (lf 131949851967572) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3309929) (lf 5534689829625983565832) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 981870490002604060) (lf 7010429357724455305228) (lf 319495)) (node (lf 15503515811) (lf 9150666008041444212760) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 126459138834490) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 1130525561388253192) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 128649974464523) (lf 6493974571253223391252) (lf 3288473609)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 16711868569) (lf 1053947874377547840) (lf 16711868569) (lf 16711868569)) (node (lf 3326217) (lf 1130496975293464602) (lf 3326217) (lf 3326217))) (node (node (lf 1261021641035644936) (lf 126458199597142) (lf 8191264178321450680342) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 8412697176895033917484) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105569) (lf 123153758814284) (lf 2105569) (lf 2105569)) (node (lf 3391803) (lf 1103489672657010736) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749209) (lf 810731501447970840) (lf 7010555475006696325162) (lf 35736342749209)) (node (lf 109964384813188) (lf 98964502904884) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177963) (lf 1117010363788755030) (lf 16175177963) (lf 16175177963)) (node (lf 3539315) (lf 7231799291609604079624) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 9060319243) (lf 7231862342004387381256) (lf 548883)) (node (lf 1008894837687255184) (lf 8412580072309605793816) (lf 7453376422963449479230) (lf 1008894837687255184)) (node (lf 8486466157489772093574) (lf 105558217064506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411994831) (lf 1117019166726881380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 981879286095626284) (lf 6272613637970259607564) (lf 221195)) (node (lf 10994736881380184383498) (lf 85767007715356) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 131956429406408) (lf 900825487046672448) (lf 131956429406408) (lf 131956429406408)) (node (lf 2056427) (lf 1130512367516958732) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 109956263641095) (lf 7453340371076686266388) (lf 10403111059)) (node (lf 16174817457) (lf 8855247897879028072492) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 1080973869248577608) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 1130514567882424352) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 126459139121252) (lf 7453340374375221149722) (lf 1269787)) (node (lf 12886466734) (lf 1116987274044571692) (lf 12886466734) (lf 12886466734)) (node (lf 1603338648727339076) (lf 1117010363385823316) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490121) (lf 1130525565414785092) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 83571944095768) (lf 7010555456314998652936) (lf 1597587)) (node (lf 12013854883) (lf 1053925882802569240) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 119852807847994) (lf 1646789) (lf 1646789)) (node (lf 16175194289) (lf 1117021358905032810) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321394720901) (lf 1026919677798285319) (lf 7453340366678639755276) (lf 86321394720901)) (node (lf 1351106279510458404) (lf 8855301932278463594524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 1053947873035190336) (lf 14698569923) (lf 14698569923)) (node (lf 17249018097) (lf 1130500273425743892) (lf 17249018097) (lf 17249018097))) (node (node (lf 83418980732527781374738436) (lf 125353386082380) (lf 7010483406417541988374) (lf 83418980732527781374738436)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 1117002667207360584) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 137999715991588) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1117021359777448042) (lf 8191264183819008819232) (lf 15944730714125)) (node (lf 12953460897) (lf 864790092957876276) (lf 12953460897) (lf 12953460897)) (node (lf 135805189808295) (lf 1053967664244621396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 138004682096744) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 810733703893778460) (lf 891787499989942280) (lf 11074084997)) (node (lf 11611185285) (lf 9150593950447406153752) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 8456405050) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 1130496974085505032) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 117657073008698) (lf 7305586274501646270484) (lf 1695889)) (node (lf 8707709976289488437388) (lf 963856087936303132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038103) (lf 1008911878103760960) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 1130500273559961622) (lf 3326211) (lf 3326211))) (node (node (lf 84023517438318590189256710) (lf 125353386082388) (lf 7453277321781414592534) (lf 84023517438318590189256710)) (node (lf 1396180759831953430) (lf 981879282807242796) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 123710025195727) (lf 117656200593484) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 1103489672254357546) (lf 3309873) (lf 3309873))) (node (node (lf 846764701413179532) (lf 702645113209454616) (lf 891802893152731172) (lf 846764701413179532)) (node (lf 8338874188302428700867) (lf 1053941275965358132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 8855419057754612645974) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 7231790284410349322248) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 8191020978444014092300) (lf 1368199)) (node (lf 1368229) (lf 774704901707366428) (lf 1368229) (lf 1368229)) (node (lf 1695943) (lf 128658296356922) (lf 1695943) (lf 1695943)) (node (lf 8121147479) (lf 1103463281961631756) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 136348770959418) (lf 7453205263087864905748) (lf 11879456909)) (node (lf 62126769446929) (lf 1035953269090582556) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711753881) (lf 109956800544840) (lf 16711753881) (lf 16711753881)) (node (lf 3293453) (lf 1130512368456482842) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 126458468032602) (lf 6051252716781923729434) (lf 10268893333)) (node (lf 12953559213) (lf 8855446056262632734764) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 125352782102604) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 1130525564072607792) (lf 3211583) (lf 3211583))) (node (node (lf 35736342700049) (lf 8855247886883911794712) (lf 7305766430581369323562) (lf 35736342700049)) (node (lf 125357748953220) (lf 8412697181293080428596) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177901) (lf 1035953273251332186) (lf 16175177901) (lf 16175177901)) (node (lf 3424633) (lf 675614717875765256) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 702645113813434392) (lf 738665112659066888) (lf 1138821)) (node (lf 1335331) (lf 900803493458673688) (lf 1071961172301643838) (lf 1335331)) (node (lf 40136939708425) (lf 1008911876090232890) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 1053967665586847844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 7010501415318493364236) (lf 1269899)) (node (lf 129204227498147) (lf 1026906483658801180) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069697294480) (lf 1008911876090331200) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2056381) (lf 134699570495500) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 109956800512011) (lf 7453376399873705295892) (lf 14161240211)) (node (lf 1466419) (lf 94563637608492) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 1035947774485151816) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 1130534359092019232) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 8191102054232423186464) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 98961684119604) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 126458467663956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 1130525565549002822) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 7231979435594699227144) (lf 872488965)) (node (lf 1351717) (lf 963853888913047576) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 128649974612026) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1103463281693196296) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1053941278180196404) (lf 7453376395475658784780) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 900805693018800156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 8043744292016778559552) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 134700107366420) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516339658901) (lf 136347495530503) (lf 8191075027137100775446) (lf 99516339658901)) (node (lf 12148170901) (lf 1035937877001306156) (lf 12148170901) (lf 12148170901)) (node (lf 69825498701911) (lf 125351037141068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 1130500274633703462) (lf 3309863) (lf 3309863))) (node (node (lf 2214830101) (lf 1117024658312331376) (lf 7453232293481722200100) (lf 2214830101)) (node (lf 5570601027) (lf 8265042163909842763828) (lf 5570601027) (lf 5570601027)) (node (lf 1108012517094375590) (lf 128658296356948) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277151) (lf 5903588682303826657288) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 900805696441352220) (lf 999873891047030792) (lf 13221601413)) (node (lf 15369281669) (lf 1026904286380720152) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173196812426) (lf 126458467663930) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056419) (lf 1130507969201946632) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 123151745237003) (lf 5903651739295679725588) (lf 1695879)) (node (lf 16040468655) (lf 126454306865180) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 9150611986836148224064) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 1130514567211335702) (lf 3514795) (lf 3514795))) (node (node (lf 117657945956486) (lf 131948912214023) (lf 8191210135125922136086) (lf 117657945956486)) (node (lf 1482905) (lf 1053936877918912556) (lf 1482905) (lf 1482905)) (node (lf 123160269340878) (lf 1080983764853276748) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 1103492970789290026) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 774702703892070424) (lf 7231979452087373643814) (lf 6375612447)) (node (lf 55530505183301) (lf 963869282075836468) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962059) (lf 1053968771004055638) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 666607518621007880) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852274697) (lf 94561892663303) (lf 6493929530858903093260) (lf 40133852274697)) (node (lf 1368201) (lf 8855211860285916020764) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 1080992560946430010) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 1130488178260787212) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 105562176585792) (lf 7305649324896429572116) (lf 11879587985)) (node (lf 11879702701) (lf 126454307209244) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867253129368) (lf 1026930672914759752) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3260687) (lf 137999044902938) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 1117012563684425818) (lf 7305631313796454940698) (lf 10805780631)) (node (lf 12684992669) (lf 8855464070661142249516) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 15436070988) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 1103489673596534846) (lf 3440961) (lf 3440961))) (node (node (lf 87046200935750735069642768) (lf 900803493190123544) (lf 7453367404769078444074) (lf 87046200935750735069642768)) (node (lf 12027628456416746422278) (lf 981883683269722164) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826572574827) (lf 8855491117547673960538) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539321) (lf 6493947543058389352456) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 6493974564656153624584) (lf 155653)) (node (lf 123705863938201) (lf 1053925882802421784) (lf 7453340386469849055280) (lf 123705863938201)) (node (lf 127007486189767) (lf 8855464075059188760628) (lf 127007486189767) (lf 127007486189767)) (node (lf 1648386740367253582) (lf 1080990369439416416) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 9740205143287027277830) (lf 94567060308012) (lf 6051225687487578062860) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 8264952078723155656732) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101190345) (lf 136347898544186) (lf 15101190345) (lf 15101190345)) (node (lf 2039929) (lf 1103475376589717516) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 963875882433953856) (lf 6494019607249497178132) (lf 1812111379)) (node (lf 12953460909) (lf 810742494819418156) (lf 12953460909) (lf 12953460909)) (node (lf 6107586635) (lf 109959619117128) (lf 6107586635) (lf 6107586635)) (node (lf 3162391) (lf 1130496975696117792) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 1026943867054456843) (lf 6272640667264605274138) (lf 10805780629)) (node (lf 8523358271) (lf 1117019162968784940) (lf 8523358271) (lf 8523358271)) (node (lf 15504007363) (lf 131949851967564) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 1130525565012131902) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 83572212318232) (lf 7453232278088559411208) (lf 1204359)) (node (lf 3422871587) (lf 900803496814116888) (lf 999910174930747466) (lf 3422871587)) (node (lf 1477237857281671176) (lf 1116998268757737530) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129856913457) (lf 1117021365884354666) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143965709) (lf 98961147199499) (lf 7010528436916257636364) (lf 42333143965709)) (node (lf 1053936882281627786) (lf 864776895462899740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 1116998268757835840) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 1130488178797658132) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 9060384844) (lf 999880488116797460) (lf 46732801122323)) (node (lf 417827) (lf 1116987273641410604) (lf 417827) (lf 417827)) (node (lf 794709) (lf 1053968770064531528) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 1130500274499485732) (lf 3244321) (lf 3244321))) (node (node (lf 119857237680266) (lf 136354877988984) (lf 855771897110446112) (lf 119857237680266)) (node (lf 12953575613) (lf 98964502691892) (lf 12953575613) (lf 12953575613)) (node (lf 1099008066820014244) (lf 1026943867054456916) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391829) (lf 134703731245130) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1053925885017407512) (lf 8781505937789120135176) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1080947480969510936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 119852807913530) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 1103469878763061256) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 105562444922938) (lf 5682272796012252938260) (lf 253969)) (node (lf 103915460010125) (lf 1008892084881031196) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 8412697187890150195264) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 1103469879702585366) (lf 3219847) (lf 3219847))) (node (node (lf 810731505810817156) (lf 117656804573268) (lf 7305658333195195957270) (lf 810731505810817156)) (node (lf 3422871575) (lf 1026915279751970860) (lf 3422871575) (lf 3422871575)) (node (lf 69825364451359) (lf 8456405068) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 1130525563401519142) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 7379400274593406222360) (lf 7453277329477995986980) (lf 88521223348365)) (node (lf 14161584323) (lf 900818889976905780) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1117021358502264916) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 7453115184498247565320) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 85771235786780) (lf 6124985642184786214924) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8855491081263790243864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 1080987063388209210) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1103492968507588616) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 15436177466) (lf 7305604288900155785236) (lf 2214731789)) (node (lf 16040452263) (lf 8043744272225569259548) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 126456723128384) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 1130491477735243802) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 9060728916) (lf 7453376400973216923670) (lf 18143619768329)) (node (lf 136352328220824) (lf 8634040091381441675308) (lf 136352328220824) (lf 136352328220824)) (node (lf 17248821471) (lf 1053965465221333068) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 1103512761998884906) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 774702707247513624) (lf 8191264187117543702566) (lf 6375596055)) (node (lf 125907571876035) (lf 1053941275965423668) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234301610) (lf 1053959969005453398) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359091) (lf 6272568599774962565128) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 8191075019440519381000) (lf 286731)) (node (lf 123705863905425) (lf 7379562404179991855128) (lf 7453367415764194721854) (lf 123705863905425)) (node (lf 7896134315035445444742) (lf 9150666023434607001652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192090799) (lf 1117015861346893920) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7379382255801213173892) (lf 94567328809004) (lf 7010456379322219577356) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 9150395794262824747036) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101141137) (lf 8043681241621995257920) (lf 15101141137) (lf 15101141137)) (node (lf 25233924200) (lf 1130507969470382092) (lf 25233924200) (lf 25233924200))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 7453277320681902964756) (lf 10403094675)) (node (lf 132504104607917) (lf 7896017206044386557996) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 1026930672914825288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375385) (lf 1103489671583268896) (lf 3375385) (lf 3375385))) (node (node (lf 10805780617) (lf 1117015860944044043) (lf 7453250302382673575962) (lf 10805780617)) (node (lf 11732696719620923932702) (lf 1053936879261270060) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1876069) (lf 126458199195732) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 1103490773510832196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 83571944030232) (lf 7305676339897124077576) (lf 1335435)) (node (lf 12013838499) (lf 1008889885857775640) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 126457259556922) (lf 1646791) (lf 1646791)) (node (lf 202317723664432) (lf 136354877915256) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 81000833945388945089052676) (lf 98961684070411) (lf 7453277316283856453644) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1008911876090396736) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 1103473178103300116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801155093) (lf 119856096297036) (lf 8191048005539336503318) (lf 46732801155093)) (node (lf 98968060313746) (lf 8412580083304722071596) (lf 98968060313746) (lf 98968060313746)) (node (lf 696349) (lf 1053952272424058952) (lf 696349) (lf 696349)) (node (lf 3227941) (lf 1130514568150859812) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 15436177534) (lf 882793494874718240) (lf 18143888236565)) (node (lf 17248559295) (lf 8043645206227906461748) (lf 17248559295) (lf 17248559295)) (node (lf 135805726941383) (lf 1117015860944044116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 138003608305758) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 1116976278524854283) (lf 882780300735184904) (lf 4630814725)) (node (lf 15369281699) (lf 8634040080386325397528) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 128649974677562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1103473177297993736) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 9328754746) (lf 6493929535256949604372) (lf 1187979)) (node (lf 8707655931444491223180) (lf 1080949679992700956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134423) (lf 981890280339488832) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 1130494776001740822) (lf 3285391) (lf 3285391))) (node (node (lf 2080579607) (lf 123154362794068) (lf 7453250300183650320406) (lf 2080579607)) (node (lf 1396180759832051750) (lf 1116987273641558060) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 105785658228184424664121374) (lf 1053959967663112268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 1103478677137915946) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228692) (lf 8412417942723020161048) (lf 7453340379872779288612) (lf 846764701413228692)) (node (lf 15235342531) (lf 1008905279020564532) (lf 15235342531) (lf 15235342531)) (node (lf 13282196226605860028488) (lf 136347898544212) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3342697) (lf 5682263782215928414216) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 7231790286609372577804) (lf 581639)) (node (lf 15503581351) (lf 1080947481909264408) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 1053967664244621370) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 134699302060040) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 128652189450298) (lf 7010483405318030360596) (lf 3288604689)) (node (lf 35737416605713) (lf 8412724189696705167388) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950537) (lf 9150666030031676768320) (lf 16711950537) (lf 16711950537)) (node (lf 3178765) (lf 1130500273828397082) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685128) (lf 126458199195659) (lf 909809595080851478) (lf 1261025489527685128)) (node (lf 1414164371814629418) (lf 1035947772606103596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843361) (lf 126459138834508) (lf 1843361) (lf 1843361)) (node (lf 3440955) (lf 1130511270421233712) (lf 3440955) (lf 3440955))) (node (node (lf 18143888220177) (lf 8043591147639215128600) (lf 7453277332776530870314) (lf 18143888220177)) (node (lf 1026930679425286276) (lf 8412679166894570913844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 8412724223781565628506) (lf 15906726117) (lf 15906726117)) (node (lf 3252619) (lf 7305586267904576503816) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 9060384779) (lf 7305649318299359805448) (lf 548899)) (node (lf 1008911880453062808) (lf 8633941001194523066392) (lf 891817186803892286) (lf 1008911880453062808)) (node (lf 8486466157489704943750) (lf 105558753935418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994799) (lf 126459139047524) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 126455381057580) (lf 7010483400919983849484) (lf 352267)) (node (lf 10994736881380117200906) (lf 85767544586268) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159128375440) (lf 105558754033728) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056411) (lf 1103492968776024076) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 109960223096904) (lf 855765300040679444) (lf 12013723795)) (node (lf 16174686353) (lf 9150395803058917769260) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331868874) (lf 1117002666804412488) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 1130525562998865952) (lf 3522841) (lf 3522841))) (node (node (lf 50031738724379) (lf 1080989262411497479) (lf 8191210137324945391642) (lf 50031738724379)) (node (lf 12886466734) (lf 864790088797077556) (lf 12886466734) (lf 12886466734)) (node (lf 1603338648727339044) (lf 117656200593492) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539273) (lf 134703328591940) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1597603) (lf 83568521052171) (lf 7231916385199915925512) (lf 1597603)) (node (lf 12013887651) (lf 1080947480969445400) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 123151745384506) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 1117024657439916144) (lf 16175177905) (lf 16175177905))) (node (node (lf 95117487743109) (lf 1026919677798285323) (lf 855760901994168332) (lf 95117487743109)) (node (lf 97318390292645) (lf 9150449837458353291292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1080969471202066496) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1130507970007253012) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657363) (lf 15435661323) (lf 7231844335302459260950) (lf 86321931657363)) (node (lf 1387137825643986964) (lf 864785694911365164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 117653516222540) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1103512761596231716) (lf 3211559) (lf 3211559))) (node (node (lf 1946378261) (lf 128651921178730) (lf 909815092638990368) (lf 1946378261)) (node (lf 9445602264933595480224) (lf 900818886621462580) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846534) (lf 1080989262411497556) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 5460866824533992112136) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 810733704162213916) (lf 8781541966586139164680) (lf 13221568645)) (node (lf 15369347237) (lf 1035953268822147096) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 1080981565829988410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 1103478674856214536) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 119855827861562) (lf 7453160227091591118868) (lf 1433739)) (node (lf 11879702699) (lf 981870486714220572) (lf 11879702699) (lf 11879702699)) (node (lf 16577650887) (lf 1035953271506501696) (lf 16577650887) (lf 16577650887)) (node (lf 3350935) (lf 1130507970141470742) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 125351037141003) (lf 7231979443291280621590) (lf 118207768879251)) (node (lf 1581237) (lf 1008900880974118956) (lf 1581237) (lf 1581237)) (node (lf 122610245099727) (lf 1008926169741606988) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 1130511270018580522) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 6641602569237720039448) (lf 999889284209819684) (lf 2214846491)) (node (lf 1613893) (lf 1080962874132234292) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1035953272982896726) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3260783) (lf 7305577260705321746440) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 666609717644263436) (lf 1630343)) (node (lf 11208532105) (lf 774704902915325980) (lf 11208532105) (lf 11208532105)) (node (lf 1827023) (lf 131956831289402) (lf 1827023) (lf 1827023)) (node (lf 991351) (lf 1130484879725854732) (lf 991351) (lf 991351))) (node (node (lf 1187981) (lf 9060728890) (lf 8191075026037589147668) (lf 1187981)) (node (lf 1369129474381414416) (lf 1053968767111741468) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 136354475983048) (lf 963880277192048712) (lf 136354475983048) (lf 136354475983048)) (node (lf 3162383) (lf 1130514567479771162) (lf 3162383) (lf 3162383))) (node (node (lf 10268893333) (lf 126458468065370) (lf 6272613645666841002010) (lf 10268893333)) (node (lf 12953559197) (lf 1008900882987483180) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 128658296356940) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 134701986414640) (lf 3350935) (lf 3350935))) (node (node (lf 53328528744465) (lf 9150395792063801491480) (lf 7453340383171314171946) (lf 53328528744465)) (node (lf 1630279) (lf 1035947773142974516) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1053968771272491098) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 5903651732698609958920) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 702645114081869848) (lf 6272640657369000624136) (lf 1204357)) (node (lf 2617548835) (lf 900803493995544600) (lf 891820485338775620) (lf 2617548835)) (node (lf 57729259986953) (lf 1026926274868150330) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913600174) (lf 9150666049822886068324) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1400971) (lf 94567329153068) (lf 7453223273088327909388) (lf 1400971)) (node (lf 129204361715875) (lf 126454306652188) (lf 129204361715875) (lf 129204361715875)) (node (lf 131956429357200) (lf 1026926274868248640) (lf 131956429357200) (lf 131956429357200)) (node (lf 2105589) (lf 137998105378828) (lf 2105589) (lf 2105589))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 8191246162823429537812) (lf 7748434236364146507923)) (node (lf 434227) (lf 981879282807029804) (lf 434227) (lf 434227)) (node (lf 794715) (lf 981894678385999944) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 1130494776941264932) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 128658296627306) (lf 7453250305681208459296) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 981883680853540916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260036) (lf 1053962166686400596) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293515) (lf 134703462809670) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 1008889888743620632) (lf 7305766411889671651336) (lf 1409359877)) (node (lf 55528894275619) (lf 981868287690965016) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829174317131) (lf 131948912148538) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 1130484879457419272) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 1080962875944468532) (lf 891789699013197836) (lf 702640716170477700)) (node (lf 130303739125901) (lf 8265042150715703230492) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 8634040102376557953088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1157561459784024256) (lf 137998642249748) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 99516339626117) (lf 136348502523980) (lf 720658410730946582) (lf 99516339626117)) (node (lf 12685058213) (lf 900814491930394668) (lf 12685058213) (lf 12685058213)) (node (lf 69825498701903) (lf 15435726924) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 1130507971215212582) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 136348771008632) (lf 7010528450110397169700) (lf 1946329101)) (node (lf 5033746499) (lf 8412616116499787612212) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 131956831289428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 85767007469579) (lf 5534689831825006821388) (lf 11074183301)) (node (lf 99517413499013) (lf 1053968766843306008) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478159274122) (lf 1053962166686400570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056403) (lf 1103489669972656136) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 125351036928007) (lf 6051225691885624573972) (lf 1695919)) (node (lf 11745452199) (lf 1053928081825890332) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 1026926276613275712) (lf 135804653068439) (lf 135804653068439)) (node (lf 3547567) (lf 1130525562327777302) (lf 3547567) (lf 3547567))) (node (node (lf 117657878806662) (lf 131948912214027) (lf 855766399552307222) (lf 117657878806662)) (node (lf 2039989) (lf 1080958476085788716) (lf 2039989) (lf 2039989)) (node (lf 122610177982670) (lf 1117012562409111628) (lf 122610177982670) (lf 122610177982670)) (node (lf 3506485) (lf 1130514568553513002) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 774702704428941336) (lf 7453340380972290916390) (lf 2080595991)) (node (lf 55531042054213) (lf 981883680853753908) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962027) (lf 1080990368768327766) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 5682272789415183171592) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9739988966106397196292) (lf 94567328596012) (lf 7231799293808627335180) (lf 9739988966106397196292)) (node (lf 1450149) (lf 7379508363183486566428) (lf 1450149) (lf 1450149)) (node (lf 16040714443) (lf 1117021358502264890) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1130491476795719692) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 105562445021248) (lf 7453223277486374420500) (lf 1319057)) (node (lf 132503030849709) (lf 8855491083462813499420) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354475868312) (lf 126457259589704) (lf 136354475868312) (lf 136354475868312)) (node (lf 3293455) (lf 1130534358689366042) (lf 3293455) (lf 3293455))) (node (node (lf 10268893321) (lf 119855828156506) (lf 7453205266386399789082) (lf 10268893321)) (node (lf 1564735) (lf 9150611975841031946284) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 1080992560946430028) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 1130511271360757822) (lf 3473729) (lf 3473729))) (node (node (lf 87046201075363972919820304) (lf 83567984459800) (lf 7453376411968333201450) (lf 87046201075363972919820304)) (node (lf 12027664485213765386246) (lf 8412724202890844700724) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856929871) (lf 1080983765792981082) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 7010456377123196321800) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 7231844327605877866504) (lf 286725)) (node (lf 106113677893777) (lf 1080947480969297944) (lf 855780693203468336) (lf 106113677893777)) (node (lf 127008023060679) (lf 1026919679543509044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1648386740300103758) (lf 1117019166458445920) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 13490004101) (lf 94563100622859) (lf 6125012663782550487052) (lf 13490004101)) (node (lf 1400875) (lf 8412526031313100505116) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 900825483691229248) (lf 16174932169) (lf 16174932169)) (node (lf 206716307161192) (lf 1130496974353940492) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5570207763) (lf 1008911878976176192) (lf 7010528441314304147476) (lf 5570207763)) (node (lf 11879686289) (lf 7379508371979579588652) (lf 11879686289) (lf 11879686289)) (node (lf 6107586587) (lf 963880277192114248) (lf 6107586587) (lf 6107586587)) (node (lf 3211543) (lf 1130500274231050272) (lf 3211543) (lf 3211543))) (node (node (lf 10268876937) (lf 126458870685792) (lf 7453232287984164061210) (lf 10268876937)) (node (lf 4228341791) (lf 126455380951084) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 136347898544204) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 134702925938750) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 900803497418096664) (lf 8191102041038283653128) (lf 1335431)) (node (lf 6644097059) (lf 83568521478168) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 105561572507706) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713640) (lf 128658296520810) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 42333143932933) (lf 98965375254580) (lf 7453250294686092181516) (lf 42333143932933)) (node (lf 1053937981793255562) (lf 864776895999770652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151171) (lf 105561572606016) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 1103469879568367636) (lf 1941693) (lf 1941693))) (node (node (lf 29139004497941) (lf 5637767179) (lf 6272586621870053474326) (lf 29139004497941)) (node (lf 417811) (lf 94566456180780) (lf 417811) (lf 417811)) (node (lf 794701) (lf 1080990367828803656) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 1130507971080994852) (lf 3277089) (lf 3277089))) (node (node (lf 981870491076804746) (lf 136354878021752) (lf 7305793446681575456800) (lf 981870491076804746)) (node (lf 106115691421857) (lf 7379562419573154644020) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 126458870366292) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 138002266128458) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 1080947482513244184) (lf 7305793433487435923464) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1116976278525345816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979607107) (lf 123151745450042) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130491476527284232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 109955995090951) (lf 5903633724897170210836) (lf 647185)) (node (lf 130303739076749) (lf 1026906483658948636) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 8634058116775067467840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 1130491477466808342) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 117653516222475) (lf 7453232285785140805654) (lf 810733704834072708)) (node (lf 4228177943) (lf 126455380541484) (lf 4228177943) (lf 4228177943)) (node (lf 69825364418639) (lf 981902372551442508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 134701315325990) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 702645109854011416) (lf 792723701350400036) (lf 103914654638221)) (node (lf 15235326147) (lf 98961684267060) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 128651317035092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539301) (lf 8190984947447971807240) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 6272559594774731063308) (lf 73735)) (node (lf 1368103) (lf 9150638986443679940632) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1117015860944044090) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130514566271811592) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 128649974464519) (lf 7453178241490100633620) (lf 3288473613)) (node (lf 16040583343) (lf 8265123215508996046876) (lf 16040583343) (lf 16040583343)) (node (lf 15101255833) (lf 8855491103254022799424) (lf 15101255833) (lf 15101255833)) (node (lf 3260681) (lf 1130493676758532122) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 981902375571374166) (lf 8191246163922941165590) (lf 18143619751945)) (node (lf 34638576115755) (lf 963864886713696300) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321377) (lf 1080987063388209228) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 1130534359763107882) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 7379508360984463310872) (lf 909818391173873702) (lf 6375858207)) (node (lf 125907571875973) (lf 1080962874132299828) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 9150666042126304673878) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391859) (lf 6493929528659879837704) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 720650714149552136) (lf 548875)) (node (lf 123708011454617) (lf 864774696439644184) (lf 8191237178713918963774) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 1080962875072053300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 1053968771943579748) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1138699) (lf 963864887586111532) (lf 7305604284502109274124) (lf 1138699)) (node (lf 10994520700901422022666) (lf 810733703289798684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16174882961) (lf 8265042170506912530496) (lf 16174882961) (lf 16174882961)) (node (lf 2040055) (lf 1103489670241091596) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 105561572507655) (lf 792714905257377812) (lf 12013707411)) (node (lf 132503030833297) (lf 8043591158634331406380) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 126457259655240) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 1130512368859136032) (lf 3408153) (lf 3408153))) (node (node (lf 1319065) (lf 1117015862219309152) (lf 7010555466210603302938) (lf 1319065)) (node (lf 12886466734) (lf 9150666019036560490540) (lf 12886466734) (lf 12886466734)) (node (lf 57731139264549) (lf 1053959967663112276) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 1103492972534120516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 83567984181259) (lf 7453250292487068925960) (lf 1597579)) (node (lf 15235063971) (lf 1026904284635693080) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 109959619084346) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 9150666053121420951658) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017446539126980612) (lf 98965375320116) (lf 792710507210866700) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1035933477880987676) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1026926274868314176) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 1130494775867523092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 123154362794060) (lf 6125039690877872898070) (lf 46732801187861)) (node (lf 1482805) (lf 8633941012189639344172) (lf 1482805) (lf 1482805)) (node (lf 630813) (lf 9150666034429723279432) (lf 630813) (lf 630813)) (node (lf 3260709) (lf 1130525563267301412) (lf 3260709) (lf 3260709))) (node (node (lf 18143888236557) (lf 1080992560946429959) (lf 7453376406470775062560) (lf 18143888236557)) (node (lf 106115691323553) (lf 8412580087702768582708) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 123153758814292) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 1130534363252768862) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 1116976279800709144) (lf 7453376393276635529224) (lf 9463472261)) (node (lf 125905692565667) (lf 8855401009271242670104) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 131948912214074) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 1130494775062216712) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 5637619723) (lf 7010438369321756573716) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1116978477548535836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967038151) (lf 8412724209487914467392) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 1103475377260806166) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 123154631229524) (lf 8191120063133374562326) (lf 5838675991)) (node (lf 1396180759832051734) (lf 94566456328236) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 105785658223678075989245982) (lf 1080981565829988428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 1130500274902138922) (lf 3244337) (lf 3244337))) (node (node (lf 846764701413228684) (lf 1035913686402957336) (lf 855774096133701668) (lf 846764701413228684)) (node (lf 14161633475) (lf 1026919677798481972) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 8412697199984778100822) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 5903624711100845686792) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 7305577262904345001996) (lf 1122439)) (node (lf 1035923583015338118) (lf 1116976278928293912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1080989262411497530) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 137997836943368) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 131948912001031) (lf 7231844334202947633172) (lf 9731940489)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101141145) (lf 1080969472141819968) (lf 15101141145) (lf 15101141145)) (node (lf 3195149) (lf 1130507970409906202) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 117656804900950) (lf 8781559988681230073878) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 8855419034664868462636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821409) (lf 1053967664244621388) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 1130512369932877872) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732825) (lf 8412526029114077249560) (lf 792726999885283370) (lf 35736342732825)) (node (lf 1026930679425286276) (lf 8855401024664405458996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726061) (lf 8634085152666482901082) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 7453160220494521352200) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144651) (lf 7453223270889304653832) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 9150449835259330035736) (lf 8191264200311683235902) (lf 1008911880453062800)) (node (lf 1646665) (lf 963875879145439290) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796814) (lf 8855491123045232099428) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 614411) (lf 1053936880133685292) (lf 7305631306099873546252) (lf 614411)) (node (lf 96218878664867) (lf 981870486714007580) (lf 96218878664867) (lf 96218878664867)) (node (lf 131955221397648) (lf 963875879145537600) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105595) (lf 1130514566540247052) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 109956800512007) (lf 7305793440084505690132) (lf 14161207443)) (node (lf 132504104607889) (lf 864785690750566444) (lf 132504104607889) (lf 132504104607889)) (node (lf 1126021967331868826) (lf 109959619182664) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162395) (lf 134700912672800) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 1080989262411497483) (lf 7453223284083444187168) (lf 50031738740763)) (node (lf 1564846) (lf 900818886352912436) (lf 1564846) (lf 1564846)) (node (lf 1603336999258325028) (lf 1008926169741606996) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 1103512763743715396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 83572212531224) (lf 7305703361494888349704) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1116976278525280280) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 125351037075514) (lf 13490495625) (lf 13490495625)) (node (lf 17248952497) (lf 1103458883646619656) (lf 17248952497) (lf 17248952497))) (node (node (lf 95118293082253) (lf 1026919680415924276) (lf 7453367388276404027404) (lf 95118293082253)) (node (lf 97318390292621) (lf 864776898818342940) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933445) (lf 1116998268757901376) (lf 5704933445) (lf 5704933445)) (node (lf 17248952545) (lf 1103489670777962516) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626131) (lf 15436177484) (lf 7305631311597431685142) (lf 99516339626131)) (node (lf 169328347742228) (lf 900814488574951468) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034767) (lf 119852807913548) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 1130534359360454692) (lf 3227943) (lf 3227943))) (node (node (lf 1946378253) (lf 128651317035019) (lf 8781559994178788212768) (lf 1946378253)) (node (lf 1597507) (lf 900818887158333492) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 1117018059967332436) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 5534653800828964536328) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000375941) (lf 85771235573788) (lf 8191264170624869285896) (lf 10000375941)) (node (lf 12148056197) (lf 8855464059666025971736) (lf 12148056197) (lf 12148056197)) (node (lf 1053955576127045770) (lf 1008926169741606970) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 1130500272620437512) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 119856096297018) (lf 8191029990041315360788) (lf 1695883)) (node (lf 11879702695) (lf 1008892084881096732) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 8634103152771341254720) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 1103489670912180246) (lf 3449251) (lf 3449251))) (node (node (lf 83573018345606) (lf 15436144724) (lf 7305766419586253045782) (lf 83573018345606)) (node (lf 12953493657) (lf 1026915279752036396) (lf 12953493657) (lf 12953493657)) (node (lf 1008928926708973774) (lf 1026940568519524428) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391797) (lf 1103490771766001706) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 774702702684110872) (lf 7453250308979743342630) (lf 2214846487)) (node (lf 55531042021443) (lf 1116991671688069172) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098538) (lf 8855464093750886432854) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3285391) (lf 7453151213295266594824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 85771236130844) (lf 8781316788803793485836) (lf 1122313)) (node (lf 1450151) (lf 774704903452196892) (lf 1450151) (lf 1450151)) (node (lf 1958095) (lf 136354877866042) (lf 1958095) (lf 1958095)) (node (lf 8523800663) (lf 1103464381473275916) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 9329164346) (lf 720657311219318804) (lf 10805715081)) (node (lf 1369155862660481040) (lf 1080990364876013596) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 136354475983000) (lf 981894675969966152) (lf 136354475983000) (lf 136354475983000)) (node (lf 3211535) (lf 1130525562596212762) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 1053962166686400519) (lf 6493974574551758274586) (lf 88520954929289)) (node (lf 12685058221) (lf 1035953270164324396) (lf 12685058221) (lf 12685058221)) (node (lf 7181459523) (lf 131956831289420) (lf 7181459523) (lf 7181459523)) (node (lf 3375425) (lf 1103512762401538096) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293657) (lf 810731504266543128) (lf 855777394668585002) (lf 53330676293657)) (node (lf 47834058006599) (lf 8855419039062914973748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080994218402152620) (lf 1080990369036763226) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3473785) (lf 6125012661583527231496) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 774702708119928856) (lf 7010510420318724866056) (lf 1335429)) (node (lf 2885984291) (lf 8043681219631762702360) (lf 999906876395864132) (lf 2885984291)) (node (lf 57729259970569) (lf 126456722620474) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 1080989263351119972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 98965375107124) (lf 738667311682322444) (lf 1663115)) (node (lf 783720904639398026) (lf 1053928081825677340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 126456722718784) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1130534357749841932) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 126457260073032) (lf 891794097059708948) (lf 1220629)) (node (lf 3959857203) (lf 1026915279751823404) (lf 3959857203) (lf 3959857203)) (node (lf 745557) (lf 1035953272043372616) (lf 745557) (lf 745557)) (node (lf 3293467) (lf 1103475378200330276) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 131956831289351) (lf 7453277327278972731424) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 1026919677798334516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 1080983764853276756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 138001997692998) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 1026904286984699928) (lf 7453340364479616499720) (lf 2483101701)) (node (lf 55528894341157) (lf 1026904284635758616) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829040083011) (lf 136347495530554) (lf 58829040083011) (lf 58829040083011)) (node (lf 974899) (lf 1103464381204840456) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 1116991672695062580) (lf 909804097522712588) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1035937875927564316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1130534358286712852) (lf 3162371) (lf 3162371))) (node (node (lf 6641530511650192507012) (lf 136347495530507) (lf 6125057705276382412822) (lf 6641530511650192507012)) (node (lf 12685058197) (lf 94563637755948) (lf 12685058197) (lf 12685058197)) (node (lf 69825498701855) (lf 128649974677580) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 1103489671985922086) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 6346382606463792283672) (lf 7453250307880231714852) (lf 88521223397525)) (node (lf 5570650179) (lf 1035937877538177076) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 136354877866068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 7010393326728413020168) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 85771235721244) (lf 5682263784414951669772) (lf 13221666949)) (node (lf 125906229502117) (lf 1080990364607578136) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1080983764853276730) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 1130511267736879112) (lf 2056371) (lf 2056371))) (node (node (lf 927837190414745734) (lf 125351036928011) (lf 6272586620770541846548) (lf 927837190414745734)) (node (lf 12819226795) (lf 1080949679992766492) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 1053968769527660608) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 134700241584150) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 136348502523988) (lf 7305793441184017317910) (lf 1253401)) (node (lf 1581209) (lf 1116987273641623596) (lf 1581209) (lf 1581209)) (node (lf 1843297) (lf 119855223881804) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 1130525563669954602) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 8633850929201975492632) (lf 855775195645329446) (lf 4228112411)) (node (lf 55531042086981) (lf 1008905279020630068) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 1117019165787357270) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457393) (lf 5903633718300100444168) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 864785695783780396) (lf 7453160222693544607756) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 810733699934355484) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 128651317035066) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 1103472078054785036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1450129) (lf 105562176651328) (lf 6272640663966070390804) (lf 1450129)) (node (lf 12953460911) (lf 1053928083168247836) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 1053952271081635912) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 1130493677161185312) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 119856096591962) (lf 6272631660065350516762) (lf 10268893321)) (node (lf 4362592315) (lf 1026915281496997932) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 1117021358502264908) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 1130512370872401982) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919787536) (lf 83568521330712) (lf 8191264189316566958122) (lf 87046201075363972919787536)) (node (lf 12027664488512367419398) (lf 1035951071677906996) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69826572574799) (lf 1117012562812010586) (lf 69826572574799) (lf 69826572574799)) (node (lf 3219847) (lf 7305604282303086018568) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 7305631303900850290696) (lf 548869)) (node (lf 123705863938193) (lf 1116976278525132824) (lf 882802290967740464) (lf 123705863938193)) (node (lf 127008023044291) (lf 126455917822004) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090855) (lf 8855491120846208843872) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13490069641) (lf 94567328743468) (lf 6272586616372495335436) (lf 13490069641)) (node (lf 32438613270563) (lf 1035926880811122716) (lf 32438613270563) (lf 32438613270563)) (node (lf 16175079631) (lf 900825484228100160) (lf 16175079631) (lf 16175079631)) (node (lf 206716307161192) (lf 1103478675124649996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812127763) (lf 126456723234880) (lf 7453250299084138692628) (lf 1812127763)) (node (lf 16174686381) (lf 810742496027377708) (lf 16174686381) (lf 16174686381)) (node (lf 6107521051) (lf 981894675970031688) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 1103486373048336416) (lf 3227927) (lf 3227927))) (node (node (lf 1253525) (lf 1117015860944044039) (lf 6494019610548032061466) (lf 1253525)) (node (lf 8523341883) (lf 8855491092258906521644) (lf 8523341883) (lf 8523341883)) (node (lf 15772442819) (lf 981902372551442516) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 138001460822078) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 900803497686532120) (lf 747672311913824264) (lf 1597575)) (node (lf 11208532131) (lf 963853888912982040) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 109956263641146) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662138928) (lf 1117024664419238000) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 42334217805837) (lf 98961684070407) (lf 765688909446594572) (lf 42334217805837)) (node (lf 1417261) (lf 8043645193033766928412) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 963875879145603136) (lf 5839151123) (lf 5839151123)) (node (lf 1153058959936815292) (lf 1103472078591655956) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 46731190542357) (lf 9328820300) (lf 7010456384819777716246) (lf 46731190542357)) (node (lf 12148170915) (lf 864785691555921964) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 1117019164847833160) (lf 794653) (lf 794653)) (node (lf 3178789) (lf 1103489671851704356) (lf 3178789) (lf 3178789))) (node (node (lf 119857170497674) (lf 15436144766) (lf 7453367399271520305184) (lf 119857170497674)) (node (lf 12953575601) (lf 864790089602433076) (lf 12953575601) (lf 12953575601)) (node (lf 131407143526567) (lf 1053965465221333076) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 1130534361910591562) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 1116976278524854279) (lf 7453367386077380771848) (lf 2483200005)) (node (lf 11611185315) (lf 83571340115992) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 125351037141050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1103472077786349576) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 109960223064122) (lf 6124994653782087483412) (lf 647199)) (node (lf 6936768500368374268044) (lf 126454306799644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419007622332438) (lf 8855419045659984740416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 1103472078725873686) (lf 3252619) (lf 3252619))) (node (node (lf 810733705035423876) (lf 117657073008724) (lf 8191102048734865047574) (lf 810733705035423876)) (node (lf 7986274327) (lf 1053936877918847020) (lf 7986274327) (lf 7986274327)) (node (lf 69825364418591) (lf 1026938369496236108) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391789) (lf 137999850209318) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 702645110390882328) (lf 7231979450987862016036) (lf 103914386137229)) (node (lf 13624729795) (lf 963869282075770932) (lf 13624729795) (lf 13624729795)) (node (lf 1621361844068098148) (lf 1117024657037197396) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178857) (lf 630578721601978376) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 963856091493089308) (lf 6493920523659648335884) (lf 188423)) (node (lf 161630826807302) (lf 1053925884144992280) (lf 161630826807302) (lf 161630826807302)) (node (lf 7449731147) (lf 123153758814266) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 1103503963624030216) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 128651921014842) (lf 6272613642368306118676) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1035947771532361756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711868617) (lf 9150639008433912496192) (lf 16711868617) (lf 16711868617)) (node (lf 3293449) (lf 1130494776270176282) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685140) (lf 126458199195655) (lf 891795196571336726) (lf 1261025489527685140)) (node (lf 34638576050203) (lf 8265123224305089069100) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1117015860944044108) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 1130507971886301232) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 810731500911099928) (lf 8781559997477323096102) (lf 1318945)) (node (lf 125357748953282) (lf 1116991671688134708) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444022773874507946) (lf 1080981566769725526) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3424627) (lf 7010438362724686807048) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 7010501413119470108680) (lf 286739)) (node (lf 864779649611399312) (lf 864774696976515096) (lf 882809987549134910) (lf 864779649611399312)) (node (lf 8486466154191170060422) (lf 900825483422728250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 1080990369707851876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106507) (lf 981879282806915079) (lf 7453178237092054122508) (lf 106507)) (node (lf 10994736873683535806474) (lf 864776894657544220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16175079569) (lf 1035937878343483456) (lf 16175079569) (lf 16175079569)) (node (lf 2105593) (lf 1103490769752735756) (lf 2105593) (lf 2105593))) (node (node (lf 14161191059) (lf 105562445430848) (lf 7231979442191768993812) (lf 14161191059)) (node (lf 12953460881) (lf 8412526040109193527340) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 1053952271081701448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 1103492970118201376) (lf 3424537) (lf 3424537))) (node (node (lf 1253513) (lf 126459138834439) (lf 7453277323980437848090) (lf 1253513)) (node (lf 1573055) (lf 1080958477025542188) (lf 1573055) (lf 1573055)) (node (lf 57731139018789) (lf 1080981565829988436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 1103503967650562116) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 83568521052167) (lf 8191120055436793167880) (lf 1335443)) (node (lf 11476983971) (lf 126454038364184) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 5637767226) (lf 13490512009) (lf 13490512009)) (node (lf 17248952559) (lf 1080992561886003306) (lf 17248952559) (lf 17248952559))) (node (node (lf 81000834017453136398098442) (lf 963869285364187188) (lf 7231979437793722482700) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 126456722784320) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 1130496974890811412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 83417800140907063963435012) (lf 123154631229516) (lf 6493974572352735019030) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 8855301941074556616748) (lf 169328347856932) (lf 169328347856932)) (node (lf 12839366270349736509468) (lf 1080973870188331080) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309861) (lf 134701181108260) (lf 3309861) (lf 3309861))) (node (node (lf 2214830107) (lf 1080992560946429963) (lf 891800694129475616) (lf 2214830107)) (node (lf 141300197744801) (lf 8855301945472603127860) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 126459138834516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 134706147213416) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 83571944439832) (lf 8191246156226359771144) (lf 10000343173)) (node (lf 12148121765) (lf 1035947771263926296) (lf 12148121765) (lf 12148121765)) (node (lf 129206509461699) (lf 136347495596090) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007219) (lf 1103475376321282056) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 9328820282) (lf 7231799298206673846292) (lf 1433745)) (node (lf 8707709974640019669132) (lf 85770363306012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716439) (lf 9150593972437638709312) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 1130496975025029142) (lf 3318163) (lf 3318163))) (node (node (lf 5838725143) (lf 125351037140999) (lf 7010555464011580047382) (lf 5838725143)) (node (lf 1396180759026647062) (lf 963864884029325356) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123710025195735) (lf 1117010363385823308) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 1130507971483648042) (lf 3260721) (lf 3260721))) (node (node (lf 846763051944411276) (lf 9150287705672744402968) (lf 8191246171619522560036) (lf 846763051944411276)) (node (lf 15235375299) (lf 126455917412404) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 1035947775424675926) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 6493920521460625080328) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 1053928084040663068) (lf 7453151215494289850380) (lf 1237127)) (node (lf 11879637157) (lf 6641602571436743295004) (lf 11879637157) (lf 11879637157)) (node (lf 1695947) (lf 125352782102586) (lf 1695947) (lf 1695947)) (node (lf 8523817079) (lf 1130534357481406472) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 131950724382778) (lf 7305631310497920057364) (lf 10805715085)) (node (lf 62125695672337) (lf 1008892086894460956) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950489) (lf 1116998269160849472) (lf 16711950489) (lf 16711950489)) (node (lf 3244301) (lf 1130511268944838682) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 1026940568519524359) (lf 999881587628425238) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 8634085127377715462188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 1117018059967332428) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 1130514568956166192) (lf 3522875) (lf 3522875))) (node (node (lf 53328528777233) (lf 1035926880542687256) (lf 7231979454286396899370) (lf 53328528777233)) (node (lf 125357547602052) (lf 8265123228703135580212) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 1008926171754922074) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 8191029983444245594120) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 136348770959367) (lf 8191093033839028895752) (lf 1106053)) (node (lf 1008911880453030032) (lf 864774699795087384) (lf 909831585313407038) (lf 1008911880453030032)) (node (lf 57729259987013) (lf 981890277923356730) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080995317913796782) (lf 9150639028225121796196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155211) (lf 1116987274648551468) (lf 7453205258689818394636) (lf 1155211)) (node (lf 129204361732267) (lf 1008892084880883740) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429406352) (lf 981890277923455040) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056429) (lf 1130525561656688652) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 109960223162440) (lf 882786897804951572) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 94563100737580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331803290) (lf 963880279876485192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195163) (lf 137999447556128) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1117018060974129252) (lf 7453232291282698944544) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 98961147248692) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 1026940568519524436) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244363) (lf 1130514570432561222) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 963853892201398296) (lf 7453277314084833198088) (lf 1089541)) (node (lf 8338730055520019054755) (lf 83571340050456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646729) (lf 15435661370) (lf 1646729) (lf 1646729)) (node (lf 1153054011731837104) (lf 1130480481410842632) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293049477) (lf 126455917895732) (lf 882782499758440460) (lf 95118293049477)) (node (lf 103915460059301) (lf 900805692481929244) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933397) (lf 105561572671552) (lf 5704933397) (lf 5704933397)) (node (lf 17248952513) (lf 1130514567077117972) (lf 17248952513) (lf 17248952513))) (node (node (lf 86321931657349) (lf 128652189450316) (lf 7453205264187376533526) (lf 86321931657349)) (node (lf 12148170917) (lf 900814489111822380) (lf 12148170917) (lf 12148170917)) (node (lf 69825498701915) (lf 123151745450060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 1130496976098770982) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 128652189614186) (lf 999887085186564128) (lf 18143888187405)) (node (lf 4765294659) (lf 8043681235024925491252) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 125352782102612) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211615) (lf 5682227753418909384712) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074117765) (lf 864776894657298439) (lf 8781559980984648679432) (lf 11074117765)) (node (lf 15369412773) (lf 9150611964845915668504) (lf 15369412773) (lf 15369412773)) (node (lf 1053962173398212746) (lf 1026940568519524410) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023603) (lf 1103486371437723656) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 123151745236999) (lf 675621314945531924) (lf 1433735)) (node (lf 12819243183) (lf 1026906483659014172) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 8855464081656258527296) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 1130512368188047382) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 15435726859) (lf 7453340372176197894166) (lf 963853893275631750)) (node (lf 16711688373) (lf 126455380607020) (lf 16711688373) (lf 16711688373)) (node (lf 123160269373646) (lf 1053962166686400588) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 1130512369530224682) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 7379472332187444281368) (lf 7453277330577507614758) (lf 4228128799)) (node (lf 46734412161093) (lf 98964502839348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 1026938371241181270) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309935) (lf 8191020976244990836744) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13745036271621) (lf 810742500255236140) (lf 5682272791614206427148) (lf 13745036271621)) (node (lf 11879637129) (lf 1035922482764546076) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 15436070970) (lf 13893198023) (lf 13893198023)) (node (lf 1040503) (lf 1130485979237498892) (lf 1040503) (lf 1040503))) (node (node (lf 1187977) (lf 900825487919087680) (lf 6272631656766815633428) (lf 1187977)) (node (lf 1369155863667154960) (lf 1117019161895043100) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 136353804779672) (lf 1008916274136842312) (lf 136353804779672) (lf 136353804779672)) (node (lf 3244303) (lf 134700510019610) (lf 3244303) (lf 3244303))) (node (node (lf 10805780631) (lf 1053962168901124186) (lf 7010483408616565243930) (lf 10805780631)) (node (lf 12685058205) (lf 8634103141776224976940) (lf 12685058205) (lf 12685058205)) (node (lf 7181459491) (lf 136354877866060) (lf 7181459491) (lf 7181459491)) (node (lf 3408193) (lf 1130534360165761072) (lf 3408193) (lf 3408193))) (node (node (lf 87045020344130017658339344) (lf 864774695634288664) (lf 8781505956480817807402) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 9150566944242804670516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 126458467958874) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 6272586614173472079880) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 810731504870522904) (lf 7231871349203642138632) (lf 1597573)) (node (lf 6644080675) (lf 8412616101106624823320) (lf 909835983359918150) (lf 6644080675)) (node (lf 1477237857281687620) (lf 1053947873035026490) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1076488969238724782) (lf 1117018060370149476) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 900818890580885556) (lf 7453232280287582666764) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1080949679992553500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 1053947873035124800) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 1103464382010146836) (lf 2105533) (lf 2105533))) (node (node (lf 29138736029715) (lf 1117002667811340360) (lf 8191264177221939052564) (lf 29138736029715)) (node (lf 3557187603) (lf 126455380394028) (lf 3557187603) (lf 3557187603)) (node (lf 745549) (lf 9150611991234194735176) (lf 745549) (lf 745549)) (node (lf 3178785) (lf 1130496975964553252) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 131956831289355) (lf 7231979448788838760480) (lf 120407060603027)) (node (lf 175926223028256) (lf 1053941275965210676) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 1117012562409111636) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277139) (lf 1130534361642156102) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 1026904287253135384) (lf 8191210127429340741640) (lf 4630585349)) (node (lf 55528894275589) (lf 126454038429720) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 8456339514) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1130485978969063432) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 1116991672963498036) (lf 8781559983183671934988) (lf 774704907479523466)) (node (lf 103915728511117) (lf 85767544733724) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470535) (lf 963875881829974080) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 1103466581167652886) (lf 3187075) (lf 3187075))) (node (node (lf 702645114753925252) (lf 136348770959436) (lf 6493992586751244533782) (lf 702645114753925252)) (node (lf 12148056213) (lf 963864884029259820) (lf 12148056213) (lf 12148056213)) (node (lf 69825364451415) (lf 131948912214092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 1130512369261789222) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 702645108646051864) (lf 765702103586127908) (lf 88521223397517)) (node (lf 13356277955) (lf 8855337974269622157364) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 15436070996) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 85770967351324) (lf 5903624713299868942348) (lf 13221798021)) (node (lf 125905692565637) (lf 1117019161626607640) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996941) (lf 119855223881786) (lf 5167996941) (lf 5167996941)) (node (lf 1859795) (lf 1103490769484300296) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 125353654517818) (lf 6493947549655459119124) (lf 1187857)) (node (lf 16040452267) (lf 1116978477548601372) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1080990367291932736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 137998776467478) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 136347495596043) (lf 8191237156723686408214) (lf 18143619768341)) (node (lf 2040001) (lf 94566456393772) (lf 2040001) (lf 2040001)) (node (lf 6510338081) (lf 1026943867054456908) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 134701583761450) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 8855211858086892765208) (lf 7453367402570055188518) (lf 6375596059)) (node (lf 55531042021381) (lf 1026919677798547508) (lf 55531042021381) (lf 55531042021381)) (node (lf 9224444023324234498250) (lf 126458199523414) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3482023) (lf 6051207670890045292552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286599) (lf 675616916899020812) (lf 9740205138888510980100)) (node (lf 1351817) (lf 810733700471226396) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 1117024657037197370) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 1130493675819008012) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 105558753935371) (lf 7453232284685629177876) (lf 1204243)) (node (lf 16174686383) (lf 9150666010240467468316) (lf 16174686383) (lf 16174686383)) (node (lf 6376087635) (lf 1080973869248512072) (lf 6376087635) (lf 6376087635)) (node (lf 3195157) (lf 1103473178908606496) (lf 3195157) (lf 3195157))) (node (node (lf 1253527) (lf 1026943867054456839) (lf 6493992588950267789338) (lf 1253527)) (node (lf 69823350956091) (lf 1053968768185483308) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 128651317035084) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 1103492972131467326) (lf 3547567) (lf 3547567))) (node (node (lf 88521223381137) (lf 981868287690752024) (lf 909820590197129258) (lf 88521223381137)) (node (lf 12027664488512300269574) (lf 8855446060660679245876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324303) (lf 1035953273653985376) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 7453178234893030866952) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8841335319812e4b0498c9349837e3c129a2c6cb26864c6c79c80690d264bfc74492cb011e3d341c79345269203241ca80d301b64b04782934d1da24c640f192ef1ee208242ab534d8d264cec77581df24923dc2960c1d303aa3bac9608ed0a69713642ad5349844201a437b93478d8e1cd41335345871e3a2407183a91e094d0e349869108ce11ac9a0cf6f24f23db299fc0fb267b15ac10b533b81324b0299cc693266f15942ab5335a4f23e62999cef124f23bca998c0a905e61bb4997c7fd0e954cb604e932b88de0372994c7eb0e0d4c9e34b86950c6d4c9638387eb0ded1d463678750a647001c1fc40098d261a4417992bf0e920024033806b0d7e3b3c76b873d24f20a3c2e88ed8a64302440498ee8a63f015c98ec09701794c6e1708394a6333bac0ed8ed0a62f3ba40ed8ecea56b025c0e192b4a62b1fec381453380ce14ca989c067007a039c0b192b980f6032495c86dea60b188c7b052c78faa1c6a961c69126251b2e34c86970d221b2c9828097258e4b0c17092ed05924c4e11782a4a60710941f552c3a58e1b2c34c869726064b0c78c92f505924c4616e8394a6071b2c9818f7705ae0c0c1c85303a58e3d2498280970d960a9c34c86970d220ba416482dd054a00bc9568efb01224c0c98780eb25d23c62981c2dd0d224c1404b82a5004a4c0c23080dca61f01a4986d2bf25cf0e5c1c752c7a60a4b1c0d4805726064b8e04b80ba837f06fc97752c7a58e4b9c98286cb05723d941ca82e11e92088406b82bd1eee0e3c1cb92e2a6171fec3985309874e0e42983c7fd0e2d4c1636592ff05ae0e4436583a725ff1a6434b8691059a0b4404d82dd25fd4c0e36586990d2e1a4406580cf07220c2407982cd26030b4497fc22905494bf63fd8782a5f7032497cc71725ef1ff437a52f585ae0eb41c852f38e3e07e2978c0c925721c7a977c6930132068a95bd2b7035a025c74e46cb8d96035c1ca52ed874e0e3a975c6bf0dbe01ea974c3a907211b2e36583948a67041c06486f30dea1bdc35f86c30d8e1c7c38b870703f2066429981508d971b2c9658f65019e034c17082d71e923ddc11082a905563cd474e8057017206a41c7839707523c6497192e784fe39ba971d2e302ba05940b18ebd1dc24b960848154a5c703ac961806903ee1c7c970c6bf0e62099a96dc7090faa1cda968c7030ff61b7a964c72111231ff437f46cb871e0e5c9658f650d264b44448888f2592024c1ca80cf01b60b5c7bb86cb1e3249247d692b3257e03940748e9d1cde4b5e026925ea5a34b2c9688f64a5971a4404d92caa5a30e3c1cb92c90d26024c9688fad072a033c06980db05c20b5c7a48f7700d24b6a968d2d725a20e5296fc09725bb013405e52d18d261a4406980db25824b4296bc38f25ae3eb4770806725921a4c1cb8395019e034c06d82d705ba3ddc7b2809325b71b2c9248f18a4c7027493152d79dc2019c95992d7012a142c77d838f072e0e5404c869303464b2406780db05ae3ddc36592bf1e3203940df8e9ca5b31b3c39c52d78d261a447d3809d0a023bec96ac1a700624b4e237845aa5a33bec28584571f4d4b3e40287cd8ffe1f32966c73901921b3c37d52c18d264b02965c2dd05414b2696192c79e324b161d4838ea5871a4c0e981d51df63b8404c92c18222069a95fc2f3257b032495dc74925731fec37946cb8d2603ac17987490e9e1afc36586f30e4a03249598fad0aae15740fd81a9256e068c77d52b7835206ac0d68ebd1d3a4ad602a80b8a5671a4c348846908ca4ac67cf92791f4d1f7606783948daf1b5c3ee52afa4621a12956c693255702640d352358cde48d23b2c2e507211b6e36d8764a5174a2c3b346d98db21fda954d2950dbb1b7440052a78cde1aba942d2850ecd4a9618e92a38d124a86198929f8fde1d563ff87548dab1fc436a929d8ef20e7236ec6dd0fda1a2294dc3770d4d4a663378688a52f1b743ba52958cee1aba949c1f5073d4a4636e8775073d4a3e1cf834d0eea1d7e401875e8eaf1d5c1cf86d50ef14a36400928b90061d4a944c31b06614a1e0a6834c8fcf1f9c32247118db21c42942c8030fd94a0e36a876306991eae40187aa862b1fcc3ab4301862a0c0406e528185ba0a7293fc2f103e20e8224dc2db053d124624880d1093549f633b8383069549ee00d803107d10ade11482b70539135e26c84d7023549461e39250a4f3027423b83c708b549de6b58d750b7e35da93acc35187a16fc61d527385ea1cc4938c7fb0e9149be23e84d90aa949b61b886a6a4d70344108526980e6103433f840aa4cf1f54384422d81aa036401a422b845608b4332526580e611dc205526388f2116a930c18d09f5497e03680fb0316497621b808aa4b7120406e524581ea01b40c59244a4b313f4924924e8f6b1fec3da52578ace11cc24c52558d2231f2929c0f9062d494604e847708a515be2b786a6a49f39942858e68a48702741e09242a49b11c4925c073084a0efc20652498ace11cc2ab524780da03dc922c4330115490e2378452a48311c4216840aa47f0dcc353523d85be0a8291dc22f053948e63438593246f1fbc3e0c7ff0f81122e2d792248907120c24580dca46b1a1c919c6ad24631fb4917c803100148b63388688a45719cc344522985da18aa913c32106fa0daa912c22f05b609b2158c2ed0561) (ReplayFast.packedGroup 6 0xb7415082a525d20a9c0178ec5255a03ac76081d3261d4e3e2e88edea71b1cfc99782f49dbf1a5c34a86910cb2194431b85b51dbe4e2e3118e209cff0aa473f5361807601ea986d31b261a4d829c4c31d25434a84343530d8d964c6c96081951d96019c233809501d6075406486f30d7e1d247a3862325ce0bda95ec7fd0dd92bce95e82f4935b03949a28e808fa3025c4d646cf9d222b9c74b46c381e614f602b80b8832b4cec36592c126361a4c348819524f22b9c29e93111e6e3d747748f5b08da0254367806915ce3d740ef86c326191b3e03780df01d603a40728f031ca21b3c74246c395ce3d7428581df012a01a499d82a70d86032406f80e901ca39447429387085a4dfa361c2a7012a01a437a86f70d861b1c38b87950e6a099c00780130fba0e540cc844701a606a405380bf1d0914f60ca8ae726761b2c960931b0a7a1f442e893391dce2bcc7a15339812601a4110934d051e1ccc5bfc7fd0e7d2bce365931b2582065429e87d10ba21a4c34886590ca2142c4bac5b51be51f460498ae70d221a4c93c933b00de3bcc7a08fa103be11b498780df01d603a40728f111cca3a54367c175009a10b4045453d81262b9c348869324f24cec15382a905561b3c31182ed05de14f47798f411f42077c2a1c069269a11b4966453d8d261a442e893390a7a01a45bf89748a7b119c2e8933901262bcc29e86c70e6a4d347a3453d812e1a4c34886f70fa2032430281df0a7a07642a18ee51bda3b8c662805701e6082405c53399d2e3cb4795c09700ae26b607980bc8d9f2b9c99d86cf08ce174430087d10d8e1cd44d68f431c4b01a49a649ad8d2e1a5431b86930d2226b46fc934d16ff142c77346cf85560aa4153809315ce1a4434992791d2a3d047958fa100d24d3402b846d0e661cd436186c70e2e1bdc3e8860105121b3a573c47d26711b3e04b86910d2649e499d8ef301e611c405c933903523e8423681df0192065c07581031e224ad475b4195a6761b2c960931b0cb219442de8ae716fe025c36782a70552065407993451c4a17449c08f2a9c4b4d7c9b386930d2237cc30087d10d8e1cd49a68ee70a0e3d020cac2a9054e024c9b386930d22188c9c182ef051238946f985fd01e64e2406481951df14e2604b93670dee1b1c39a934d1e364e0602b80bca69f1a449a78e208d9f2dfc573809326364d9c99d86cb0d9e3b9c110934d0e661b0c39f828f0ba24d1477953778bf237da982c0db07291b3e5738b7f0d9e4c6c9b386510cb216f499d86cb258203cc9a29327260a4ddc9c0937f24e54dde3118fa4a60b1a4c34885d10a0e37ca939cf411cca4d34074927296ff2b9c98d93670ca219642de933b0d964b0434c92ff260a07349bb938905560e5406d8b7ea713024c7408e791cf64d3407581d325992dfe349869111262dac58f8b7f14ee17440c984571de54dde349869108c24d7c9b9c09d08ad4c163ee938a9ea71a445bf8b850bf22e02579c0931d0239e474b937326992b9e98d93670ca219642de933b0d964b04349930526223cdc7ab8e5108d603a49bb8e8500721e0c20c8f5324863d6c57380fb27152b9e7428ee926421a643498691039a3c0c0d6938915e610fc573538ba67601bc34c81790ad6084497281cea713074c0d680c901561bcc3fd86eaa6ef4e2498293111ca23d5c04b937708323d4c079805901794e2698293111ca23d5c36786990d2e4bfc164825326ee015c20c83f11ea54c1698886cf2636194432c85bd26761b2c96086970d2a3ba407b937f260a18dc9c05387812e013405c538594ee2a1c11e8af0a7071a4463b85f918e14e063498df518e6064c57a537f80de1a649be808b02ea05bc0e5537d8d324de6026804f039d1b3e98d93670d964b0420a937925fe4b2c3678e851e6e3d5c072846b0f0610dc728478380724c8c03f82670dbe004c35f878307f11b3e99d937925fe4b2c99084152636194432c85bd0d964b043498691086e1b3c9bdc09d08de115a9bcc4152636194432c85bd26764b04365843726224c849bb86cf268b11bc9a246cf8d261a449af86cf01d603a47228e411cca49642e88df2a6bf119c2358f968d9f4d9c34986910d9e3cfc7788f97269a174439a8c711be61b1c0ca936e8d9f4de49a6873926461b3c732878b26bd4de634986911dce3d042e883bb18e237cc1fc81950da71e3406486d30df94c8e39887390d7e1b3c36f878b26454dde98d931126ce1b2c9608f371eae394423580e9072a036c9a28f5b07760fe43c1878b0d7e1b3c36f873900fe4dd60028266a6e71cd40ef93718d8e4dbe37b80c8a6db032437986f70d7e1b1c36f878726474c8c03f536b8fd61e1a9b4c7390f761e2a9b3c06900d63cfa9b2c26704320a929b1d2c51e254d869628f00a6bf0eec1fc535d9eda4d6e1dd83fea6b30a3c9abc2a701794d1604b86930d22115a960d2c1268a39540739355a58a3c129a9c1c3041d4d169a293112582037c02680970d321a5c9a5c27f26954d3e1448c72a6970b2405e53198776130c1ff52c1a68a025c98d8f390d964d4c9888f4d072a036c9609319269d4b0611080692582099a99cc69326954b0699d8eeb268601a439a86c70dee032496081df1e0a4ce47b853538d2202440498eeb1e9a4ab416e9351805e0a929a7d34300d2032437b86c70e6a0e5416e8f4d269b)) (q (ReplayFast.packedGroup 6 0xd4c9d848eb85d2495432486590d2e1a4413a827b0b3a31ac4758c1f06be0d4c1888c7b173e3cc463c48eba6760e0c1ce8ed31e761ddc1a18755274523961b292550d224eac47588e51ece4e049d8c383183d4e061538f1f1e9a4cec7688f670d321a541d993bd068a09c479c48e5854e3c7c34886990d2a239460f835f06a60ecc63d8b9f063606fc73f8239277123a694f832e91cb49541c182eb054e3c7c99d869111d223947698f4f27860aa41558f3b1e4a3a2c110827f275a0a4c72c8eb30e824ebc0b087eb0dc601ea475ceeb06ca1a4447582a72702033c9d88ee505520abc7748e790546007405e53b186ca1a4447582a704e24ec4773869111d223943638ee8a7031a441b288e911d6239415382a11dd20aa477282711dce1b1e11082930d8e1d0229cc6750a721aba77ec31d065d0d961b293810ece200c3a982a706423bf49d58f1f1e9e4e8c79d93c384e209d479282a91ecd4e8e9d582a71e3e3d3c04993a305520ab47b38e8b05023964078933b1da602643498691034e06fc01180311e120754989846101ba116c16c93c19f02119c7c44f1f81321a4478f53a381320a9c3488f25065e09fc13d8e591ece4e8c74582ab1e9e4ec611482a2a74703a49d7933b1da64eb4759810102c23d1c9d193b09dfb0d949d58eec86cb0a9c348836506420e1c1be89b7136633a477e8ee9054600bc1178ee7068a0d740aa8ec09dfb1a444db82a727760d4c6048efd1e3f0a8c01792ac9dfb192432c86970d223bf478f53bf84320a8a9c0d3b306ca0c841b7436586ca0dec15386990d2a1a441c3837d136e33a49df827b1dd60ecc1558e7901de4e029dfc6490cb21a5c3488ee506a6302477ec23d0b3a38621b2c3650d220e1c1be8ce927763bf2798c23d0b7e3cc277ec69106ba299c1a98c092676026432486930cb21a5c0d3810b277a167470c823d1d523bf29dec285076206fc73f8e89055a3c8a9ddc2390d220d7c1a98e3118124ee619793b78eba1dfc3fc922aa76b0cbc3ae877f0ff21a229d9c32106d94ec604c8693275a3acc09781a903454eb604c869327594ebe04c8693007200ec7458eb3275b042c0e081a4a7570e549d4c2e505ae00229d3c321070e0db29d2c0ef256920064018801254d4e8e37f87fd0dc14e8618e836d0ece200c3f68686a73f3ba42e88ef2a49f493c720539d8cb21944348939b8b72187a9cac47501b91afe23484650d7d4e4e0769386a71f042c9564ea99d52057c764538b80de05529b8c2e507294d861748008a6a706241d480f5041d3e7618e8f9ca69f032497b873ea5831fec39e4e7fa58239fc742531782c601ea97fc6930d223d6c93c8f56a5bf1fac39a52cb81d2039471b52c1855e0aac78f52738e463d4e3f586e29e8f01a49b04a5b8ba23d024d6c16303ed1e0e349869108ce11ac35fcf4124f23cfa0cac69303290026004838e832b12f4261855b1e85002635f931b25be3d0436592c1032a4c4479b80930d221a4c93c8f3f08d6194432c85bd135a3b2c52d86970d2a0e5c1d48f0103aa002431b8f470512188c63946bf80d2296c96f81950d964b0498d86970d2a196432893950d7e09fc31b85b50f063b647328fa50c4629740b18f1125d20b747ad934f24e51e0e13f87831ea64d1497f4f9d865e4a2c1b6499f90061d9a3c1c6910d2649e49888f9d0f06188c9c182891ec11e0e9ca80691c52267c52e934f0bfe39447ab8ecf1ec24c5c0b0841b1e063abc3c192e907523a1406793528d7f4b7c960931b0d961a6434b86950cb2194431b85b50d7e3cc4988862305923c7c9a78f528d7f1a5c14186990d7e4c4416492cb0c463d841548f52a59702745c082a9055e3a1407692dc8d7f086c03486990d2e3e9496582671ea6188c39882c90d7e0b743a492e905ea03ac78852cb854e0aa49658f5a9f3b03a407293451c6d296e52d838e9dbf0b741c84a5b832a3b7c52d93111d9d296e76f92df25824c6c36586930d2219643288f9d24f216f4348869324f20274033939507520e5406d82dd08b63d5c7818031076a11ac07581d5255a296c0a683ff0f0e4c849b84f9da6223d6a76fc09325be0654960931b0d961a5c34a86930d22196432883a90c6e16d49c78edf27164e4c0ea8fa501d64e4493c846b1f394e6634993978d224dca9c7c69127163d1a986c0eb01d2391296fd2c126361b2c96f85d1261a03ac1c783a927254c3636592df0ba24e3c9868467012a4b0498d939103aa4e5c9c983a90d2e1a5434886590ca218dc2da939905da38829ccc69119b94e5e110828f0e7a1afc3a492e705e54e561ae838ea7271a5c34a86910cb2194431b85b527163c5a9c8c06926eb032437b86c78d8e1cd49a6530fa53e1a1a96fd38f261a01a43658467012a4b0498792cb25be4b1478181d501921bdc3638735262e394413f8f1f0436099a98bc06903aa032437b86c70e6a1bcc35f86df02c64dd403d52dfa596037c07480e51ca24b7c742530fa71e4c3403486cb08ce02540ca92c10d321a5c15392ff261e0b2413f8f611ca2188c0748af303aa4c5c0df8f02a61f4bfc04b82a7271e4c343658467012a4b0498d86970d2a1a4c34886590ca20b7415292e9005e4ab49c8930f01d618dc2da8f170c4637d4710843f1ae94e460ea81db1dc54e3e98686cb08ce02540ca92c126361a449c78ecf0136) (q (ReplayFast.packedGroup 6 0x1b2e3658f88a657027434880df01c250ac15280252655514e01c80aca8a312f40ac544f82ee4cf2a18c6930d2250c4a23544d9ea61d02a25c47b273151260748463282d511e28085071f41511607480e11d11510e0748469282d510623a86910c3618c4a1a94412886037403880732739510e7b786990d2e510aa1ac69101360a940129434a887025c74a82cd055621eaa20cf6f1eb60dec34c86950d2e03ec0798f11076650fe74a82cd281f0aaca0754358d321a5c348809b05420a9406e8229286950f61fb807d287712f40ae8156a873009c06e5437a6e63e02a1ac0f305a150ce04d869105be0a94019869308f6116a9cdc4750cb21944348809b24aa0b7c9cd5431813a11ec22b542f9f5a130c770542da68a3a5aa15cf5d1d0a142c9a28f5a887710ec61854299da63b649f2c44528354f5e35493e4a56f3c647c492b706ce0a9c0ce800f05191bf637e80c8a5631a4c34892b098f74c8434993d718be06740838c7aa7af4f5c1b38ecf1eba1aa4261854ca84f032437987fb0dbe01faa12c16102a1508e032816302a150860cb85210339507e0d1939f1df5507674a8e9d0a16506e2e8844aa8330df40fb53e78d224f9a222c3670022004c0ce84450525505e20d936d80ca4db2a0ad2791f41504e2838c5a8bf71a442fd85fd19d14d7e9af8f9f08c63e9aa08c6f30191503e1cc83671629503699093751dd14cce349869108ca11a499952bb81920e6495d82f6a8171a4c348846508d23e04a04d2791ef9501e18883b2a66b4cd47d054058732332aa01c5b5082150063498f4f1eb64ffe354850b1bed4ff62e88c5aa59b4b3413353e18d261a44233846b27c14fee2e88f4e8fcb1ffc3f28644a7f31a4c1be838318bd4fde3498ccb070e305a9fac3bf07d14fae03293eaa7e73d4c3a653f18aba124a9f7c06501054fb60c381caa7d700f403d53c79eca4f1c79a53e980ca4ae2975c06525d54f9e2d7861ea7cb17447d053ad807200ec74093ad1d591afe34986910d7d4f8e1cc82f6a56711b495953e19e2249e478652eba5d61bca9efc6930d2211942348ed924f23b5a9eecf67068a3b4297bc01501924bdc36046fb8df60a349edc7bb0e894f5e9eb8efaa78f08a49e353d980de13440ab53d786ce3d929eac2d31e6d4f4e084938a8f1b1dcc3c642b5812e1a4415a82a0a7a31eec38e53cf8dea032297cc36701924be40cb53cd9e9a0d9c7b353cb813649529e4d27107414f1e348809b05660a8a9e2d27303ed4f0e1c38e28a77b019407080a900fa4eee7a986eea7730d9c14653b185ae0e429d5c09305192e1e5c380c8a7534ab408581d0a7470dfc1ce52558d2249529c0c8050ed31ffc3b452f18faa1d0a961c0a925231d143dd86f08a7b025c07882bd0a7949c63f88778a4ab08bc16d82a49e631eec3664c7b9db61aa47704c09a5e207ea5c3c7d50df126ce318861a8db31b643d348e58cde1a1a3b3d2910ecd1fc63f987f0912b1bec064480b9dda4cec76947b18f621efc40547a38ffe1e8a385c15f06610d9618e833083470d9447293ab0e164cec4d98ed3170e3c240ea80671ece225434c86930d22069c0d1802f004600c408581d11e623d3c63d92551f123024230846708b63e02604c09301d6302292ac47501e6037263dcf4f112a1a4c34880db08b63e0463d82e326723cea63dcf671e9e024c0758c7b1f113cc699d8ed303aa03ac03386930d220a9406d82df08ae3e247c0809518f7119c604caf30c463e1a5c3c89513664cec76980671ece1a4c34881a7034606fc0178031021606a47458eb3011e039402080a90dda1bac3fe87fb0dea1cf45c382a501b60b7c22d8f891f02119c064924903c63e0a5c3ce8b011e3d3c1478221043a3cec1388f24936b3d9c34c86930d2a0e5c1d981a7034606fc08581a91d163acc04780e500824cc24d9c8950d321a4c32c86510d2a1a5c34889b513662e1c1d98353034e06fc01782cd05a20a9413882df0b6a31ec7988c09063a4eea798c38718f71a44638470ba7563bb438589b5872e2cb41c192548e170d949d58eed1366239477586990d2e1c2c774932118f60b24773827f0442390414780e911cf1cf493882f28e171a5434c88e527563bb45c383b303ce0d741a988e71dd60d943498691050a0b6c16f8ee71df601a47988387136a3024533831d070a0d141b78767100649243858ef508da4afc074816a970f1a445c34f319df61a4c92a86a924923bd2473d3ab11ca0d9479888e71dcd3cc644a92c318f73bb434c869718f626ca5c3cb2d183d26ce3488b871641239e1b288e5112a3cc41ae88e6912b1a6434b86910136025c166889491cf239c9d58eed06ca1a441c3834513664e02473d3ab1dda0d9434888e7068a4e067608155005e0a9499c8ee89e634eac77686911e624a5e9d892549e634eac5968eec99bb0d147604c7b84e20b22472c36511ca0e9c1b288e511d74ea41c848e591d61a444728b2d06062e1e1c38b8a965b1a441be838719d123967c388e511d60ba41908b9f06d9239634886590c9209ec34b859d170e09d43288b2d060e0be44728cdc973f0e745c4d2970ecd2e1e181835f06222e1c5bb85bf171123ae3488b21060e0be434886590ca209d463888e58b6a16e423f861a86cb4eac472836524aa192432c86970d2223ac776827b1dca1674635823d173e) (ReplayFast.packedGroup 6 0x11cc23794a51eca50044bd4f1b861a02447b58f1b28ae3cea78dc09100ca032437a87fd0e7e1c5c758931b0d260d9c46a819d0336003c0d4828d054e0aac154945d1e353dae23a82fb1ed650c47a74f6b861a11d475882fb2636024403280c90de61fec3a4943128121054a318f6aa91303eca274f6b88ea1a447b5430d83ba074ca42830c9e373a043618f1aa7cb01949a64f6b8c36033c24a4eb185f63ac400493711d630bec98d809100ca3d9c0ee8eb11eee032437a87fd0e2e1cfc3ca8f6b1eda4d04a4493cb27ca3d32a44c4711ece3ddc98d94891ee250ee35486930cb21944a0ac5b51bed3dae17d8f6703ba02440328eb101921bd43fe879526361a4c7b593cb1e9a4ff49e3897a9ed751aca1d4eb185f611d47b381dd2636024403280c90dea1ff438b873f0f2a3ac49a094311e9a4f34a514eb185f63d9c0ee931b01220fcc9cd8f4d279a50540ce819b083203fc081810703523dac7588ed102e6017409f54a7a8ce3d029a0c6930d224d029dfd2cd054e4efaa52c2a1054e0244032931b27f24afaa44c69328bd518e31093f905ed4dde6fa93771be550ee1f986510cb216f43498f671eee52347b854158122019417d80c90dee1fac3c386f50ffa1c5c37987fb0dbe0a1498d8693279a234c0ce80ff0022000c08383f700fa50ec76854098122525c79b5403835202ea6fac6931be94ff67b393d71eed4f563498f651e9e1aa407e897d01b93e7e239847527aa3e7c9fd93d71da54fee2388f7ca7af1a4c1b386a918bd3e7e23a84711f3d4f562388f56a56f0324a4f86f49f2313347ab4ed38d261a447cc8f5d1f5a49e41b393fd1f4125ee98d80911f5a3d747c88fa108930eeca0d430d83ba077c7c142fb84ea4bb498d86930d220c3407e844908c226cc9e082fb2811112618680fd26360244032869308923e0ca42847303a626cc2ad82fb097a03247be86f715ce1fac76987072911112618680fd2636024403286930d22077c4bd89b30d96032437a87fd0e2e1e5417d8f7d00e649e47c0897701ba0b4c7a785d128361124008852d033125de349869101364fec4bb42fb8d961a4c32c86510d220fcc2de897112e637cc62c8df701ba17e41698df51e9e0bec1448b6a92f70c34048806508de11c47c08f7d0776032437b87eb0f0e0fe420d8f86861b4c6c349830d08c225ec2ad9463099a4ac634984610d224dcc9af497b8d261a444bd92b31f5a11ac2339415291d25ee23089b2861b51ac98d8693294a26cc1868f431e921aa407e8c5f12f625f406e836727a90c360ee809100ca52944d980c90df21f543dc931b0d261a4418683f324f24ac495b836718b64f5c62f52b780e64adc995cf5d01fa527295bc07303ba26cc98d86590ca21aa4a4a84bd256e1054a0152b7a6361a4c2158d1aa5630774048806501921bd43fe87950e7e1c5c98d869326564ac407e83670442111422388d503360a3405381a9054e02fc74e430da6361a4c32c86510d2216f495b89711be631646fb83670d5217e47ae830d1be94ade37a87fd0e7e1c5c0ee931b01224cac07e83670442066c0ce828d256e040c1538ebd036a4e9474e49b38d220b644d954a588ea52942389490a94b196432883f30b7a4c6c3498c59070e37daa51c445033614b422354a18f0a527e3fe8794a93b026c16980dca93703e406e549989aa055a186c2d30619525e03280c90de61fec36f807f000a4b32186c69101360a8418680dca92b1aa42a654938762083aa48d31b291f1a4c32c86511f323e7c2de948d8d5237daa45ce8b056a3d3aa44c10728454c96064932502a1521e06486f30dee1fec3f586df0f0e01f400383f6a90b1a4ca41539d87e64e72a41d2491e115206349869128ff027422d547da70631caa3dc07105aa0372a3cc69324923c12a3bc69324923c0c15a8e7aa8eb3d9415a8e9ca7cf0b8c9f354738732307aa31c6590ca21a4416c861f28c616e2a38c69308c24d92a37c55b097a0ffaa36c09d0d261a4422bc47908ad4c6e98d946b88e651a63499364a8cf0d1476c54658d26518479f54638d26518623e945f899a156aa2ec0652599516e04881dd00ca032437b87eb0f0e3d6c79b945b1eae2b9ca23545b80ca1a4c1dd83ff097a11cc2ad542d9f3e2b9c1a28ee0a78f11cc9b2c5610aad4cae37987fb0dbe3d9404d92551e921a449e382d327d60a940ae8025005e0d140aa8ee08da70774048806509024cac9e582e327ce3d5c9b286d328594cae34984810ab64cac2669365a6c64e6c7ab536387e6118c9b1532ba6560774048806501921bdc3f587870e6a50b49b2848115ce50c4a2ccf37288f0d14767543185be50d29b2c0650d223cfc7ab809b05be4d92a16c6930902156c25e806526b60fcc9b1d39b1eb54cae34984810ab61964328869105b2187c26685b8a6371a4c34894310a02511c93c8f99265650b47c88f832636074c9b1531b9f5a4c6c235809128af01949ba4f91a85a02440ee8f90a85b0384a164f919f5a3e44348869324f23e64235936ca65750c42808fad0d221a4ca2392791f3211ac0488f5d26564c447c181dd28ad4cae2808f5d288e03a499582d31ee1515e7c886910d2649e49b68f989f231a4434992791f3210649218f90a8ab16f463842b585a60ad298dd31b1e8550e6149800f032d3e2604e86930d2211bc07e943908b5)))) (q (q (ReplayFast.packedGroup 6 0xd147a44c5983c23b8476c89ff8ba23b3a4d9c3451db525d626194248fc3026497781a70046042c3f080dc92e300ec469c16100f51f8607880f903a11e5697e86de8da711d44d943a1841a1a4c3488eed1e9e02649a881a6861b07840f28edb26763bd2106c20d01ce03a418683a126a910ee17292e887434bb4186c20d01d2039c98d830d08760e84a3c93fd1ee10e8613a843b26360834070830d0d261964328869107423a2c36593451f0217444ba43a188760a1498d820d061a039c349869106ce316c36983f324f20e849eb85d11da6492478843a18d26083406f931b08760d9c46a88d301ce0c34074879501ba0bfc17e8c5d182e18a43f0877f0efa0e82369c693263610ec1b3830d0cb2194436947958d26196432884710da716f462c443ba6360834074830d01ce1a4c21d94791ece3ddc7b886a91bee0834074843b061a511404b8f4d24aa4dda21dd31b041a038418680e70cb21944a3a9477291610ec03893cb05aa3d747c493d508e216cca00443b841a03840739477061a51d498d86930cb2194421d86d3291e01cc99586a928291b4e34986590ca20fcc2de89711bee1aa4995443ba6360c3434986590ca211c42de94911bee10ec354841b1f5510ee34986911be637dc68c85f9090a37d2186c20d01d2037c98d869308ea26cc3ca94451ece025c1b388d301ba0b8c79c830d1eda3a447b093dc861b11d44d9820d01d2037ca2280970d264c6c3ca8f6706ce234c06e82e31e724d147b780c50186024403283bb1d224f741ae815913fe055425e807901fe0fdc0ce82fba60e1e12106c2fb041a00249b8820d861a0bec98d86990d261a5434886d3041a4acc4bd843b06ce316c62f85ff1f5a49241d98f1914b70e6460b443b861a08343498691278249e4958420d8da60c34230820d27ce0b8ca25843b1efa118c7c0443b8d22512c98d869306ce510421d8c5a841b0c34230869314b60834a058f8328be3df2106c2fb26361a6434986951d620834349931b0da60d9c4698a5b1e863e6474883451db63d861ae84d502b114ee0d4820e841b0c3423093990da60d9c98d869318be0c3429d8c5508ca1afc46982fb0d321a54748834507660824106835327be2a544ff8b9b02aa04940848eb694b7296c369830d08c21a4c3488463286e0c34234846305f64c6c1b39471050a1a6434986971f424d141668e971eaf0aac58d4a5b85f63d9c186931b0d321a4c34a8a5b268211947b88eb1a4923a6e1d98e91a7f24fda52dc30d05f6118c2348f6f28da3dc2369c30d08c20bec98d86990d261a5434886d3256625ec4be846b08ce296c92492b107664f8493c8f8118f70e649fb4a5b8d261a4499a497d8d264d947d6497ba6863dda369c30d05f625dc7a7897b25fe10e423286d31eb925ee234936328da3d724bbc46128611e56a188f4c861b0bec186800926e20c36758931b012201943498691061a25f49e580c90dea1ff438b873f0f2a296c63d897b1d221b2c7be92791f0225dc2e8941b0022004c0cc828f03520a9c1558e8b01e602fa748cf9f061a0244349869106ce316c46a819d0336003c081810703520a3415382ab05524e6474d942927ae17447698ae71f2d25ee63d8a5b061a024403280c90dea1ff43ca931b0d261a444bd86cb08924dec7c0497b98f6296c186809100ca3ac44be93cb01921bdc3f587870dea1ff43ca873f0e2e4c6c349836711aa06740cd8011001e040c0d4828d054e0aac1548e911d364f5ca37897a9e3712f42ad4e9b9d7a3a7479a805b1f613a46349931b06ce235462f809101a211cc237897b283a1aa405c8ebd00b63cd263dca5b061a02440328eb105f625f49e580c90df21f543dc931b0d261a5434b8f651e9e31ec7cf8e910ab63b4c35486371ec237ee3118dfa9d233d9498d84bd1f2252547694c7b92fa4f2c7a78a5b1eca0c34048806505f6032437c87d50f721bd43fe87950e2e01c498d81910d321a4c34a93f927ee0ecc9248c7b12f605dca28949494b70c3404880651d6225f406486f50ffa1cfc38b8a5b1d2211d49f38f7d282e3e1a748c2e300e24c6c048869306ce23540ce800f051a0aac23a944b01ba51040798e9b27ce51247484a5ba79611d49f38f57282e3d824bec30d0122019478d80c90dee1fac39a8f6b12fa502498d82851f3e1a4c348836718b64e649f28a5b1e9125f67b5830d0122019478d80c90df21f543dc86f30ff61b7c17d931b12fa3df49fd8f4f00e650d40679377249a3dec01f807f082a104424984bd099a15742a48f82a6ef196432885b492fb3dac78d931b12fa3d24a32943b1e8525f6186809100ca3ac498d93771ed63c6c75882fb26361a64349869505ce3d9497f8f571f3e10e4039945b1da61aa44be80dd01f60ecca028f02a6ef026c06486f30ff61d2434892cd04324fe415182a705e53dae186809100ca3c6c06486f70fd61cd41f98f6b26ee0d9ca04d34d1e754dde32886590b7a4c6c3498c589f6303cc05c4f6b8ca23c6c32c83f30b7a0c34758931b0122019434986911ed63cec7a786cb013637cc9668df7043217e415182a715e53dae98d8f1b061a024403280c90de61fec3a48eb11ed6518c328865907e616f498d86930d224ddc0488eb128d23eb4a218fb09ed73c6c328865907e616f4186809100ca032437a87fd0f2a3ac434880d501b6) (ReplayFast.packedGroup 6 0x25407f8065019205442308465097a156c7c14195856a08343498691032a02741d080712796512c384845706191c26348869324f20274106870925aa3bc2384c6910d26027438492d5041a01943498eeb1d824c8477d80e908d6032437b87eb0f0e11bca4083b507823bbc20c83f7097a130c2ad8ef48e130834032933b1dd64c8477d80e908d6032437986f70ff61fac36f878708de520401883b507823bbc01f841928790e863498195041a0e8418684790ab613447b043a18d221a4c0ca9279041a0e847788f3f267637ca1d0c2b5032a1a44349809d25aa0e8410680651df63bac773846b01d211bca4083c11dde1064a4b93230016099a1d0c6910d2649e4106806508f650cca40803107824ab47778eeb1de23b9c774803f083203a403f86df0ff61cc49a64195841a068c1d0870927963b4c99d8c5907421c249e58ed30d2602640d3810b056a26a499d819500ca1f847cb8ed91d6e3d6c01d816101264bac06484612566517c7d047e187421c249e58ed30d2602640d3810b056a26a499d8065012a1f84064846126be1194233945f1f591f8610681a3279625ac03286f30ff61b7c3f085d112e23aba3f0c6f30ff61b7c03289711d791c260ca83a1056a083434987e126761c240f0830d28c23b5a384c2b5074206543f0933b294e0e8415a81950fc2026499d8693034e00bc3848975134e1194233897c934f3c7c04a86930132069c08589a92676019406486f30ff61b7c4d389b3275a3b2c4698eac9367025403280c90de61fec37582a7041a068c95f93f9259a10fc002821b068a02b476482b91ced269e76883451e7125d699d8e8b18bd1f861068efb1da63bac7798ef11dce025423387e103c20c345738ec08fc303a4106806501921bcc3fd86df0e923374074809b041a1a443f0802f02120a8c1528ea3054e033c7a382f302ba05941cb933d1dc51f86039809b041a01943f093eb00f63b9401b803f045200d41df8eee8fc301cc0ae9498832b0e8415a820d034606549e58ed3267626a462c8693278e3b4c3498099034e042c07f933b07e64d7c10681a300ca1f8404a80c90dee1fac383896b12ea1744a1794251d7925d60328eaf12ea3d724b5c9ff1dc11f860328f5b1db23adc7d0809302c2130c99246bf9ede3d342e88f76832b0e8415a820d0d7e4cec0ca830d08e63d820cac2b507421afc3498099034e00bc99d870926ca0e8415a86bf01324cec4d48693034e00bc07f810b0e120fcc9af806512d6032437b87eb0e0e06541d082b50d7e4cec4b589a907e64d7c3f093dd1e3e0a9c4d3496b8cb619441f984df0cb216f404a8ed91f42130c4b549a787e6194432c85bd00ca3b6c95f8af306fa4e0a3f0c6bf267626a41f9935f00ca516404993748e131a4406d8d188d7f0fcc9af820d0d263bcc3f08095041a3bac07494171df10e86106869308ea0e8435f807105c64f9c778809925de069c06e810b1ec91afe1d08475056a269c99d8f61056a11d41d089a701324cec97789a90d26069c011810b1ed60b7c07f80650d7e156c25e8eb11e6e3b2c7568f41012605840a887090faa1be44d980c89d6311d434986bf056a0e844d3809926764bbc4d481a70046042c7b582df288e024c110945d28ce26ce15a820d03461a64349869508863ac235fc2b508ea0e844d3809926764bbc4d48693034e008c0858f6b05be01944d98f37275a3b2c7568f430126058435f92b893670ad423a83a1134e026499d92ef13521a4c0d3802302163dac16f944728ce0884049945d08ca26ca7b5c0dd1ecb1a647b249a7841a1a4c7798ef11dce517c10694311dd2088404a8eeb01d20c3477a933328b90e8623a86990d26269c04c92ef034e008c08583a105c603747b2c0fb01e607421d0c475134e4cec7b082b513524e7416f83a1294d3d86106869303c2075c18693371d8926a607380e9269251121d0c3bb08c602543498099034e042c07f933b00ca032437986f50dee1fec3fe87eb0dbe1b0438383a1135206567658ead032a50924d4c6930132069c08580ff26760194110801500760d1475043a18d2602640d3810b26763abc76783a11e6d269e15a820d0d263bac77980951df251243f0c1d7061a492477143a182c23d1a15ac20d03461a4c34886d3056a3bb43658099034e00c41d085d108b74b4c7c043a1856a0e841698f4e856b1b4c3498691056a116c9e582d50fc24dcc769445b856a08343498691134e26a404e927908b63bc401881a69353269c36982b513521f84169933b1db6529c745d33b041a068c2e89458935308343488ef11da601cc04d82d305420c1406e49a7856a1a4c9b286510da619641f985bd056a083403286930d220c344d3809d08b600c41da83c1255a3bbc77d8ef5083211ac35483f913521e1c3f586f7019203849a28e78934f1944369865907e616f415a820d0346196c4d3933b0fc2137c16994591db617447d08ed90d523a2a76dd33b18bd269e328865907e616f41068efb1dea3b4c07e86a901360b4c4d380dc8fc31a6434987e09da70834a0f42b584ea11cc06d8f8905693a2e2618dde856b083418686d301b603543498691056a4cec0d3802f1a330a9468c42b588c2036c06a820d03461a4477d8ee71de64e7c04a82b5054a39e410c80e128b937ce1a28ed69a3308340d1945918be1744a534c5f9dc2)) (q (ReplayFast.packedGroup 6 0x77404880eb00d2119c06486f70fd61e1c0ca869308e6156c25e83451c7e2b9c9ad8e6092f701a407583990136077404881950d2639bc239855710ae1c943ea86f90192118ca1648578aba03b4026940303f51b3e29881dd01221a6434981cd088a036c2ab855b0aba12f43678f011e324f8473d806901ca03241a286f71d8a1fac573878726b63c32367c1dd01220e6407586cf1d0206b442b897a8d9f0774048806912f606b474e8467068a032473b86f70d9e1fac1dd878707fd25ee3498691170d25de15a80bd12ee1a5434986971e323c4c28586a90c6e37ec78b49778d2a1a641d986930d220e644bb8507198a332c2fc9327198d25de7d6850b18f5115e34a8699076606543498e551e723c144bd8e8b1ee2115c43cc04d01da11cc43c46bf80d2099a22bc06903ba02443498e8901c6032437b87eb0f0e111406d855b097a0d147688ae726b9111604d86990d2e1a4498082a0851b1a5434c82b5076602f41738445051a115c03686bf012e03b44b846bf856a02f434a8699076611140e686bf06ce1a5c16685071be51afe3498f371e063a140348399035a337428d8aa688af06543488e6f1ca239142e8836728e50a3615a84570519111634986910d7e4f34a0940bd856a1a6434b8691017a026c16f82a1054a009411482d1088a03bc9ca4445856a02f434b86990d22026c16f82a1054a08a41688025054e25dc0ee8091135211140ca8e4d1c8a4c340348399257d26a60ca8e55088b03b49ca428d9e86142c74d40bd856a077404881950d321a5c2228e651e823d6c034822106ce26a405e828c91ab11d407a806d0116235410b428d9eb63dbc34c86930d2e0b3474a82ab01ca2c6c1468b250e7e1ff437a80c90a8249247d049a99eb60d9c0ca8e651ede1a64349869507663c441cc86fb01da0134380848110f3155c43c855a91ab19643288691085a12244ff487980da26a2380c693182e30940ca8e6500da3e8429f8537182a26a460c46fb9eb63dbc34c8697287d111615a8693088a492459688d50df64b5c07d8693249206547268701249e08840bb806f012e0d9c0ee809102aa006c07f819d0e361f543a1935705191bee1b382b503ba024434c86930d2e1a441668c5f13660aac0728b1b10f22c8428584431e86032411086fa98bf0654349924f1eae38da46ac36701f61a4c92481950d321a5c72a8f710a16235413f82c91e462c6c15692dd1d112cb607d8693249207740ca86990d2e39447a68f371eba01a4232850b165a025c7564b2d832a39440c480fb01223a1407280c90de61bd43fd87fd0dd61c5c596856b04212cb607280910352066413f80031cfe02a2222c2b50d321a4c34a86910766111479b8f391e0229c61b38d18888b1a5434c82b5076611d4349869700d2115c2ab855b0aba12f453880f3165a0d9c7588eb71d223a8c75e84451d2e0bac1c18c5f16493af63488443252d1116110836700d2077404880c9068a1bd437b8ec50ffa1fac57387170e7e1e1c2228f0c9d6f065434986911c8a34661cc8c1f1a32305a758c2b508ae1a5434c83b308ea1a4c2ab855d14e203cc04b81950d2e3954756c04d26953a5e3488e96888b111414683f7054e10549bf9386965b1a4c23a85570aba1a5434c83b30d223d34781839901d63a4474b81dd0122064c0fd87250faa1be40648443165929c603481dd01221a6434b8691059a073466e8367044229c46f98ead1cf60aac0728b21051a110c9a74ead86ce37cc751c69107323a5e60f8d19887e3042538c367032a39547828e89035a29c4156827f1e4533760ee80910d261a447a68e851e0606b40728399170f07ec5578aa70e4a110c5c34a5b8df2032222bc0690d2a1a6415a83b303ba02443488a5b19ba34641b38e971d36142c789839901d6307c22180c90dea1ff438b873f08ae0aa413f8f2c9d371a5434c8e9a9d2f3dc4745c50b1d21346604f86950d320ecc7a68f03285631ea66ec6990d2e0b340e68cdd06ce34646f9850b1e26503c74b4df38d26305c58d8399055639ea68cc6931e0a3a247b881ad0a162a5266ec6931e9a3a147818f5d035a0e642858aa694b706543498e511caa3914927836714b502f605e8c5f84fe0b2262cc481266d02f6026809701ea02f24ffc5b90c2926ce34c8697059a1a4c7448e970a162c6c13f8e7e93531394270808a92d7013422dc0ed26390ad615a845b0d22026c16982a5004a25ac4d3c0fd12fb11c406e496b88b61a4404d82d3054a00944b5897581fa25c623980dc92d71b4c14086510cb216f40ca86931cde493ca468e688fc30e0c5474709832a39341a28e3e88b7116c3844731868a3d02384c2810e0306547268e3f068a396222dc45b0da61c04a0f470385fa0372380c281032a1a4c32c86510d2239647328e6f06ce174462d924f15ce515222dc1950502394222bc28d001e08840ce8f410a163d0a15ac195041b0a0472c4195841a065415a800887431f5438042b5a6e20652106d2ed032b08343498691032a3bb404c81a70062116c106819510163bb43498099034e042c7598161056a26a49d781a3012a0e8479d93cb1e9e1744365845727d2078c0ea94831f05115e230846327ce3df21d0c20d032a202c1d081e303aa52147c143a1856a0654106880b1dda1a4c04c81a702163acc0b089a91e8e1b7c3fd87030de6) (q (ReplayFast.packedGroup 6 0x4e9446990fe8d2b01a41a29129229602441b386c6871715ac24c430d8aca0842133c695061a13f413391d723aa408c8c2909f01260d9c07481dd00720aac148873f0e8a1ff43dd86f50ee21bc405481a9035a06c48cb90ff03060e2c376d24923c50e2e0748065019215041c586d3872e15ac1094267868a099c894441380e6104a34ad1db240647cc858864985564ce222dc19d08870ad414944418aae15642558518861b0c348c2834522510c3604881dd04ce475c8ea9145213e0d9c08382ab033a0a4415ad2f10e35099e0ee809100d20d148a88fed229641f40748367044200e415582930e821cfc3a287eb0ffa1eec37186f50e961bc403d807f01920bd417980a903da10542308621226e083607d8494837f4f4439c41bd8ee61e720d1c7fb0e2902f610680bd267606540d18e651f023b6413c8730834f023c07282af008602a20d1d33b01321a6432486930cba1a5c04a82b500da09e413f830d034606fc07a818925de069c16881a9037a006c78f83410116099c3698e7f08820e5c10489b5012a1a4c0f08443257e11842328557068a3d0a221c0e5068a3a02220c21709d60d8a133c30d1d963b447648e771d4239fc10d80e5008202a49a386ee83474cec18681910886202c79d8f091ece3c940ea80eb255a086c04a8191034603fc0858eb3008e4b3413384410de5110e34a8699076602540c881a31d22110c99d830d08b61bb41a28f008de7005479887388ddb1a4c04c81a702164bbc0d481e126760c3436980eb0732032495f86f3054e1fec78f871f03ee057c75482a91d5d1b4e9ee8f3888b74cec7628ed11d92075c0758399257e0a9c1548f1f1d9d0ad60ca8e59056a025497781bd035206fc99d81950d26395471f92cb1c6e38ec03381e10082116c05486ed0ffa1bd40648465249239a222dc195054e0aac78f8e50856b4cec0ca8e55261a38fc72281e107324e3c71d810102be065499d8e3f00ce025434992ef035207dc39187250fd61f5438386f902a2032425e846108ca156c734420d84ea065415a820c88af01b492e42b5817a0a0415a430d80ce01a476542b5a6761c2205ec195017a0ad413c8e40856b02f40ca830d017a09e4369836708b60ad405e93cb0dee09c40ca8e550d321a4c34b8e490592115a37bc19524b11b4e05e93cb032a09e4728445b84ea02f215ac2b5017a0654186c2791cb10ad634a8699056a0ecc05e93cb032a0c347328f110df601349e586990d2e116c13982c8861b02f415a86950d320ecc13c93cb032a1a4c3488e511caa29c472242b5817a065418680bd032a0ad436980bd04ee4f2c0ca86930d2239bc72885d106ce504a186c2771cb10ad613b8e64851b4d3c14940bd8d260a34924828d017a3bcc04a82b51dda3bd41868efb0d523bec77581951c82192432c86950d2e062413f85bd1dca18dc77c859d1dde188c2c78e1c861b3bb437b8ee71dd63bd4999830d032a39040c4827f1dca1b3c0728e79009a235237bcee71dd63bd49998eed061a06547208069072e09fc772874f25ae39e2146c0bd1dce01a47798095056a3bb477586990d2a1a441d98ee303ae0e64075828d283e3bec04d8467277e4afa146ceed1dce068c146844318f50a3607581d7012a1bdc310828c8def03ac0eb8069257517ee04d923c851b01a434884750c360b7ca0640bd856a1a4c05e8f81051a49242fd46cf84361b2e03492cc8bf717ec3498c591f06142c0ca8e5901ea01b432486590d2e1a440c4827f0b7a3dec2d086cb01360b7c9cd82a5085a007404546cb9e4a3d9c34c86930d2e3d3c16482a916d2163c7c345bd80a6491a146c0bd056a3e0414685070b7917ee7c1850b0b7b1b2c7b386590ca21a5434b86370b6a3e1c3118df4851b3ceca358f0903a602447c1846508ea50c47b380eb00d2032437b87eb0e6a38947a740bd8d260a3492480bc888b11f42de40bd817a0ad42228fa71f421aa47d38f6f0cb2194434a86970e01111622280bd056a1e0c36785fb0cb2194434a86970c6e16d47d5862319be51f41bf8e288f073a2c7d64445817a0ad432c86510d2a1a5c2228f6f1f4e3e8435487018c6e16d47d286231c51111615a828d017a111436786590ca21a5434b86370b6a1c047d58623278651f23a7c2af01ca4afa380c69327fd1116367839703ba02440ca8e6f1f5a09fc95984451d3a01340ca925f1cdd111679a80e5055e1112367cf771ee217ee285943a88af0aa458d44459e9201a495f428d8d2a1a6415a83b3017a077404881950d260a347328f411ede3e9c7888069073203ac22b809b0d9e3e8422287010aae215c39287d50df21d3c06485fb27c51c0623089a8888b3dbc78880eb01221a6434986911d2a073422281ad01b62ad455785570bfe157460446cf832a39940368f111f4e077404886990d264acc35480c91996309437981930ff62ad438f937d039a07dc076815d24b9115e7b78f1107320654732806d0d2a1a641d982e71eb61bec1b38097009a03b44b88700851b1a5434c82b5076602f40ca8693051a115c4bb86cf0f0621e472247838136077404881950d260e6407587871e9239343c184730aae215c39287d50df20324033936715ce3b2a3c3c0eb0732026c0ee80910d2601a44bd846701921bcc3fd871f0f0e26a442b8556935301a404d869101b60a8415392be8f0f) (ReplayFast.packedGroup 6 0x1b0636080148d7b1af400a487981ce019443c4a71867e016c0c1813c8937026c24d49ff81364a0215bc09b056d26d60399240936703ec92b4453813a114a060c09701811676334859c868319ac1a0448b80e2122a22ac09d08a9116604e84588bc31a442f0426d80e209b2152c09b05490a7604d829c853f026c14f42a181360a82469c09b24750a8e04d82a28a2b1a4c28a45e58d22179228bc6930a2d146634985188a271a4c289440d80e610320acc06f02b1056e037815a811701b404540b9812e02e205fc097017d055e03781568b3719a42cd45a38cd2168a2cfc6690b3d168633485a08bc71a442f145e78d22179a2efc6910bbd068604c81a0834b02640d2440f80e6103a208c0730821102e039840a8e8b0f1c932473f80a6491239ec07124491ce60ca8e688e3b06547324719832a398238ac1951cb91bfe0ca8e548deb065471f46e3832a3962369c1951cd905ee0e1871481930b949ca40bb80da118406e82e523ce11ac39c4083810602ec8ed9203019246848c886d3207a05544bd911082ab03ac0e9810302ca06ac01d8f470dc21b8c3fe87eb0dfe1c8c098852303f103260bb91910da640f490191f300de056406481df09a24852064c0e90442024403484d509a248444d492148177020c05d80c902aa463c81b91d723d642ac04881dd06ce088407082930e8a1eec38e817b030246740d6871911a6442c156817123860cfc4da418180de26ca0aac6f502aa4614847918b22f6023c15582210e7d055604881dd030201a40aa902d214a466c0748039073206b439e9331220e0abc8de8879067e05744dac05b0212050a43cd3c500f50556037822102fe25dc0aa4181812247548119197213e0d9c07481ad00720aac0c046f590f2462c0bb86f5205926a623492cc90f3024c4d49185211e08841558878935305d40ee83670e6226a24d9c17702a926a6049909f21fe0aac08181b105220ad40cb417580de05b497240c9810603248c791d723d602440ee836704420a4c3a287bb0e3a05d48ce8719221605c438c93d322151c6604881030356065a0bac06f02ee055400d80ff02e9032605d80830192462c8ea902d03ba1c648cd83990e7a441c4bdc17127a51dc62c380348e7b03a40b281ab278a3d1a38cc1770deb0774048806f02b2135426891fb23fa510c8ff46c38a3a04c2064c0bb010603240bf806f0dea1cc47ff917b0d864b9487246c38732075c07482210126025c0b28f470dbe1b8c3fd87eb0e7a1c8c14781f7054e0aa40d486c323011bd60379023230a465c07481dd06ce0e6437a92e521fd1bd60b281ab0f0607da064c083019205dc37a471781d23d1a37ac06f02aa006c11080ef0126025c37b935887170dc4164417581de025ca018442819302ec0419023230a05dc077806f02aa042487f80c9072e4cf2064c03b01fe006c1b381dd01d2019407780930e2a06a40cb87190e2e1fac3fe86e30dea1d2c03f80c905ee10542308621071502ee05d918f02ea475a3a7c27f238505ee04880ff0212065c0d8910a82eb1cc48f540bb810602ec3b8817523360e644bd817b00de4b9485291070082466c8c581ad01d6024499882af0e9d25ee8cd839900de05ec972804d00de05ec13f91bd043603b4045919b01d625ec153938703960dcc1bb836309ce05620bac06f02ea055400d925e92f701a417993470e991cfe147873f0ffa1d2c405497781fe042422188e791ce06b40d5906e91cf425c0d890f091ab09fc84d48d381260d9c14987450f761bc4221800301511dc6398877090f31e74147485780de05ec0aa480b81d60e64179479d8e821cd63f587350d7d14ee147873f0e8a1ff43dd874b0de20bcc05483970a751e1e15582a921351dc613f86952301110e04981dd06ce110c0cb40bba3aa46140ee83670176465c1cc80eb06ce1dc23c1c0930e4a1c843ea87fd0e861c5ca1c4771812609fc8dc821d0552239c149471ba65e1cfa05dc09300de05d40aa8029003603fc08490ff0176427c07282ab008206c40c0d2c3052102ee07a80bb01ea024c0d481970e361f543a193570521020e041818123b61b4e90191f304fe472c34ac2a9267106060c091d7068a45420c0c6d30d2a06023a7c27f237906068ea9185228a427c04981dd06ce041c07282ab05221cfc3a287fd0f761d2c38e8197035206b40d8919721fe03d40c082f3072e083a39cc42d23c11b4e34a86d28e63088437cc09306ce0a4c37bc7410fd61cd471246d3a30a451408381dd23aa0d9c04982670352065c38d87d50e860a4c10e86c784fe46e2133c04d01da4b8a041c2670d8e476c901919123e640f48ab8091044203a4041815d02c605848d0911101de1b4a041c6f701061be238ac09701de02ea041c6fb222201540ed8221012201a40d481c323421c2407980828e13076c07486e30fd61c8c383c51b03f1020e0748083082a1c04147873f0ffa1bd4390874b019207e417a84610aba188424c4701812e4d5a37dc0e9044201a47a392e10dbd1bde11086f703521be699c8097054e0aa436191ca8def041c0ed809100d206649a387188da7070c95a82a7051e1cfc3fe874b0da60bca22dc09108b51b1e133869523ae47548119185228a024c1b381dd020e5084074806506ce024c38c871b0fd61f54371874305260a4400282a70d8e4c5c8cb46c780ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc8c5908f22f6088415580e5051e1d047a983431ffe00e403d815d01f614ea1a1c27f26a646040d48c5e825f02ec0bd8083075642948cd812f02ba0ea499f412f9c9240b401c83a901ca3d6c7ac807b0dc21b9c95e88910f660d0c8a5817712f606040ac9107005e006c07f8115022606c409780a9065a0a9c1578363237a1a0c33e826323fe19942c585990af647e4736841d0c42172a1a1c03900f61b8444886df262a0ea40ed810702a20d1c1a180fb0e02089410d8e51220e060c99e4e51836204bc098832f093e3942724c0e504fe4d4c8de81a904360abc021873581521cd437740bba30a02ec8ea417b81063a040bd91d723d640dc9628e4923393a46238840a9d170cbc3aa87770739392674280e71cfe03cc01b8e489d0b05940b1910b12f6454273fce5500f539a60c6820e8df711c4249464981de12520bdce810e3a020c32491d5205a03a437d910712f6452c0bd919b1cfe46f402a8f591cd21f4273fc163155f086c9f587178dbe1c0698586be8df7462c081803b258a466c0e981ab02ca2aba1c8c0cf07210b0e16282c30d4d19260798e7f1d023a143248fff0df6439402a897b2252058c0ea87008c933a1473f86490e2e015474547018e0203ac079822100d2024c1478e410e822dfc3108f53279e4fbc230841509291c5e0e980eb0442024c38b815d02ca058c869815909a2135488f911908d21b2a38bc71700ae3a2e0798e489d13133420546fb82ca1bea742c08307564b148bd4e81809a03b422bc18f08ad39e63118e789cff02ec8c24e7b8efe4bca73cc2f50e6a1d3273bc02f04c539b650982ed14c5192604187dd010602ec1d58e6d0c913986172861c8c931f74324815d01d608840c78fd503561a5480a80571cc21f3e0e987430e4a1f3a324c7dd0c9137ee26881588c93088437b828f054e0aa43248dfa982b04c41d086c8935317942bd858904c51f3e97381f68c93013422b43ab8176088432480e90756305484b82ab00720a3c9ed86f10f9e14b4054453b81d2024c15580390a750eae04187dd182a024c05d82210c9203a41d589a91cda43c2737c42b092939b602a8e489ccb035c1c649a982ba01a40b0913702b2135426891ad2362077c4d443ab982a192404183ab1cc91d2e1db91ac875739748ca819501e6015c787874b038e4c7416283aa8e971d2c734c2c505860eae1d586a69ccb305432480bb0df643c2730c701051d397607482a90d8d3966335866706c51c5e38b82a90df643ea72ac6df26163892728c7730ea51c5e07482210d8e0a3c87d87411ea61c5a726c3b70de638923c3c1c325c51c1e2f682c88c9302ec38382cb0c923f0a165c27f0f0e4ce2163c2cb0d4a0b1a724d31d1c8b0a9c99c4e3f8306083a383c0bb0e0e38fc8044e41a71a0a3a71fc27f0d2a4652383c0bb0e0e03bc99c82a7055237ee98f90148e0f37ec3834e3b81de4c7271bc2e501b937ee02680ef0e011c1e99c80ba8d870e5c1c640bb982a465c07580bb20461c1c84f82ab035a00e405486ef1ea61b0c03d8df5a1fe058c4bd91449be73d4c03d47078d8643fc4bd87072289346636d86448e0f015438382a70fa133761df83ec8e13041c0b181d30dbe068c38481988e970154060470782c6019407581d3012606bc3838005051e1d045bf8f530e964f3c9f782f508c210543108ccb81e61252383c1d301d6058c083807b0dbe1b940d187250e0e06621d5c3ab071d1b1e10e803d051e513403d46c381d6074c0d58165020600ec361807a817730548cb80eb010602ec84f82ab035a317c3634c7b8bda0b3262fc043043a2cb60549291051d02ee8cb818f009a03b407581d301162cb487f80ed012e024c13f897b23724514154821d00ce0a3c5bf80bb279d2cb613f91b923ca0aa410e8047051e1d0439582430b1e2cb262cd2d100f5305e3be839e878b0f141e18664982b4b140414c098ebe1d4a5c3c72b0e812cb62de91de963706c440149a780b6269a3fec0e500860abc3fe4ae781f6124a557c7170d871b7c37081a311221b0c0cc417b80aa05ea4d3c33f0285200e08184428fff4da41fc453383be14ca3fec08f26611fee33993a08fe70254a2447eb80d64c8a3f4c1d526251f9e04993b88893025422447e388da52523efc46526311f6604793bc8faf01cc4d347d583aa508a3e7c08f28a51f2e0ca924e80ff019403f407b80ca01ea040c065010101f6032807c832f02440cb40ad811e02b2147c093051d06660488198833b02440ce43fb80d60fea1fcc06b07f102a604780a887ef01ac1fb43ff80d60ffa1fec06b07f9066e048819a82a3019c0a84447812a111a055c08f015502be04780ae8527024c149444b812a112a148c09305211efe3f987e68f5f1fcc3d747638fe61d8a387c7f30e1d1d1e3ff87468d8b1fac362472b8fd61caa3bfc7fb28211af63fd86bc8efb1dfc3be476f8efe1dba3aec77f0eb91c4e3bf87128f4f1efc3d347918f7e1e423e1c7df0f9d1e3e3ef878e8f3f1f7c3e1477390061e7a254c77309511f263b987d88f7b1dcc3e547bb8ee61ef23dcc7bb0fad1ece3dd87c88e5f1eec39746d18faa1b423d0c7d50f711c963ea87248d831ff436047298ffa1ca2322c7e90c891e7e3f186448a5f1ecc29744a98f4212a2368c79f0951005636880148d9b1b3400a46c98d920052362c6c50029) (ReplayFast.packedGroup 6 0x3e4146c15d07624cf20c1c09325f105d60498367051905b6022829102da037c0ba8709205a039c070919b214a0b040c181c584f646f20c1d1070076025c10d818305ae1f5c8fd91ff08361c5c0404183a3e60d140c1914a82eb05b406f8291008a1e0c0738175038a45ea160c0550f0d071697a9191068a44a40c1c3b1289d05d60b6878301c2039c06f8291008a060c84b81c505820d140ba907c838b41bc08181c505834bd48584213831a085a0e2c221088606a41a285350bc5060e02292ed038a05b43c180e7032a0a44110804505fe4e940e182c1057e0ec40c182131cb215ba0e2c04525da071237cc0590c930f141f441c582da1e0c07382910442071417fc6f9234107160b687830522011406f83b1289e2e1c01d87310762485c0e280592416107472a8080838b3dfc0ca80df12ee0bfc32481c50d4e18d472283168c93037c97142ff81b60bfc712864925b2105437380809c7f11c42064b87a2220d148694783808a05bc02292ed0f052abe215841092ef0b0498e48038856102a3c1c291008a0a0411086f920791b1e81e88031fa90e167ea81ab201105b60b68291070a1b1c02246f784361afa375c4d502ad1b1e13d8aaf23790e160b68045050240b20b6c04525da05b215ec567042d05b60b682bd008a0a441c2908f04421bdc14782ad0f050e168c886c703ae45ec1c286df27d601ec8c0803b0a7a070c872438584424b041c282928d8f4644375917b04421b1c4bb86df0dca4b043929419052525de9f5878384f64602363c0f1035214f48c086c7054e02fa375c3b101e246441108345225205dc29a81c321ca00ec03d86df25820a4c1be8387142d178e83e8b1b21a514d61d883ab82ee083a15ec045052205b439882bd04f6472a15ece5527d505b602292ed02d902ee05d827b2029085600b92e283134c5497941718af6166a0b6c04501fa01140b6816f85023ffa0b6c291044201140b68171075a05bc140903d20120d9c2218b870f06000c37583aa82df027c11081a9035a239c80491a1009e0d9c14987410e560d1489b897702de09f409e9195065a010c156824082e30884140903d16360d147ea81751fd905b61488221012601a4022817102da0eb4384903d1f8640241b38345012e1e0c1498fed03f21d0c5bf806f0aba4b1c9e7819b08c213f429a905524de037482682d908d6415a0b6c171052208840228709207a3f0c221834502063fb47ea816d0386524a0b8c1710522088404980690e1240f47e1836703ba025c1498b7f279e0d142308fed00de03720b8c1a90522011416c8189057a40f47e1900906ce08540d582c11faa178c501834502e23fb215ec3ad05b208840498069057a42c485f88e706ce013c1498b7f279e0d14235907d217205bc62fc42d01150af60d482bc875b07740e991a0842b06a49c980b9201201540d58fd48313011416c8221012601a41d882150ace062481e905720aa0d9c0ee846d051906260c4820e857b0be49c94291808a475438482bd213e0eb414846ed8c6a18cc35343ada30a408c1d680e1017639221d6c1a9035a06c48cb90ff01f20eb471f42918e12408c15e909f01c247548c291db1ca246148ea870920460af484f80e10072011403d81ad232e03e40d491db03ba0d9c070806501221b7c0d192c10efe0a4c148800f054e067427e86ed07620c5c31891e708da478c46ac56704291bb616c91e708da1bb215ec04501e21c24811918523aa23548cb80e718be39448ed82d71cba00dc01e82bd237139760e986c310f139465c386df00f6000c0028442970f0d9c0d192c1170e003c1494c5f81ce03c40d481ab0a7a43fc8dc805501720a9c3634b2d81e2015c15ec2bd2639235659680970e12408c8ea9185008a23540e190ff020600ec62f86df0102394422191db05ae1f5c8f0841b23c9394610e8e4984f646e262fd18502060ec48ea81a3170e4ec48ed4b8786ce07740cb4b2d8352235602280f1076239a2448c2d712e91f3e10e828f170e090a3cec5810bc91d3e1db83f68e6b182406e470985020112380c10902b5032603780c88cfb055c018840a8a77120473043478c4618020bdc2e524b505562bd85e4825f16042dc4083a4e607e2022c08302f601148eb91eb21564b148ce80e3025e40dc74280391cfd04be855918f233a06b4071874f01770ab462f404582f6020c05d812f008a462c110908f05560d1a022c04502aa429429d816502c6441c4bd914a8a7700e40d681d301d601ec37086e5257a1c941d5c0ab068714940fc42cb863a0daa0aac22102aa00e41a1415582aa41bc0c3815520de25ec83e81631cba426c19f80eb20fa0b2c01f90b502aa41bc0b18e5d2136016c7498195217a0eac0d4870927de105420d90b908e20efc934840b02860fb4264810d0b3219921d5c05b028d0b2e0b18e7e808b03ac02290a5205a06b413f82cb008646f2165c27f237a086c1578734808b074c0758221059614ec0018045075619f2022c53b006e0574075815f0e023f0c7ea82ab035a317c0229015208e0cfc0a1803108620fa2380c0030442074c07583ab87560aac0d6828f0e864f6c96386f10332147c057467d9f863fb4020897b1fa90b2e11082cb01d63f0c15581ad0f9e0a3a29dc22106863f0c1d5c69511a90d1e3ce828e868703ac0d682ab165904be05d817b0106)) (q (ReplayFast.packedGroup 6 0xa9c78b809d012e026c01580991e3e0a247b78f6b1eda41dc840815f108620840aa8263107e08f48414f6f86ba0d4c0148019027a3c7c069809706ce0e547884f6d85560ab40db917504f645c27b5c0970132417415582ad21be09ec86d4f67870e48d27b2d0b3055a47327b0d077210a0d148454f5d812e026c85081b122053d6e15682a921513d663f787551df93d5e04b8099055a0aa48444f4fa1320aac8e04f4d8ae6164a78fc09b1e3e3d340d681b121cd3d3678f8097013641940d590909e9308240e6492f925e148c4934f43823a073a7a0cf411e860ea48664f479e8e3d24410812d10693d26093812511593d1e40d88530256218a7a1d0c320b606b48624f41a1920d9c8614f3f8cf24a1a79dcf371e7321cc29589609e6f0dcc04b8029003202641ae83530286073a2ebc573051210fc2eb4f35812e026c04c908322fa0aac8bf4f3186e6025c04d8099058e0ec40e64f2d8dae1892792c5f105993c8e3e1876c9e3f025c04d8099210e45cc0db90dc875b118c1d64f198ae616fc2c94ef19e223bc278bc0291e2705fc9c54f098ce63c22788c23521d606c48494f0f8ed21d82786d283100d3bc677891769e0b3c141a64f09869a1a24782c6db0ff13c0e04e80991e0312ac28c420186e608040e64efb8cd64a6a77cc0970132080c0e64ef58ce60c841be928e9de7025c04c81cc9de343840db908a846b06ac0d69068846708cc11a86649ddf1f441bc92e29ddb118c1dd83ff2942112a775c5650ab13ba623383bb07fd3b9e0838ea09dcb051ca3f4ee383ca4dba770c47f08210ace16982b31db708a414e436986d21f9276cc05101153b5e2e185bf1a49200640087ec9da715cc91c4ed18b7e165c767d2370d0d3b2e2948d84926315cc2ca491b9236244c1ed893092370f741eb891a9d93147c69e4d5b8a52356a762c6271d831b5c3fa4ebd926648aa115c22b07ed0d4622985e686930d2431e83509d6f016c0a14eb38b5e09b20cbc1db020e065a758d3bb01513abe04d82dd01b93ab698e85f1092d3aa608b92aa9d471b043704ea180ce4c9274ec21d055a4eaa74dc0f50316022a74bc0d1019e186a38dc2f30e364eaa74ac46b07f13a4e266847d082139a623b8e689d0b0c543bc4e81851217e48fb4e7f870e4aa20a3c4ab0a2905060a3801b028139be2fc86ac856f0b7c15b4e6d8bd21a9a734c3c70819398e35886a687e30ccc320859487cf0f9c00f83f09cc30f041f44e5d8eba0cba72ac25d0681394635b83110c6d393635a86a69c930c6c1c1834c9c8b197c2ce859b00be0f0c1f44e418ed60c541b24df58a6214525c3c57b0bbd2c6e3f7868892ef1adc35349578afe15f401a4933a4e20e7a46ac20701b91e1e499852912ad1e0e2bd859c8ee30c741b7474b812a024c36347318fe21a22363c5730bad18d6034878b26d64b649b7800b0d7d178e04a84670efd154e1df8427081514f6079805925c50f2629e81db079114f629e912703c6464a29ec1e103ba0794895444381f623521e4c1df03ba45621d6c3bb08360e161fc879500fd0b0607d8970857f06dc0544291807e03a420e807e851b16042ef422b8f2a01f20f9c1f32012038484b41f381ce038c7e141eb8aa6071e2558512838b199411580350afa098a0b7c39903ae21e20b6c4ab0a9e144a0aac5eb02a901de154821d1c810116022816d02ba01dc8ea8281205a0a448cd816502c6441c0b7914a8387036c24a416f82124f648fe80e72316074c04880690dd647ec234877f0dbe05bc03f803d038905be20d91fe8177016498e407782da01141e480bb01be05bc073807701c20a3484b822100d205740e181c727a644da0e3c05512ee3c3c0ca834523420e9c97181c70d4e18d434785690d75070e8bd86c721e2070c97691a08387040c049815d06ce110c14981a9024a1d0429e872b0d8a465412082a70172006c02c86eb0e96469a0b7c04502de0b0405d83c902da01140e180df02ba0a0480480e303e207ac0f98fc3070a01544bb82811cc61c740838345207a0e9c13d90150bc60afc0e386a70c6a15a424842bf92ee2aa405c8569057d070e110828103850b0605d80df02da0a3402240bb82da057405d82c1075a45ec0b2816321ca4f4c89443ad808a4bb41d645a58ac2116e2398558875b01140b683c901760b0422d85a50759134601e807e875b05749e983ad01fa088403484d102ea1184398816322d211b4234916d22c618c47374731868a44da2d2c5a5017504be318861d025e186a384c5890ee116960ca856108e6110229ac5a50b561992268d1a102c6455a22dd2ed044201a41d6870902ea11841b380fd0d8e01bc0ae84d102ca2c6c84b845b012e46c406e846d05b246d2268c3ad0e1205d423083670d8e057422d853509aa10ac33e445b8ac24f64268855501fe13f422d4709a22205948d046c78d8e44dc0b290d28d8f05840b190f08a6b444488f911903ba11a40ba40bb879208840b6804501761c247ff81c30a6a4bb481e42bf857e1a9a2f1c22100d2024c2158431209a411c0258e4c8a6b05741a28385a7a63fb20e1c38525da1b1a05dc04501f205b40ae85350e120ec410781a9038602ec7e14535808a0f240b6816f076203e4110815d0502083c0d493b10d8d0f260b6870920460b048cb81651be90bfe1e583c90cc90b06022816d0523) (q (ReplayFast.packedGroup 6 0x20f4852c5ef1cc142864c286ed00e6486a848c7f50d151bb620d8419130211a40ca8985082a0364066806f00c6445c7c99161030e124c24a81e3098615ac8d58163101e42449038f910dd9427e037806d03b2078c7ee509b8f4612ea84bc289244d4256039806f0cbe194c26f50938f22107a848c0e90efe3a8436f800300f53f2e06c80cd1f961252846c0cd2119423e0668415211b036424a480190022392845c0cd002e3bbc3e890898be21a9a83ec38d2075413e3398fb9a61e4a227c0c027002e19a41f649819f021054039806d004e005c4c08561209e416420b83e9209125467c886a69237246c49183d912a126067c08981083210740398561244126064c08f8120fa158420a8027002e3ee41f4856b23513ee67dc807300de008c00b80e7211245940c381d5028604fc19f81a92106473a844c4150836421490e508381064faa7dcc415004e005c1f4806f0ac215ac8af816323513e067dc898093131fbc3aa9288930b10548424981a0fa420c039911b01b244742b083571312170c4c289811f021562841c41501b20334841841b2246421e2b08492a10b009c00b83e8a10701b47eb90818ac24092111c22504461dca83ec41501b203349f849a39322268a83bc5790b3926462e189908f231e443fb4fb9882a0d5c7dc45bb8eaa0cd22dbc5bb0ca616da82bc0cd0425409620a88389fe700341ff4215819a08527e6cfcd22f206c484a4fcd836e06ac8464f818cfe3e027e5c027002e17bc1f54fb9830e13ea7d8c09507764adc2234fad86fe4a9a7d0c0d9004e3e82773c1db1dcd265e44b88bd047a265a7d5c755065d3e9e7d38fcd1f6606b47e54fa79f4e3ee40d88ff29f4f06dc0d58fb69f4b08f42cb4fa18bd211521c2c013000a0e127cfc14b02924bda7ccc5f30d4d3a2e18d8e8a9f23008c00b813f06ee050a1abc35710730364066849286af20e40ae80d9019a139c2ac83571f3e0d7c10b435781b215640ae8023002e3e640a183571f213e66037806d1f323fbc0af8fd69f3301bc7cc816521a93e4606c85591f22057406b806f0046005c1c98fa11f3205947cb90d49f4301bc0368fef068a40fa7cfc06f00da402c89c8f9982ba0334011801702c2058c1af821721e63e5e1ad81429f230574066807100de01b40118017204a451c0b08163220246640a18357042d20e61b088389f130e0c94a8f87873a3e0e3be880c8f531d5419847a58f4a1ea241cc8390a4620c27c0c07300e23dfe2bc85b88fd71fac35f4f7d83b6077494740ed822e04340e5404d809a03b40454f7788fe10327b8c5810bcd3dbe30885810b653db606880cf0c3d3dae1e084528a1f143c9554f618a1606727aec06703c622527abc3cf0cc93d2602e83ee85df02542e882210d961afc99c873b05de1f24300493392661a2a7a1cc4d0a5230ea7a0c379039a074408592aa9e7711ec2ec83cf08a9272e4e5851f0a3a34fa4e5cd9d0a523562436c19106d9207e40f886d139604ac56b486d824a04b451e481f93da2a140938bde8f532064418812d103d1e963d288510256217a3d2c127024a22a231fc6b924d90fc61ed83f1097618fc321859510da0cc21f8c7a50f521e7c3ae83f09e6f0f6c79ac5730b213cc61ec85c30b213c662e992cf0d550ade2bd8155056e177a730c5790b3539762ce859b00be39824c6c3e307ca00d249bc383073d24be02c80c08f3b027404d879c91bf0ba431348bb8ae6164c3e2ce5d0f8922e604b809b0be6097416748b5812e026c181889d849e0b1a38bc71700fd21be4c6852312c121ae437886a90ef027404c851690c714ac296892690bb218c294885c90eb14a4497486f8a46218a100c09701320802421c5f70d590cce303863684230d7c79d82110666210c1a9887706ba20741908673111621a609592a290870c0c4348371012e026c16682c70bda17cc11c886f06a6210c45d486f84720d4c33986890fde1f043aa8efd11723c6445a486d8f3e1d62199c21106be3cec04b809b10f619cc43488ef06661fbc34385bf0606237c433c253058d0cce108887b06be3cec19988550eaa219a434c371012e026c1858f2490cf0d741a98823113a0c6c092833086673cc411c8867023a0cfc44e831b276e0cca433c371107f025c04c81ce84230d7c79d8211107d214e1b9809701323d2241fc35d06a6208c44e831b107e215409293b7066120fe44e831b012e02641b9922b0fde1d547a1833084233cdc108482188ce180c3dc889484230d4c1ae82a71e2e027404b8019013600ac04c882107620ea4108883f0512214c7ab8f3504e2098c7b08155014e24da429c029003204f404b83671e8e41a41559108907f0ea41d88029003204f404b809b013220fc7ae8f4720ca0abc7a0910521ee0d1413890fc907f421c892918723120d14157918304e245f2108c097013602644298321042220fc1b79087230e1dac15783151df920fe153809d0032026c01582891eae21bc79a815504c5084640d80cb0422027404d886d10ce0534434828906ce21bc0aa883e90d3032c04e809b0132452c1868517229a142c434486d813a026c0b6887510d20e1c41f815510de0a2428391f2907f214c15380970032026c015826310da08f47a791ba90430d741a9835f1e76208441f4843a76e3bf241fc8531e8e4edc1b2482180520d7400c8353027a) (ReplayFast.packedGroup 6 0x14a4455400da90e0004006822a901f19842dc47eb8af617ac2ce47238c563b04345471f81d20e1238ec3b707f51c1607980be8de70aa4405461988f60b7c2ee8618870b0e143f546158a3a1852319c3dd1261185e24f84c68c2b14ac2948ac08ad317042e28e108aaf17042df8d2685df00e4177450f8232143a27cc665078a13062c28034893719bc95786aa87eb0efc7484357845e126a177c0e11d6201ea112c4790a22155a10ac111271506561bc86b52111020e30a80db0c2d018e048810703b64bda012d025004a0854177841500c6106420d8083032a15a4037806d0dea1a9c7e59160832b01bc7c08ed48107106c2b0856b00de020c0ca81d922dd0656037913a8107106c2b5806f2276106420a8083019a01bc00b8eef210a41ea041c16501ce00ec2ae81b70105018e037806d004a1bd410a8e3d032a246c382871f1f6a01bc03680250ad615847f7909f1fba157417780e3036e01b4012806f00e23f8410a846900c61b3c7ef406380da009403780711fc20854234806304f63f944c086cb098212fc52d8323044a191439286db03f60e641a64195882a3f2c8554025882a211401282ef09f205844078215083610644c28101082a06541fa84bd09f60d5c8d581e308d2039c750419585de13e40b082150836106401d8985020210542ae85612356039c0ca8c5889f30bbc10a898509f2057c31946dd8c9a191c26f4633882a01b44228633082e401227cc6dd20490fd61fa84f88dbb2614012821500da1b7442484e3106e15842619049082e416236ec025130a20f434587f50f1e20c484084228cb71454a3f463380da211480643f5a08a0d5a1d1c6dd0d55023e39986be804b261482982ef042a105406c80cd0c6600940478492857f137c279408f82ba0634047908b057e009c06c9481020215841fa865b074619a44b2891a87eb07540369033209203ac26184691d410afe15f8101082a0364066806d00c64014819903903aa03ac1cc86f327e207f2012c21520a601c40368025057e407c1a29038857f105c038806d204e01b41a29040804b0854829808f0c6606340ae82ef0202035c038806d00c6009438e90092046411c81b81d5076e012407583f5257a1b044d1821b205a405414e82a705720afc7e1471d8e3a0e8e1d18e648e3b08548298633082a036406684930e3a063403685610ad21c8c0ea81e320151c8e39186a708c601c40368965203e4014819904909862602391c06d0cd2196c72d471d81ae18b61ca80bc811f03640368027012a023ca40871c811f023c38f841501b203340368493102218b440983d71cb5023e047806d1f7e105c7e3471f8122023c04980d700da008c01287051f6e3eec14e837903411c1606680171ddd0fd638283f5279d1bce391871f26521dfc1fac3f502a118ce829821505de423c318807100e616dc319836100da04040388063060e09ec1ac85a31322409c8259019076e012410d88150de61bda4c8c06d082e26444cb9010a11701b480284172019414e4c29053042a106c20c818d2355414e10a841b08320bbc20a80d9019a124c073803b02ba040401380170aba15840ca83e918b30754080908b26521c8c0fc81b7216d0656073819520a63164845cfd12439414e7c0905290830754073803b108142061eb882aa0a73f2c06c80cd002e124c24a8eef1c99411626188369fa3078c26181509f4314040cc4215882a211410a4f91906214a44154721883a3e2a10ac721042a01cc20a9085234a10748d74df383aa039c4204215842a0754037807303b242048b24215882a036406684930e420bbc0b280e7007608546f98722842b157439082ef02ca039c039802303f206a410a81a11f9908560d48214815706dc05549a38126088436040ab81c602aa390d0250aba01b4039806f1fd6397c38c82ef082a036401380170ad6401c0af81d50ad2423c1f4908b208a3f0402489650cb606dc071859b03f215ec3908455257a413422e80aa85df105406c80cd05de124a4c0c0eb12a318d41ff86ed801a194600986ca85df1bb44c2807300da0bbc328856b200d194603686510ad64012328c06d082e15ac80642efa1421bb44c0807300da42fc32882ef1fa518b62b489a30d4d0bbe03680730ad2061c38c81d9082a254406b807300da009484686330bd217c43168fa1206a0a7c829904d205611b417749a38d3a0364066908b092919464c286ed0ca201b44d189651fa1268e4c289810a6210540118017030e050c19f8f9106b613dc84a859f1346430e03980710cfe16e27c8c9850dda01b4825865112cb105406c80cd092a17bc32d4651930219444c286ed1f2242fc48dc5690d4d196e20a891a8ca314c406c807300de01b401380230cb6194434986f529024ab426f84c30f96259285fc06d0046005c3358e39216b061c0a150ab80de01b47f484171fe13e467c8806d082e42aa7c8c06d1f223f62855cfd11f23061c7c850a18dda2614039807100da408480f8417204d21060b18083810601ea376c841083a1bb4850807322394286420803f083a1bb44c0841500e601bc0118017030e459c0f18839108a15748d780e702c601ec372872503f206a409f40ad855e02b2422c56b1071210620a883900e626143769115030e01bc8ae8023002e15ac8d28163214220f47cb8848907b17142e18841108a)))) (q (q (ReplayFast.packedGroup 6 0x45d6068855a9ab7356c28e91749ab7356c6cf529b87b6340294bc67f0cca13062c184c0a423161490850c58cea053406c87b18f62131227cc67f09f1424633792a8926342442c945398a72431440347c58f8a24c2949c24904aa00d2948c5230a4a350a947c5f70b6d49be9378da2a517148c92351eb8b7e47aa848c79f2121457e339915ea507119c223528198120cc2937c5291abd49b61c191278bf2449a8cec331233a1312935ca5b0f4215221f8c12b07e13e1e1768f86a4d30c6c0958330a4cb06440e54e7780b639da92ec51b0a462d4292dc0d9251a44127b0cf6124b315cc2ea48bb863608f445d5257a52649567428330a49f0c5c14152478a4a34e2922c5f50d4d49060e581cd00aa050a919d2330d11465e8cb8da6a47b04540ab523b84ae167a762c5f91d89098609d8261068148e671d923780b2073a918c5f92115489613885b8a2b30f942cf4dad831a4fb26d5d1591b5935962948d64945704ac5154bdd8a4614945e24bcb97ba14a45e54d679ace148c2928d409acf36ac2948d66a44311e422a521d8cde17e41d1521b8a4a34f290ac57923fd484613485b8a41715e42cf51ff880a436a8fec5ef20ed47ee2f785a29c77072c71d81ce9aa7007401983e89a6f354c69b51f999e2149468451f784b2168a8f5c2ed0da9479e18d8673069520960128824a3cb27ac28e89e8a3c715fc12585a0a3c311e48e151df8b7216cc135861aa3af14945e94befa3ae2fba8edd31d03a1475e292851b17913bce06582171de5292e525843f144d47560e581cf01de085a8e7c2ed073907e609892c903f1470e1e08454a38319bc9515053a0a611528dec205076546e62f78e62a36b3e1c3564f2d8fea17147964ec59d8a23928d8c5b90b6a46a623f840aa34f422c1c18f8696cf2d9c28f8b40a34b0f3c2cd51a1847a16fc7d2c66f1f4946763aa87aca3370f0422c4fab85da08f47454fa591ca48e43f786411f5518f611e85bf1da23e9431e87c4a3334e2c26f51978a4a146c6ab51958bee18da8c9c5250a3635528c8c3830a71409609281ed20492fbe5e5851f17dd35a66b4851b0a4a35726f7c31b254535a66b4851f1bdd33068c88c990a3e33028c8c51b0a4a325a8c7c05d07d5462e2bf824b0b39462633f866495db09a42c28236959b4624566852515d9462629685271acd461e07586cea30b0e0c575d22b216e1fb42af922f25292b1657585250a4e2b12554d185193214b455451858a4a149c5514aeb9abe14b45754aefa30a35a42968aeea30b14942938acea307460c541cbcb0a5a2a0a8c1c5250a4e29f2542cbcd0a5a2a12829c5ef20a5365628f8abe95ab365428d852115a936566ca852715a51b5636a8686a303147c649517f9b42147c6a1517d9b2e147c69c517b87063a2a8bccecf1e6945d628f8d409a6f45d428f851b1a6d45de69d85251b4945d669a85251b2945ce5ed851f1789332628e8cc8955714ac5554ae58a562b928b8c51d0a5235526f6c51d0a4637b2572c51d0a462b928aec51d22b945b602f83eca2cf14742948d5ca2bf0c6c3f28b1aa2bb14a45e44d538a3a14a42918d52a2b314a46b449f5824e27d28abc6470c9616ca8a8c52d167945365e2852d14fd452e2948acca28f14a45a551458a462d02564c52915911ece3d9878aa27314a45a151378a5214ac53e512b8a522f32894c52917ad449e7c3908aa24b15cc18d8677220a1d643a9879f0ee612d449849c38256270a88fc23d11d323a4915511b86364ed2666c523199944562e18f36a22314b469c510b8a522b12884c0570181441e11e910586360cba7abc3cd1ead440e13a8636a20311ec06e50ff958643f455f852515a943f6293852d1a6d2b0e29485230a562b0a87dcadf0a5a350287bcc930a5a2a92879cd3d0a5a2b6a878c2e9059140961c19024a1bf03cc97150dd88de115286dc67f0b6543561e3847708a9305e60b880c91d30c6c47445bb8b761a225dfc5bf0b862efa869c76b218b19bc39850bf86fa3af248fc025123d42de1c18ebca15700c400f8142a143199c35986a6a13f12b401a508fa7921a22846c30705a1422e33b83830d59422607d81cca10b4a2c165508186fe239494282caa0f70d9494f88e4a0a70f3c1e0859aa08b4a3435650338b8a1a12813c8e90d1540963ab9288a03f11ec30d50198af24042756c3031d59404633d85b29fbf09fc14082d09f970e0c5d24fc78bf236ea4e8c12d025627422ddc5bb0fdd12be2578664938304b409589c09f7f170c4004e638cce398a184c30905a13eee1ed920e9f0317e491a4989931248aa7b0c7c310121ab27a7d23124553bbe012889e9dc7094c2d14eb384a61672758c7ef0d093ab612982d09cff009448b4e65845e0b6c1524e11885616da214c4290505349e2fc8f6698b30e1c9d38b87a7021ab2560c2df0c35268e33b8e7e8dd705fc375418383ba060a0bac1dd02e9265e7ad8f4e932301a477146178ce2185a056c0430159261603489a2856f1a9415b498183be3d824b2c0f31d591f8e07593e28893118c22447df83ca1f8a3ecc06b0fbd02ae01c87d880830104055462d85c63aca06cc3832529009e34880d7004e1a4c06c947f0c59234e2f58b8691730dd445c484585b6234a41ec17924d520de04880930ee1205616f80dc902711f4266855290230ba41d9422b9146) (ReplayFast.packedGroup 6 0x221c12b85790b3e47f42ce83d316921a5c35285c5166a0f941f192f3167a0d0408e922b0fde1e8c25d849d093e199433f8b3ea443160c20385b88f6f197c28a8519079e48822a4c54903324c1c3db53b78b0216d2849c46f0c12177a7b6d0930d091146228851288670c4435b91fd0c6e16742d184750af6187c7b682e305060d74029843301154df62b9879f0f864df42c953b586e20c2c35b83b2a76319dc6044f0d8cee3c3494a40af8776118c035809503b61bf49e781bd16fe4af422393ab032602ba9d7c065284d0ebe04d82db01b90e961d783a50d4d4eb621b80f725df158497750cb82ca058c86553a98af61782939d2730eed4e96074807ea74319c495251c1863a47029cfc37d06d921b6190886c92070e0c481539d8bba1152939c76906d93f96291852710bd258e18d8fe486db0c741b641f7925a148c4b1407d81ce07dc939807ca73324b4491c5230a4a248a760cec10d0d4e4e0af839ea01b05840af900ca71f11a42a54ea39d4601fa9c3c32106fa0d2a9bed25904720a14164494b8be21adc1858636925b24b4294894aa6bf08cc1524ead86e23ab299dc15f267543f62f4935e84c30ddc1304ae58a5643f256acae515a94d162f98ee2815b0394056424d8be609327cfc0671f3d208604a88209efb074c7be4533812214ca841c0e721051ffe3ff86bea677075499853378e6e1b9403d9319800a1afa978c04f011549562cd918b1319478e1ba86a6a30301741f450b581f64e52829c31d1fcb04949514b93a4aa4c82184c0b5061120e602c805d0391071633485ef038a0ddc12b859d06a60d6432c86611c9a0984779883925f124ae1bf91b48f07026404e85188df3026404e844110ed1a0632a8657023507162f78669038a0de412983070b46167416886590cc2194c37c45ada30215fe64b85291951116e14482ca86271474294892a845b168c2ce857d07d107fe0b2815f1fc907162f786691c8a4cec0ff91e323ee42942d1859b0afa116c32c857f0ca6198411c822d0d6a18dc2fb84870fa2187c06980d7038a4c6c1b18203026607240c883128aff0dcc35b8e4d2689116e2f781ff04f6168a116d3871a6e4c6c98c937d045a15620ffd27b03fe017485a41ff83fe15ac99d81ff181649ec22d44f98b5a1992267c3730412074222dc1c9255615848294313a2ce356c94c92330fde0e0c5c941ffa4f617bc722866906264bc41c781ff047209642cc824b270e0fa472e832b005a1e0c05e84cf09f2116c8298d36899f17bc18981ff0b3239743c18e450cd24bc41c780bd24f6092c19586650d0234dc267905283ff19a42f792f120ee167432c86610ca615fc2bd8649268a0164029805d0d3e0a0c0e8836304da07fc249c0db09254bc61b986b725e208140799336a71b07ac06e4313862617bc722938d1a6d47e68fc85230a5233da9c6d2ef0a2611bc24953879dde23a448f424d8afe09342ce538383a207340858eb6a6ff01740a1537d9e064c6c01a5323a64633ba9bbc4ad07a14d761bb81d1039a04d49ae504586fe411477e53758a522fa29b9c54f028d460628e9180a6d32e642948b96a6cf0aa41ce5365975214a45d35363a6c6315428f8c32a6c7146c2928c30a6bf181c2f044af8cfe12ba9aec09900694d6e422934e8f074bfc3c153598d3e07429abc5ef0b3904de09b80609993332465a5291932e47a485182af237536ae9488daaa66b027499a50538bde3914289846f20a54d5634f8636a6a70dfc1b64b938ed24e9c4748b92a6a3148c2928c92a69f16dc9608744a59b067c966534d85a60a8299bd3370d4d4d2e16982d90bc14d2672e88d2a6774cec3c1534785a60a729a2d2f11eda18da9a1c37b24694d0602f859aa67b08a4151533b8bde15ec72e92fea66f4ea40e65335878200d2999c4590afa0f042d047838bde1e0a998c10102a14cbe18582d0a657520405e43cd879a114a3abc757065d14263b487e50a120db2993c2e50c3d4c069808b90a64b19dc7244ee789863b9a991c37d19054c861bf839ea5ff15ec2f788d30bca08a497f531f88a2234a98dc4b3033e4c649108518a633144c28a8455033e08b2604d10518123922978d2f10c6d3c163378f0525314c5e1449084a5cf0e0c973531386fa31f2986c03b00f94c06718828919054bfe2f2860b05394be62ce86610afa15fc1a092f5826a00d2979c327065200d2978c47509254bbe2398492a0a33fc42619050a5d71ad472686370eca02f2919c66f24650e8e33783a2a5cf0e1c61152e5a556073a970c37f06d54b761be8a08801b01ac00652d7870e304a96ac763100d0436086810f0cc94b4e0ff80dca10b3bf41bf90849d6715ec2f68eb2a5a33d644724175844205d27a0c8d501ba02d47a052cd89661452965c38717254b0e2df92c2a59317e4961c38324694b0633f85b4a57715cc79852b78a3e2f5a605c0f301752f0660585c117814ad62b985d290233e04762837b10213e9611e8fa4a04f08f4498d0270c8224c294dcd9d0a3e34fa65cc38307391286250849f19712f8e1ee929a97a32f442948be2a56745748b952b18cee4aa61c192a8a2ff08f433b910724b60c6c3ae84ff0c893b262948d809b0f355c28e8ec89aaf355c2948d9a9a8b361c2948d44a2cf459c8bf52afa2ce3682954c5f905da46d294fcf830d59305e1c18c172115)) (q (ReplayFast.packedGroup 6 0x265c0f0806b013a025c04680290136026405190551f8a4004817846306ce04bc3c2936b16fe4c1c9b78e9d032e038c80b81a90362402c5388fd6825f027482a83bb08c600b400c83f9082a105c1f590488147078433d809d005a006404d809908d2130c0518fff205a0d9c09783ff07fa0edc20a83ed208d04be04e809b205a025c7e1846900d602343c2936b16fe4dbc74e80e5202a09ec81b40a3812e02643ec8785260e04bc0518fb706ce041c4c0412f8fb21e243d084c308d2078404d80991fee041c28582fb070e1532051c7d926d611a40f0806b01aa034c046809901464dbc0728ff904ea04bc2db4997813a025c046809b01323ef481e8ffb205211047f380a3207d11062b0809d01aa00b499580990881028e0ed81070776118c261850b0fb23bb43c28789260e527c93389810332111c0a8828b014602947cf484d9376207433b809d012e023404c821112160e0c7de903d1ff6118c42688bf06c60c6c0ae899704721d5c92d8c0901c63b9a4cbc84d013640a404b900f0e5e0b1c4788f1704ea401a426c09d207a0eec231809b2052025c7de832d06b23c5c4268fe7029a0ffc3c2878b0e524b64712901d04e209d48078997008608741205007813a025c04c90071f7a40f47fd8fe7203a403c1dd81070442010c440500781320d9c7fa83451fb522364cf836c85f7026c04c8ff71fc640bc3ec82fb1301207640e888c9f830d9c81d488d81a60e5404c8ffd013640ac81d836711e1207604d902b012e0d7c1b0835b1f8209d4138888d206a0b1c80982a910393f0604c8ffd013640ac0698019005640841108e250e662dfc7e0901304c60a9c8034fc1813640ac11080991ffa025c7e080d3055a401e3f3907c911b00a41b0938b1fd60d6c04d902b0196025c13a8271206a0b1c80982a9029a22342719429042e401aa14c0290032057c0a18fd287df00b400c83eea84f00cc018832a9cc717c47314a97a84e2a5c2918a92a84f149c2958c44a84b068428c54238b864f72a10d4210a4214745495421952a14ac621541f8a4a14b454b4155813602740aa541d859e03c4971529f86ea093c164431f86fe4a7c9904121863e0484198541b8cea05341c1839d0f5e1de2939c37f24e64c82a0cc5110aa90e6e742839aa61f19cc98791048f03190419744a981e60f862378494802b0ee435e80150f0212a428f83e0a82b14b4512541387820fba3cac79501015046574851d15bd503e33483e6a81b1da49d34cdd80a63372a05cd0b0b7e3442a04c6671b79501e351869b280d2a2e56f812b151550162928d3aa73f1da49cf5247a48e368aa01c6691b7616fc6d754018c1e42d29ffc60f0c6d4ff632680d50f0615529fdc31d06df0a241b753f98bda4fde2c085e0a1e30df4913839d050a43c29f9c4cd0e894fc63fa8686a7db1a0c27d53e784a617cc2ce53e5850602241b153e3890211e414647fd87321ff29f0c6a503990bce17993ea8f631a4c35346af8cea1ec435741f9820207540fc53df8cde45e29eececf22294f661c3832106d543f62c090fc815b14b405653d78c0e0a329eac09b05be42d29e9c6a303954f4633f9211244200d260ecce3070e30729e6c46b07094f2e070807ea78f0b7c152441188e210425cfd22706fa2e7a2c8c3d90b211ebe3b187af069a190c26353c59f0624da0d6d06d21de06b487147ff88d61ffa760cec10c551cbe4cc8899047a22fa378c72f0de14f0e9838198a783041c0a853bf86e60732891c2330539447689184c322390bce9f982f2a77703f424a4425884a0fd28e1c3bb08c60fe2865c46f23853f3e00d93ba83ff432c0ff8fce8e370874154871aa77700c41f543c5806600c419583c4a7730de42f690a0a75304440ab51e1809e050a1e3c477078e104a376c6f70e761ef42e446358c6a1bb41fc51458f6e146428a91e10b3d39262f593a8910b11b4302488380ce01a41a74881930a023a1c5c5f107151ea608481568db304ac3d4458d9c922d2c2c68b490b7e2d0c5a286d90af2167c11c888311d22c1a36cce49169616345a485c50db22cd22c6ce491696451459f867111062c1c2c68b350b862d0c9dc8b448b1b220c5838e4916964efc8a28b3f0b1a2d0c2f785a304724eec916458da78227644418b07278608fc11d858d228a2cfc0a68883160e0c6c7248b4b0ce22214440922d0fda1d7c1a786bf0e66457c25284a70d814f0e4418b071c9223a45a553c1a7820d7459353c1a28a2cfc7248b4b09da2d0491687ed245e46445a653bf9c922d2c36ccb3d07a6451459f8883160e1b644ec852309da2d0236cc49f025612ec36c922ca77b127c8af858d11d14eee3f787551dfa2c5a8a2d14511062c1c7248b4b166a17145a485c316862d145a6866f277347f488dc23922354a0611c88e8a28b13848a24e499c922cfc2718b4111062c1c1b0835f13b22c9c18d8b4d0706495c0958b3c9c93220c5838b3d06c227640958679169a0c6c1b0835f13b22c9c0a692811c9145165a088878a462cf2441c88306b62d2a441cb4511062d0c2df85c31692221c59a4f4f870648ca443c88706a62c9a443c8871e9e2d3433f8b3f232212245a048878ce6221c91587ed245e1d7c8a285b504ca4e1c58b51458bee422c5a64887967a15c491587ef110e2cfc2709144910f19cc24f87e506422c5a441c66b1106) (q (ReplayFast.packedGroup 6 0x26401083c98392028a1cdc8cb274224a2051c86310b9006600c802b01450a2e14583138626252428f8926851721dc2b2828a85df4f1406c428b8196084410b40218042025c0168029003200ac09f935d0285028e1838262808b028c022886e81c31a4c06a86f8808b0384051804501960a2c00c835f01aa00b420584e9042e025c04c81c900523e5a145c0e101aa00b4022840b0146027404c8f0115a903861af835b09e2028c06580970052006404c821702860724572886a8147011406a802d0146138c275840a814724fc2948960811b0c1c31b40638bda1e72022c08d008a0d6c4d24045811a0d6c0468045012e026c47880630b6e083c10888990146242c1be828713620a2407090a2850f027404d8f7081c300e4070809d013647cc1d691f0841f025c04d824f035b09d416341458cae19842d94063808a0234478832d01a6027404b809b00c60a9c45a8375049e22e4485838d058e0b3c4cc837d060e17b44dc89b1127e17040d6814505160faa0d6c999012e42641f7858f215d0516070803927961b84394824123920eb48e540639e2e23c403280d30196027404b809b0132084444c80a312160df40a289b9062e0bb48c691e9240242a4901914f050e118c1dd80e10072018a0a2c5f7013643f44d889bb05124f649c0908a814b00e42e593cb01431ef4374408d808a02340d6890b014226e445f80d311e20e341be80a5041e0ba41ce8145273e1dda107c37d117e0c6c04c820f028a4632107c09701360bb444c82c704723e740d78756814b011404681ad121623c41be80d3071a02844dc80a502ba22fc06a80cb10e6083c17782ed11320de477c849685df025c04d91e91d1642a47ad82ee841f034c065831706f23be46b340a1808a023445f81ad1216034c00c802b041e0c1c478838d06fa0e6c2f785e904c602844d8439b860e2264174809d01360e6c4bc83c9051226c40aa85e5133215c48bf89ba87930ba45cf439b813a026c04c85190cbe17944d8823585122e7a0a2c37d117e025c0148019035225840a2812d046a0e6c944420f808a023410781ad0d4a22fc48580d3013a025c014801901360264478838d06fa0f241638379047221cc7ce819312f2145c4b08145088604b411a90ea87930df445f809d0032026c44c83c9047226a488289b10ea60a244cf9226841f011404681ad121622fc06980190056080444c88f1071a0df41e4823904c644140aa87531362267c22d4201812e026c79241ad814a011404682011e710296022808d04220d8a046c02906c202941af80d3019600641c681ad027a083c7a3809d012e023404c905d21ca438487190d901c200e40eb841b08c64eba0d6c02906c2025c00c8099035902961b080970052006404c80a5035b06b40a181c8835b0d7c99f419b863a2e4a052c35f0196083c7a38019005204f404e80970132029405788e70836066c41384eb106a148c41d419b86be106c0cd88f709d6240429189048337025c0f6905f01c200e41d640a5803200a409e835f10aa034c014938b071a02941b3819a814b026c78f90e7014a43220cdc0971e2243ac86680a582c6206a022c045014a066c108857927ce034c065831704f647f20cdc0a5008a0554140819b0422028c04d88e3120e266c449828906fa40a20cdc0450be60294140815501a6025c7568307071a115c48340af9f9a06b2052c0a3008a055404e8097011a026c04c82110336111c40b89b112163c5c478844106fa3fec8148fbd207a40c47f382890516039423183bb03b6041c0578a5b25ee10fc96380a50331111e022821108ba111c483445d808a066c0aa80d501a6111c30f84570d6217bc31b445781a6035430f89a11356266c2fc83832085111e0aa80d501a6406417d85ef0c35110604d809920563f047fe42fb8af219ec2dc827120ed066e17d8441088e115c1bf819b04fe0f2604b809b2521066e065802900320d6c0cd888b031e0f2404591e10d4a13ac41f8ac288af115c0cd889a88af0df40aa89b7012e026c1449227214647a43b582af062a46ec88282571181111e0cd844110f60f242f788ef05da3c5c06580970032026c1b0827f0116139c41188d1029a44fc8a482ad20f1110610888c304220554484819b10fa0a2447d8441070e243a220c09d012e026c85183eb88be47ca1e4c0cb00320d8413f808b086a168a0cdc0970136219a022c19b00890bee108890b0792025c04d827f05f50f261be88f085f70b1c94888988363195c407419b8196006422b41978552419a097d0610b1e41aa050c0970136028418382c68143026c44c872f051246ea022c0a1103a065c022819b1336034c1ca812e8337027404d85e70cbe1e0c49a851f12e501164d5867701a600ac13680d5013a025c046809b013217dc30f85cd008a118c1ca8211120e238c1c1831f1f7a3fec81481d301c64e420cbc0d3005609b404d809920363fd41ca901d04220d9c461838311e904be78b80d301aa026c2e6861f025e065c4d5838711c5065e81485d1208504be069802b04da027481e8fed068a408a050c0a10147034c1ca40a1903a01ac04e8097011a00b400c809b0132213478b899708820f240518fdb1f6a3f8c7f78fed0a1611a41dd80a1088e11747f4843107d5028628583670f361e640de93db258e1bf44c0819b0142003c3f340a39e2e) (ReplayFast.packedGroup 6 0x4b1c07f802f077605d4152906506ce141c0ce417580d239cc73885cd089613f426d86650bb605d226dc4db0ab504be0f7820b0222417404881dd09f2418c034803102260454014802301ba181437e81bd09ae4b1c07f802f1ce639c4838865b20de142c4c0836720ca0a942ed85cd0cca112c1dd906d09ba04ba32dd05d0cb6194603485cd0bba05d60ba90648c0b39cc738860520e211a4232906d20de176609785d9102d18167398e710b6241b4302846320dd181630e848f1e76199426d85588b63136409744d78062044c08a81ef022241740ee809109f2418c034820b14b61cdc01784d720da118c8378e250f7a419226bce731ce214d42158f768417008c01480df272907be088905d03ba03fc0118029005e41d410580df01ba11c4239846f20da41c483786a90a1607bc3e98799110a11241e3c5cd054a41920f7c47320e211bc837850b018a4b1c3d081990a9606a42ae81ef107a417a105d075022241740ee84f920c601a4048820b078e296c9b787a126d6135c25e85b120da19441ff45b1897a044482e84d920e21f7c27e850b24a241ba26bc17f02b10f1e089811108da11ac233907120da41bc26b83c6841741d427c906300d20444018802300521d0c329867f02b216c4105846108da11ac838906d0ab2120c748420b8b9a41d482e81dd012200bc44a8a5b0f724b1c39286050d5241c4105847927c6179c2f6829c841705740ee80ff004600a406e855b0ab213f42ae820b033a417c1bf81fc8b63044482e81dd09f2418c034802f0b611d0e83a811120ba077427c906300d20454089802f1ce639c433285810b630a94832822106ce16c414985d120de0864018846108a916c604880ff0e862dfc96393cf033a11ac23384fd20da49e483744f9822a044c0178e731ce209b427c906d0b5316a42d8866489f339c47398115022600bc13684f920ea044482e88ef04f23ecc235802f08de11cc837907120e60eec285841b07f222943c29065293e238c22548ef804600a406e88ef01ee3eca477c0290046037406f8e711ce60454089802f04da13e483a846b02224174048892911de4db2494c029004603740e9892781f6417a460cfd102a241c425e88c0922703ec07b905f1f66058c20d93ee8b4f008c01480f712f913e62d384f8921f09d483145d988f61764772490985b24e52040c73b26161e3436f83f9000e020244dc01f011520562c085dd0b691ef62ee82a48f6710ac734478b81d603a482f80511f651cfe26a84f68e5311ac236846720da41c4837842b27e51bb613c8fb285e709d4833429f9f6641a41cc80e704e2418401e82f3054e0aa4832822f09160a7c83685dd075a41ba17bc62305ed065e039804501ba3abc17082d720ca418c83382210d7e1cec3e483470ba2226c837412f88fe104a07ad06b076e1eca028c27920e603d4831805103161cfc376906d085e205474d8ed920ca00dc830812f0442065a376d06320e61cfc8358417076e4eb4838846907f21e2c96c8e2520ca242402841979c4a1ccc39482430502065a028c73f20ea243c839906303160144830812f0dda1bdc20a873b0f7a15ac9f685c680a3014492f490fa0e6188c45a46eda0c204bc376490b882a107420683bf20d5205623f80f500da026c40a490980da4f52483c3670339241616a82d71203418c47dc34520d123de83a846b08da41b4266907091eb05740b1938b20b51b0e15486c305e522fe25e84c3117d23be20d907291cf09c483048e38b9a0a92468c27f20c1003e00786be919f06a40d048cb83ae1dfa461c475118315842ac48bf82b6416a2e4c5c907f122d61409066915b0aa417a47b3a0d604bc20b8e950b931ecc2e448a5877617442248eed0f2e130c9b5905b1d2a105c20d906b1f6605f42de42a180d21bf436581bd0026112a10cc0932721002e31182190126002c8328e790d7e0b74153873b05421f242e68600843301a43658af30432088415389ff20c91c5e38b9496913711dc03986231d5e4194712873b0f9218042e690d48e2f00040058716912701cc83980450582183c4d9847d080a3baa445c17f1bf521f643e905f0302044482e81dd258a41a243ec1d320ba21ee0bf821490eb0edc23583fe90e7159426f486f86f202d40e8486b8be20c1c94f4867938e14744e44863983a0df463b485d99b60df4637485587060e1c60d44d387063072264c4d309921992426c84d162a0e1c599484d87060df4592483ba5ba285a41ad2e72645209e1c38c1890473b1c1568e74903b039c4d6481b8a9a291a40bc4dd0cc9203e407881714ea04ac5374817824a049c584480f93b626f409689d28e5b28b40958bcc87430e8439647e780b21e6e334941280330064167472f8cf60fde30393b6802300441fb46f9939a2b640958a868c3f106c052454d93a227d454644e78e160e7a22fc0f725e11176628837d196d116e682852919e5115e68a84478a52340a221ca1b0a3a28721e4ce5d07cd0e6e0128e7f0a52244a145c52b0a5a34ea051d1fd04da0a0a022c0450516028c1bb8139107d011604e8099079204741898f01088e110c02293a1073614a44a34447919e14a44654443915a14a445243c98792110c43a894d0a4a249a221c28b0406028a1e4c09701320f22220c2ed173d0a2e145802087df48ac942922687d7095c8fe4021812e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8483481e10dfa06f4171907501b6046483880c320ba002c8368293097a1594139855520de13f42244293801a0b54833878b0222416c170906903c20b6c8328093019e046483880c320ba03fc750815d061a067c924427388f25062105c479037f1444229400d823241c40c180c320ba002c836811120b6019c0118029058211cc82f80dd03aa03dc7d98163001a12f42b085550a2241bc04a877f0dbe244c839400d823241c4061905d001641b4088905b01fe3a840068095083241bc83585112485060e011802901be25c208cc11920c6044482d81e3001641b4261827520ce1e2c13c827103063ecc830803d00fe1ba49d7878d1fe5060e13c907308363eca08cc18320ce06fc088811920b506fe088905b05ae23ea0c1c78b0222416c0f1800b20da130c4a840c5868a416a061c11120b6030c831834520d20e5406290750186054e831811120b6054617288fa818b030c831811120b6076c005906d08d603141a2818320d1031606190630222416c062878b20ce04661a2930920d10316005906d08d6030c831811120b6076c0488067112a1bf496c878d018a419c1dd86bf1f66004c00283ff029a4ae2062c11120b6030c831800b20da11ac0ed809100ce225496c827b0dee4182061c02f018603143c5906705aa09b2062c0c30232044482d81db0122002c8368279018a41ca08cc00b20da00bc235907505c609b2061c1910222002c061819102320b840a8811120b6076c005906d01fe008c0148475216a41cc06e905f122603dc36f8fb3262a058c46041518016044410580c2823341cc0c8800b0222416c011802901860b8c08c846101ba03ec07e80f720be419c7d98163053d0466088800b0322030c171820b0222416c0ed8091001641b413c80c5a82e3eca061c681028a16cc32f811a8017044482d80671ce639c40a980c50016418c2d7907520e6030c82e809103b6046444a87510f720544834827520ce188c17b83830c0505460a9800b20c609ac1ca411982a6002c831826b004600a406f897c8187045c08c85a8801706fc7d9811120b600c41a2800b20d2030c0f181d5029641c482f847d07523b7c8328e2526161b7c9f784151d11002e088905b068a41a4062818300164c24833400b8222416c1a29069037e3ecc06280ff00621e2c005847f04e60ea482f8163266e499c0a884bd0816105438b4273818a044482d834520d2060c1c6400b8f160314088905b068a41a483a800b20e5060e16b82dd0306419a0dfc11120b606fc0a980c50222416c028905f03aa169c16b826b05ba419c8318183a0ca1e2c10c40c5818a3ecc088905b030606fe8348345033b09e48314183818a3ecc2308031004600a407b80dd05ca23dc4da40c58222416c01780c502c61ca482f90750c5a418c1a2843b20d103160c180c5018e11840a9811120b603fc01893ef082a102c25e815124ce4cdc83185af0e5241d20c1c03108c203fc063811120b61b7c98a8151097a200a097c11120b6008c014812e82a700c4238842b081904be44880fd20d251ec08ac34520c5044607f80311ce639c40888113022a4174048812f0542054c83a82d905ca0b7c171906720d24194831878b06ce01a40df818320da16c483885d920de260423292fa830704bc0a9907505c6418c0c182df0755060e097815320ea0b8c831806902224174172906905be41941b3822105b2419c3c582a101b6024407f80310e664b7c5bf930726de0a4c0ce84630b9a060a0dfc12f02a641d4171906305be419411082d920ce1e2c172906901b6044482e8115022639cc738853520da136c0df86be82a709cc399812f02a6419c16a906305a60eae712906484e7044482e812f02a6419c16b906905a641941b382d520c6088415080db01fe00c45bf9307052606742e685d1030713f4a3f906e82a7060c836815320c604bc06d803104d61354209418382a6418c1398fb300ca044482e812f05c241a416d90650f160a84067809101fe11ac44a81830ea206a41e3839707320eac82f43c78f160bdc839427382224174097815320c60b8483482db20ca0d9c834805120be0e643c5871b04e641820a9c78b0542044482e8091111641c423681531f660eee3c586cf11a1054e150806902224174048936f26d6225496c815320da1afc009800507fe4ae425e815d02b1054e150806902224174048936f1ea604bc06d81530e2e105426a867c82a700c40ae815327de105420542a1825e036c067811120ba008c01480c3018e077c0e981dd20e2417c834817b00a20b8483a8fb320c607bc83693cd082a4bba0f7c19720e504be0978175872a41a2097c4f920c601a4088905d012203fc01781dd03de082c26b92c7025e118423f848108f61bf4836907120de06f4285898107760d9c1e3844a825f135c96381ef0416044482e81dd09f2418c0488115022600bc7398e71025e14d483684db20ca0a940ba85cd0bba41c483784690a160a8226dc1dd01fe00c41108367043238940ce84630e6613f48378b7f28fe17341494175854a176c2ee86650a32136a097c0290046037426b92c703de082c088905d03ba13e48318115022603fc018802f0c0a04bc0ba906f0ca20a94931906509fa241a0bac03103de04bc2d8906d0416044482e809103ba13e4831806902260454014802301ba181437e81bd09ae) (ReplayFast.packedGroup 6 0x1f52048c8e7001a416c0288fb302c60314833800701be033c9f586e70ea2024483286f30d8641a2048c6e70ea203148338001005241b400380df091641d4839862305ee1f8c1cb839120d100a6006905b000e0144235846901f6002e83a802920e10006061800d20b6001c06780511f6600040b192e920bd0006006905b012204640038091001a416c0ed905d0186000483180c520ce037c06780511f66002c04990650d86239a049c1a1040a3b7a048c0c30002418c04880c520ce001c06f80511f66019495c8037007e00f407a906a8123001c067800b1ce639c4049809120ca417411781a113fe39942f6886f074a0e32000c0c300a23ecc006905b0002058c82f83a902a10006061800d20b6001c06f80511f66054c1cb80010dca0ea4392905f03aa207429381fc8003001c06f80511f6601ec09780010229054e06181518722001a097c007001a416c0ea8926822b001c06f80511f6601949b792b925be4c62062c0fd000d030e006905b20d20454179800d20b641a408a800d20b641a40f080511f66019400380df01861dfc36f80c720d6031401b803d01eb41841138007019a032c0288fb3001600d499a83bf20de41b43f99072818b003482d906903c201447d98065000e037c061800b018a4ae2063c0511f6600fc00380df00a23ecc005807b018b03ec07a40c3800e41a449380511f66024482e8001001a416c0058163119e05ba03bc2a7108900360058f12800f0034003906d00e6031403b90630f1611c40619073008a037416f90650432030c003906d00e611c4839804501ba0b9406340c3818641ca08cc1d520bd030e061906f20ea001c8368471001a03140288fb30f160194311819720d2031c41085e307061d2417b40c7a0d211c40f081e503ae416c838905f09b23baa061c00720da1ecc03b8e1100ee001c8369075018641a48318745068a135482d40c3800e41b423881ef001b030c82d800720da01cc3949075018e41c4232906f001a4cb2063c72920ea030c82d800720da0144266842b0052224c77040c3800e41b400586ea800f002c08c80c70186001c25e815a823301447d980c50f1601dc831817520e5001e061806f0232118c234906f000e41c208cc0c500ee418c3c58950800f11cc9968007082a421a003c0c500ee418c0288fb30f164f3483a82df20ca389439d930b0f1a1b7c1fd80072749030e062807720c601447d9878b20b6030c83a9073008a05d423490710052159c1a2906902f60ea482b40c3818a01dc831905b0f1611ac4a884bd09861694838407781860b6c83282e320ea03143c580511f6641cc311827120c201dc45685cd0ba21d348378f5321960a4483540c380e24cb483780c3023241b2061c07108e2030a08cc071023241c423980c38186037208cd073018a01447d987f310fa078c82d40c5a0ce031483940f591ea417a062c0c501ea035c98440f580e2418c03788fb20b5031607a9075008a01447d9817702a2418c2db8153293a0374832811905ae024c712906925be4c2c36f818327de057409780c4830701447d9841d20d6204c394899120e1054602280511f6651ec0c6906d04de41840a88182831b0b5402287d682ef05dc487418380a23ecc20d803d08c2002c1d6807f20de1b7c23c92fd20e222fc1fe417781ea41d402280511f66054ca4e80dd20ca0464712930b0dbe05dc836846b02e905de0288fb3121601447d9807f007e492c8354153808a01447d980db08c2054c0ba87d720d905d620d838482a701440a88fb281eb011404a4051916a09fc839815320ea011403680f701ea11c406e9061033a41cc311878b00a2417c10d86bf1cf24b7c154874d20ca1f8c16e906882a741cc022806d01ee03d423880dd00160b8c172906320d20d1442b905a81eb03dc839804500a2417c03680f520ea11d406e82e305be0b94831906520d2389496f874d0de6234207ad06d20e6188c13f80f5031e16f20a8c0e720be0634073905f267e1e2c83380e70762417a08ccfb301ce417c08c8177025f002c9c54119a0b61e2c4829066822317b4168409581fa2422014c0290186025416c8974818701148394029801a01c40149062812b417c833809520c6030c7d9800d02c60a7c83940c3801a0e5204ac00d00530d140ba400d85c60b94480400b8062002c83680c320ba0034230846908c641c40df906e801b002c836800d20c60464838812f03060254088905b004600a44a881d50582417a097c095001a418c005906d0222416c097815120ea0d1483482dd20ca389439d878d1dd221d4837924320d505460068152825f0034831811120b604bc0a89074825f030c82e811920e2144483784fd012a0034831800b20da044482d83451dda41a42e882dd20c9025608c9071012a1e2c0c1906701b604ba04ac11120b6053c0069063037a41a404a82dd0432419204ac4bd012a06f4834800d20c6044482d8067005e08643659065043627fc76f906105660a9c1cb92bf20cd06f6088905b001a045204ac11920e2030c82e80230052025483784790a2245d406e400d823241c400682db20ca0b8c83a809305aa419c3c5811120b6019c170906903c21bf40de829326de4ca406d80ff04e6417c78d87d50dd90a4e061905d001641b427e8511089241ba139c00d05b6419404982d520ce1e2c088905b00ce)) (q (ReplayFast.packedGroup 6 0x416201dc5ed0b120a642f0403980fe00e401d8000911711ec9ce411b8966046a3d0ccfb1a760f6c6b5419d8f420674550488583b2078c89d41c98266072243ec87d21f522062968d4290fb14ac8a548758076039c0b2807a8aaf155c715425f8be6097c126898c90cf195c33085b490bb0a6411b48558d3e1a9418382530fd618dc1bc86a504a63b8c12688548ecf0df43b3880288b30e0c6164193832611641bc8ad490af094c18391fb0c6e09343f588558a7a144240dc39f24e2239212fc25f0b3515362a6881b15c204945f4483d948a14ac4e747e18a3a2ba23dec28527f11ece309828c84bf255c12f85a2832713940c947a1833a1f823c5c24704a200d20cec37d070e2ad20cbc19d147604b44f5419388b20de41ba84e30f42065c0c9883d2822219ca10866f0d121fbc3aa83650f7a1e2c280819c8327065c3d084e306ea11641bc819323ca07b43d988550a3a2e6a42ac1ed0a4217645fb47b397ce17645cc4193832607b4092819b2841064e42a8817025a1ecc3de8193147521562958a45238227f20cbc459032e14ac2908da0908714846cf419788b20de41ba8197107b2a0428e8a7e832f0dd4271837908b2065c41dcd9515a5065e28e8ae913922a54339819725491e86271845906f20dc43d0883b0a5632da3d0c37106ea0de43d0883b954e147455247a18a56283c5d48c130f4232d240eccb50a562aca3f9cae10a522b3a22cc7f308b213941ba837106c5205e40b8a8b024e04945f34817948a273c09689f288bf0df45d14459902e207422c837106f22aa222cc45906f20dd48c1445986f2117c293845888bf12ac22f85150a621e2c1bc941f1865116629284591521117e1bc87f308be2b32410cb010a56372a22fc37906ea0dc40c88817152e2aa422f87bd150520763f983791599205e1bc8aee9027477499c91f490070df49d947fd977e2f023f9c4e306f243fa3efd0f5201a44ea3eacbfd0a4e2a1a3e9cafd0a5637123ded0d30efd1ece3d98a93025626fa3d9c12d024a27f23d0c66f20a506ae0d593208f33094c8fd478b86fe42423c2c1a126e51e0642a885c8eff0dfc1b647438a562a622eed3b306d6177496d8e248e77198432b865d0cc608cc73293c70b691cd61c392948e5317147b6471b83ea176237cc373237910ce2f784328ddb17a484946e983be3e82301c02f0c050c261b9830886cf192c1b341ef8cfe07ba007c185001d002e07e800a8d871a449dc4681a80650221c5c30b071500e601c93ca8cfb19fc91043af80e20eba2f1c5f10bc5196e21b82da82e317ac0b846518bd24f5a302c37725f1180e00d931a8bc70dc499745dd83b64f021b3c6530cc219641b345db877e4c0a2ecd32124e24a622eac37d0b4916c63b1834a83fb05340fe45a986f2398a2d3c5791efe16cc17185928b4b0c8479f45a189de055a2c9c4810c3515a608e92648acf3cac9c145658cd23e622afc5f10c7d156e9c39339244d155e71385f91c4502b639992bd015a069a2aac1d903ae200229ac5810b0a0a92288d3c7058d142e27a848909ed141e2f285df05bf0b7c30e40f981f2085a27cc14d069d137602e927b0285136e170826c8443088444044d9870e2c8a26bc3210fc9122e11e87c10eaa1e042c944618ae218e442185e088bf0dfc94c90910ff2157c22f445986fe1164848445f8efa4c8222cc5310abe051c0c8927288a73d6494c444b86021adc01444498b8216fc698443b824a04ac55244138d6202321f6c05d21560fb217fc2ff08150ffe00e802f027d0ff65dd83fb97660f745da43f5827604d426043c78df20f1c093812d13dd0f1e51f812517c103be07780be877717e492c43ad86fa0e1c64843ab839a01540e543a5821e427a12ec5d51e460daa0bbc95704ba05da1c6c05521bd0d9e17f840e861b1ad415042f78cd64bcc995866485e717a42f683168007000c2b482f30b86383a179c5691c4d0b962df923485b7061422f42d792ae167a16ac3cf08b10ad62f88251211908be1be822e85431a44736429fa4aa462c4ab898d23ed0a4e882928d21150a463058734851f0dd4979834084e715e48ac422f83da24ca113c379039507f634581670e221fda0f7c583080e16ca0f0c4051efd06fe2948cf4837b14a4683419d832e2b4c0928bda832f049c0958a80831b027403882e32201003600690ad213a0aa4853418386ea0ca409a8e5482f719ac8f141778be616820bacdab0caa34dc0ba8c4525321fbc3b4812e82eb36ac94c87ed245e05dc94a838702e905de2988d370caa14540c88dab02de05d62948c3282df4a64a0687ee82b703ac5794153a7b24e9c14782b5033105461c38321029a3c12097d3a7070e06446fa909082330a249ec41158bda4fe416485f711bd03d62b9915e81bf0c6c36c87ef2459031e00d81351c7503162f9825320ed030e1b98976812703ac9b7409190760e0c1c389f680a306dc3fe402986e60eca007c04f18bd003600691ed055a4712006c2af055646fa005c2d90c620c5a003c7d1003e4372001cd1d1dae155c6964001800e03ec0008051001641bc82f802920da003482d8fb30122418c00186df262a4c2c2158745097a003c3ea400b801a416c028846708ca002a001d05f0122418c006905b00a23ecc0b18007000200a483680df00f6031c215800320d60fd425e933724ce) (q (ReplayFast.packedGroup 6 0x111c1c3866f11ca14a440087ef0fda14c43b4875f274e4f640c88515093a135c2b98bb3223e206699c91e688931124374c8191a25112622482c5858a2162224c335122e1ba4224491f870e0c843378f4f245642fc3f787ed0ff2268c0ec87690ebe1df423693d906964e8c0758218922f0cd40de891708ae23943f6922f0fde1da41c393a7252a0644298814706aa13da48bc335075a033422b88e51f0248d43f787ed0ff217dc3b4875f0efa247c29489171a1e34343de93d8923f19bc64293d919724e1c1769338923b201473744a989520742374c1a90cee0e1c19086891e12268c3f787ed0ed21d7c9d9836b0696041c7128733260e1ba2224cd21089234ba48bcd151a22321c59b82ed1971244e308861301b9116601e8df2875b11641d68c0e88ef18447b78477051911661be8458846708cc1514527922614b42938cf692272aec2928ab6921f0be42f3c30501b901c603885e680fb058c0ea803f00f9242e95593be83ef19e40fb4909977214945d94907842a475217fd42705fd1c0e09389c289670c3c38140bf81e202fa00bc017096512c600b84b08f17005c3c5425f802e097a16bc01705ad0a3e00b828e82ef005c0bb43a5802e0e92260c0170981241600b929687eb005c1fa42f7802e0bda225c01708950a4600b82909207005c9964095802e0252480c0171c6d1c0e00b870291e7005c9e848ef802e5002470c01721690a7e00b829e91ab005c96948c7802e4e32302c0170c0922f600b935c916f005c97948af802e3d02454c0172525225e00b898c90e3005ca4e4865802e526a42fc01711a90b0600b82c08603005c18040dd802e0372241c017090500d600b803490b32ae42968cf0824f04b409389e487bb0f7450c41bf8a3a06fa428c6fb0b6d21261ae84f6906314a464242c58a560b12412c66b06ee0a82297d11d21ad03360668d1083470c84401837d1e123df41cf8107035e06640d1852e903314a468047a59a161c262948cf888a31d8479f4413850a17821cdc5f108250cd66138529185106f60de8cf50a3a33c20dec51f03790b162948ab6827b447c59d40cd8a5233fa05ccd1317c6347a039c0170962114401a4071802e1c22037c3dd190d009e2f686a6804b005c09d92f480473cb48194017802e0d7c037401780de005c1cd8023004a0d4c0a1402580de009c1b980250606033400b91db00de009c1049398804f009c7f2892d09c22162036c5bf204d009e1cd8819004e19cc463806d10ca258c457406d80da214406f885e80db258c29588a8804f005c011839b118e04f4066802500de0c0c05c8849112e21c445e81250002029c49d4025873623bc037806d00e20a0c01288c711c21ae42b584e10ce61a243f6875f004e22a44a188310636258c79f882510bd009e3398017118e008c0a1823900de009c066833506e6133c98e82c51236191c03943358d121fbc3aa87a50a560cd4428407380de231c11c802700e601c41b9891b0c9616e447488b691c308e4496852311d222a2463c35300dd227e35c8209072a00a2412c37b0051009648f806f004a39fc1ae8353104a227c339812b254a231a42cc025122e14ac42c48df82564a923dac31d0a111c7e24f84d68e2f052c0f28f088e27058c0af8e3883ef053418d919c81af0644401406f80de0e6c7c8406f91e64e6427080d712d20534038806f0e260e6c0fb933f225907de06b807100de01b43898fe100e6450c46f81f711e60e6c012802303ea07c40f48165125a431c27089a712d2255489e922d0ce2127c01e87ed0a3a01fc3af87ab0dbe0d2426287b507064e3a389c8df03ee23cc06b87130e2e07d449684e112d225549168671093e1fb43d5861708d2131238bc0d711be07dc77a88e08e271c4c0fb839b004a0334039806f0e2e240410b91350e3e48ac9e488de92031c4c38b80d711be07dc479802509c225a44aa922d0ce21fb43d586170e3e423a38bc8df004a07c40f487168e27237c0fb88f301ae01cc037806d1fd61c4c0fa892d09c225a44aa922d0ce2127c3f687ab098a11a4480471383ee23cc06b839b019a01bc036816b1fba1c4c10b87f909c248b44b4490180de01b40398feb004a237c0f881e90c6907de0fb88f381ae009448e40d780e601c406b85b70bee23cc48f835b1dde009446f839b104a248447ec31b0cee0e0c8458805100e305c3aa87630e160d32479c0d703ef248c49684eb11dd035e06b802500e601c42db85f711e6430c84a85310746248427081f691e701c403985b70bee25b44819232909f07b475e40d780e201cc2db85f711be035c7a788f311bd035e03880730b6e17dc46f922d0ff21df43f687ab0ebe19c41cd802501ae01bc0369233109e0e4c0a68f3f1fce0d248aa8643098a11a438f839c91f705348ad48f984ae1faa47bc37d26ce489a47ac5f321e120ae1bc85f321412066415852d10310e6e9cc84ed073523ce1be88f291df2574294893a91cf1ad4471c5f102f5237e47e852911f1234602e9236919f155c90c48c1829a4ec22e8d219242e17448fa48bf9c020a24630450d9cca0b2223cc3fd17be0f5c5e643cd8a1a11e41e648b587ba3b42456c40102892296452916308ca4592452c46908c645a2251c4a3195112ce3498665096312cc25848938406089a258c4b1006922462968d3e8f671ecc2834589a0a2) (ReplayFast.packedGroup 6 0x1df47a7846d216e32e40ec815a85eb0d5417a894d12aa2524237c67310d10bd6337835500521a0c39b82f508a6171423742f585ea4a643f787550fda1d7c3378a3d17be258c56b84d70b1e260217ac3070be218843a682f5175a3d3c2fb86370d6a46144ae42f5a5321fe43be87ed0ebe48bc3f78755054e12f449080d924d20bd23a6c5f1008a252c30789ef11c24ed22c7d289264a057c85b44d7808a0c044a5435586aa25344aa89190b8634ac2b986730b1e12dc8af435582ba00a415384bd0d061cdc1ae92990fde1fb43fc8755245e1d7c3be835508a6171426b8cd686ab1cdc01492990ff21df43f6875f245e1fbc3aa815d054e12f4310835509af036417acf4f08da42dc65c81d901d60bd43a6932909ae22cc4588af289af4a24998932486ab1cdc1ae813d924232b2014c029027a1cdc5be8e1918de0a241a98956827b0d5401484bd0e6e0d4c3c08979027a157426b891f1241135e60d897d11ba236c7a790b709ae42421aac683037a170c1aa8e1916fa31bc144835d12af0fbc66d435580520d544ab89798d0606f42e18c47123e26024abc683037a170c272813c8f6b247c635413d999a247c8c28c60805300a44a689551232170c09e402980520dec39b92330bee07bc94c87ef0ed243740f592990fda1d7c8488531246617dc3f7866f0cfe479c13285b50cbe15c4289915f0eaa4a2425b87b48e6f1a0c2e181bc80531a0c01484528e171a0c0de4029956612f42e1929900521fb4917870b12ae27b445988b1175a3d3c85b80d9230a135a385c4bd0cde0c6c95192990fda1d7c3f787550f02424478487370e1604ac85b89808053170c2e2866f005211be6018db310d22952014d2990fde1da401481eb97a22c3c08c897880530c6c35b83110cde4a8c40f815300522b9c23781eb1a6d2ace3418453097a2a9e2e1815d25321fbc3f687550ebe0d743c090910e6e2a9c4bc473791d2479c18d92890dee3c2439b81e324ce4cc2553c91f175921a618d8868954b2a1c550c7d103a12a661bc8564952b034418b4a8da4ba2d9a545c7d127c12a1e02b805b03a12a0e2bc8f7f077e46c2540c19127f529c62948c3694df14a46a44a5b8a52360a519c5291ae9288e35c923e941717cc31f4a01948626a62948a32934b26a44d249439286148c6b249f984b2092c01a49f79d6e4dfc2cf4947928e36ea4fac3771c9927ce2968a7a8c1318247b549ef8d6e0dec1d39195246527ae18381950be20de4348869326f64baa4f2c92913af444456b49d38a5235e24e8c529145d273e65789cd8a5232724e4c529158d270e6d789bd8a5235aa4dbcd0d0a5233ea4d6c5c31bfd26ae5e7852917c126a62919404934b35842948da49343006c98e43a38a620e8a37cc3ab263a4efa180c6b70bee18343079233060203741bd86f893371adc022830127fe03724ccc485091a03724cbc6a526a9264628e852318a9263601281d09303321c2e18cac8f6b311c3da8d9692fb27e42e18a0092f32e542e18b9c92ef1a0c27b4975a26e45324b9d12917d125c665b852b156925b648c8db692d350544e349619b2614a46a8495d9772170c5fd4957976a170c5ef49559786170c60249518a4a32924a6cd150b8636da4a4ca590b86288a4a3c5231c05250e6d485251a7d16ee29492768b1f1a242dd92a30fde163c321909a927f2f9449dc52917a524d68eb8bfe925b197c2da49298a56442a493cefd1d0a4e8a491c529145924862948c9a923314a46b84917a51649ba08dc19f0235245694c87f90efa48cc46fc62307392236260801690db33547378cda90b336bc3fec52b15e11fee80f93768f7b0e948c4471b895a2412384c5f7268517669448bd083f3057c0fc450984720a4a229c1bd0dd10cd63038e50837b040c162416f84ca17dc9604103a3f205bc0818509066a0d742ec8387064215740d489a3253248cc78287ef08da078c3b4850b097a0d4c2298a1b19e22ed40a481bd06d9114e94c87ef0ed20e1c33985dd11be114c88f82cb0472275c142838a8bbb14a45d945d99a160d743398a1f11be0d4c5dd4509985a34541ae8a230a120c841a98bc301be14740958d171a360cc49b9875303222232284c37b0622054a0dec51f0a9105be33983ad08ae0cd40b781bd191a268c34485390a6214dc3f78c8919161da44368146837b06a40de85091a1106f60d483212456268c7a785d91e1206f43f7846d03b21c6c0a881490ed214742a493528a131c6c0de416f866a040c1d684570f4a05bc0dfc831190d05be0b781a906c605740dec3212456268c7a785d91e121fbc3fc846d0ed21df49a981bd274505be35a855d064206a4412816f037e282c64381512456268c9198f090e2e1fbc23681490a3a1da42a493b2837f15740df8919122a343c50d857302a20c84339922b13463d3c2ec87170fde11b40f8850924d505be1bb816e8a6714a450c41bf864248ac3f7876926a6142c0c89373037d05be1018139039606440b744d783b211b40f8851d24d511261448f60888f1ef416541bd81d614ca0a9c6b9041200a2081c6e9058a0cd422481a9037a34546858d1128162ed41c388e50ff624c48d0907b1ece20043f781df0a0208ec08185f90ed2054a0dec3350892111c38481bd09ae1ff41c383210cde1a249518f050fde1fb409587690ebe4ef42ee91e689af)))) (q (q (ReplayFast.packedGroup 6 0x24a20edce25069a076c0d7810727861cca15ac02910ae0ad418088db860e093c435873d086e0a0a431c40511e5215e15a830110ae0de4014862f8be20c1c127886b0a1a399421685b7273618bc0bd42b58602215c1bc85f1060e0ad406780b505a20b3412382a4856b00a424489a5056a00a424283010be2266a15ac3010d0600a42f8885706f20c1c15a886304721224474897890c74f94307c73d05910ad60148485056a101402280dd0c1e236a15ac0290912121402280dd0ab2183c135844b1a6d096e1bc80b7056902ce12d80b305a11436286828289a7134c43149c3a2e245f24dacc470a5230d24d6cc47132736c45aa90971959260602282570c090c061808489005108b6294822c86030c044d2497da12e319a061c5ef0cd2030a4bccbdd1795255e3f787ed0ed21d7c4aac881125a25542948b5f1b8a425c6284955946e35442ea8c3e925b32fc61285a5142d220622e8529194a0df461f4301805212241808029008a36ac69b92990fde1da44969233212217dc2988881089524b66d5892d1099251e25592cd23310ea634183628603215c01480451b560c041d4840511b5112e2db90d5089524b61c192d70a5214f2490c40100490ea61a9835d06220dcc02288db133210044da826b05064cf479582e707524e0a46dc0450b6e220613589988897144c32a892c840b033c0688205072a112a42bc029091243fa3f9c7f310ab14ac44047fda1ee14ac2948aa28fab2ca46098119196114f66088119193d078611c81e10a7a23a453f453d8a5a23a45e241e18a5614a44748a7c820719fc0f04029805226dc01481030b8a04b66ba85291b75040e3ea853d025a1a0c02287fd02051f56162853d825a011429e87d50ffb17bc12b860526ae198413047d58052170c4e1474386ea17c4435824f060e1cf4168828306b2013229ec02905170a2c4e48ad8845b35cc5a28c9d09ae30da096c0290d0604b429e874308a63434129852b157a08b41748303005219cc6928d23191e236c694422d86f217cc11647438a7a1d0c34189788e8714f409687430d6a1c2c2f888568e87149c29ec12d054e00a42e185c50f0e14f47078dbb133a19a42f993e70cb2251c2958af51446337c3a18e288a7b04b401486830a7a1f5442a81c50b8600a44de47d58d6a17c42e187d510ae36ba3eac6b50be2215c2e187fc8a7b04b4014853d0faa21561bc85f10b8636bc1838253045b0b4405b822c8fab1a0c0e2802912a914f609685f10052216442a83071dc6094c29e82d08bbb0f5c3d042358bba2ed2096c12d00522ef409687d512ae00a46158235005219cc10483731a46248459c4979838a06f24abc12d058908d66918b391856135c647412d825a00a44d5412d8b8a1f54014812d0ce608d46398b811c42135c66f820906e6248211ac683046a07142e1802916ea383463484d719a51f568fc80290faa255c2e28029128e257634181c492af170c6d789558a4626b23eac0290faa04b6014895512ae19cc4c488e90d1204b43f787f914ee2a6c55687690efa23da4abc0291b7232bc5ab84d7189125564c4835d078d21662e18858929b38545bc8c6d09ae335a44fc0f1113d24869528689023a1fbc0e5876915012466344928527b121a65e88b111742046460648499656335408c8c1a8e9b147c5f84235862219cc34487ed0ebe054c1bd91e704ca23a46f78239023a0a0c4b584ce832719bc3564029805203140c9874d1232343c59b8d111092321c1768235185121261a9874d12322ed4940874d12322cdc68780292416212464384d7185121268fc82c510d20f0467886830a3e212468349198e9a064c2e289191b822d6c1a98921196524660c9874d0b8a370448c8cb312932d6c490c4d7189924660c9874d0b8a2f9433980291232446c905894310d20f0469f86830a3e3674424c16d109124660c9874d0b8a22464488adc91c3234491c83390c91237626b8c3a91b70e0c65c8f831cdd21a61f4918100b2133a3a6c19310d21d342948cfd1a0617e49198387184d21a60c985c50e9b19cc34485290fde360c5a48d7b0ed2046461d47378a5614a456541eb8ea61d7c93e4193805242948fe81eb2196095c11c819311d245ca0c9d1fd0bde462c852805f0d0601140e284b1032507ae01490a50d0607142f790cb24f63914a1286148327429493d9424805300a4341819308a6170c2e28e1d1baa36cc4ca899303d60a9c39b8cd70e870e0c1aa90908e6f0d4c60180df06ba29520c9c73703d617c401481930e8625346c48981060e0e0c7a785390bee21a46d147438e6e246401481eb0e6e064c2f882a70c4219cc18386890fda48bc291852919363d3c06c85f70c6e1ad44c1897f06a9064e3a6835d06a6064a07ac49f01e907ae39b87a5005207ac4bb42f59556247c3a141eb86b200a434184f70e6e0bd40f588b399b638645be8c6f09af0a241f741eb8ce60bd434487ed0ebe1fbc3b487370f022a9c919909112f2127c29485f70a6214fc0f591e722be09942b885b5269e19542898d5485eb00a434188488327375c4a6895501be2522014c2f50052064c26b88db049e1cdc69085c51c3a17c445948db8d06114c39b82f50b8a236c6368353123e335a46dc4d705ea00a40c985f1049e22ce183886b05a20134732828290d31ad431b44d786b20bd21aad22b0ff2) (ReplayFast.packedGroup 6 0x1da42518b711c0e382408c8c628947148c20fccb31292370217acdf9198e317426b8b6c856b138456a41518d263c0c255890481130d640a8851b09ca146c33f80890d06114c1a982f50052128c47287f50f1e1fbc15a88a912a614741ed868b12760fcc20f468b998a247c62d42b5805223943f6922f0cde1e0415a8f810f69128e45980290ce61a143f787f911521df45c5895519d10bd6014868b0fde21249b981910fa61da49d382f5094622a63b487c1222a22fa17ac2f5188d2126014868b0fde1da4a1087d3123e268c9d3886d0a0233123e9c6730ed205dc45994230fa5146e1ac851a82371a4c1bb8ef30cd619942c183f50682241c08d88a88e4f247c424451b81124fb20a8c97701130d4c39383770cd600a4341815101121b4c27686bb2489054628d81508e3f0bb49d141518ce600a438f884d0d0a1fb43af895b1f022d8c590815113b9256e5998b2513c617545b2471f8ce600a438f86850ff21df44aa8c1f142632ec0a88ce892ab0bb41ce8cb92625254e6e28c4b123e32c238fc67300521a143f787ed0ed248bc45f8953056a21b465f85730e3e30924a9c029129f1a143fa86d7245122fe0bb8273142d146e39384e10cfe101490882a3071e00a434186bb117e35a428d91f507060e1c4368c1e917f0ddc33586932489146e546851b1bda0a244c8451ba32e0a24621851b188921b633986850fea215e36b87338bf21892393c35308511b061c385a48d7b36340a68a4089472a742958c4a885300a444887fd25921fca1b7c4a3194d0ad63c0886c83b72b545548a970ce613f41be83210d0e24cc3f787ed0ed21d7c913880303b64e1a0eec26903ba08da14fc209099e042c9df41dd8bf64d3421485b683334b54737410f84d6023e2c9919880530a7c42b81a9021e023c2df8029248e19cc28e852317f625fc4c18e0111d226243448047096e048c3f7915f0ed215dc2ba86c90d7a4b1c393824318c222fc9fd82cb03ba0662014c02909da0a7c0878673011e16fc01486890fda0ad44a98bdf147a253c6d8831b11d22624023811f06de13846c4436f8ebe05341a7821b0d7e1ccc3608575094a1dca15ac08f0b7e043c2948a2d0a52023c08785bf08de2f3214fc29f021e023c2df92470b7e14a42918d5e853f00a4276808f021e16fc14f8db10a5235b214fc6730b7e00a41a986890fda1d7c14f8cad147a13846c485d5188d0a7e2df83530a52326c6b882738bf23d3a087c2b500520a7c0878979018a43fc13986730d12262447487ef023a08e43b490770d4a38ec0c8836f0a4614a46b18b4127f630ca1b7c36f07a7486c6d3436f86de14942c693fb185d0dbe5a993fb18890b5e291852914550ad6014829f018a15e4022835904ae29e491d907706a61a941a0811d12aa040e53c825720ee1a941a0869704e615e4334810304d21ef214fc9a5021f00a4276810e82ef37146288cb7212e2d7a087c10f005205dc47482390862482a087c029021e215c0bb84e104e60314339804517a21a243f787ed0ed21eac14f8bd913d22fa40a88b98853f14a48ae8b0713ce2f1c0a6849f098a14c4966829f02861a9471d8b9703220c841b74177805213b40878029135605dc6dc84e1147e0c6c3c3867311d2262434480470fde1fb43af88831b16047c0a6834f04361afc39986c10aea12943f241778a5211bc517410f821e00a412b804514f20ddc1a0813504c20b5c44b83d3023a05dc1a98359056a09a408189558ce6023c34487ef0fda1da43d1875f12b6285c4aa83831229256e1e98673011e14a425d858d093e32546a592a91aa10ad601484e10ce61a243f6875f0fde1e8c15a8d8b195e28fc2ea8c48856b14a425d849f1a91043e022802914f20d4c12b8359051609cc83b86a5068204fc3fe810f02164514a10891f0fe505de1268183112e05da047ca7f005213b404740f59b8237245ad81191899023e53f89ed056a00a407a8dbb011e19fc202893b2535023e07a82b5138e36cc6e08573148625644ad86731b1e05344d48be5063648b44c4915f11d21fb4094811f094a08ec3af86c1011e0d3a4d4c2b501ea363c521922d0fda1d7c1a98a7d196503d607a89c7056a00a44f686830a3a14a493b8d590cfe101449dc54f128d03d64e382b5135224ec5318a55149a03d44f8493b935224ea4cac9af0e9626524d4c2b5138e0d4c4d482b50d0648ac3f6875f0a52353465085d524e9271e15a89c7128529fe15a8942938f00a427082b5138e29fc5218d8f1b9205446264a7f856a26a449dc2b508de24ea4e3c9ed008a00a453c826104ae0ddc1a0813505ae0f4c08e8353138e138401449c7856a19cc34487ef0fda1e8c3af89c7148632cc6c78a7d8baa313253cc661064e0ca444b923a94ef053499249c7897614a424f8d4c92c72bec53c8ab1212e2a7a42bc9750516215c01490ff056a13b418d8673131223a434482390fda1d7c4b18a77138e2afc28f8ad324161384213843515a205341a782651efe16dc141865505b2407c2c9851294ef04ac29489c492c719cc295896312d1285e3ea8cb684e7096413949ed856a1cda41dc615107614b44ebc5211a6922464488ac915b52246295852d1a7920ee30a883a8e6f1cdc448474d8e9a2f324e4c5f91c2524a660689f117da05445d04857856a0c0618089d70b7e2242180c7370b7e)) (q (ReplayFast.packedGroup 6 0x95c1bb86730d0a1fe43be87ed245e1fbc3b485f321e2143429ec2731b7e146e2948c3e8a1b0a9c640850581b23d3c85b8cb90bfe07643c3899d02b508b6014867300421a143f78769002a0ea40158505045a2cbc67681191841141612b834e845b338c2698f80804300542f783a904ae4d5c32c866107c600842144015802a14141d4802b0459046e08d8ca48a0b0ea40158505137a0052282c505002a00a41d4802b075219cc8bc85290a1a236c3d0450d9af209cc6ba44a3a4561fb433984a28a0b141401589cd0029141601485050029128e18d84a28a0b19cc2948ba7141a04ac9c48c108a07215457044b989c243fa192cc872576324a00ac01500560c946868daf24561fbc3e092bb1a750c9600a802b02ee13848bb40158ce605dc01486850fde1d543b48015064a26b401486730d0a1fb43af87ef0f9a1da43aa87c1097a3cd47a683d51612425c5cc43d5a20e0ee2192ccad1652441c5d44015805219cc34287ef0eaa05dc1ea8015064a2f7c944881f1a7214944e18da3011219fc6d74325897a19cc34287ef0f823d3479a82a70fda1d7c3e687690eaa0c941dcc04b0e9615cc339831b251208ec8af88830772041436686c927b61b4428185050d8e200c9d54015802a4a2c2708da2802b105433986850fda1d7c3f787cd0eaa1f0425e85730e963cd47a6801509c225e200ac04b0ce60c6c944823b22be220c082801487ab19cc34287ef0f8232b464992bb190e13842928caa82ef05dc1ea850d1b190f560bb80290ce61a143f6875f07aa146c1df80290ce612e4342451b8a52327a1eaca4107aa32c2286c5291a9512e63f6875f0baa0f7e2948c3887ab175462543bf8a5228c21a7c8b90be616743308428824f049c3818a7a82ef1a0c0bb84f6864b0a945da417782ee0ea4015831994de362a0bbc3a9005605dc4e88a3e83fb14a429589c482ef0ea4015828f24561fb43af85d50a1a14ac54d8177051e48ac3f687ab029a143430b849f075200ac20a802906ee1e1c0fe825714660d3c18c832506460d0408e83be83fb00a4147802b0f0e07f491587ed0ebe0f521dfc49f029a48ac3fb87110fde1e8c33984bb02d200fc1df434f8ce6053491587ed0f561314234875f0fea1b5c3f787e5069e1c5c2ba85770ffe18d4178862683fb19cc0a6922b0fda1eac24f84c50c2e11a43fb871122f20f7c25c81fc8a2f14a4548450d851e48ac3f6875f0baa0ea40158c48893714a44f3442984c21812147c28f139d0f8e33589f484bf329c2948c94830722e40c1825e852b0a545bb41fd829a07f40b481e903e24eba1dfc6850fee1c443f687ab029a07f4263816903e20edc1df43d594a6374c2ea8c6881670dd405943d18c9e1cea15ec0fb05790f0e0188602877f019475143138cf21eba0efc1df0a910b3e07588ca818f0ddc06342a5a576508c5e2429591ee31aa147c02b0751083e5e98ba704e62f5a015c359005507761e886550b7106f613482368207484c8208419241d024e16882cf05f20a92044c16d21aa24ea015c3530056040c2708089080a024c1ba862e812700a4049812e8057022433981bd0206093c1ba80290d0613d434284890fda48bc09781dd068204ec1078099005600b404b809d01aa0c4c28b8eeb1179083e0448489025e0774107824f06ea0d0409a813b051e0efc01a8295078610bc20185e705050f0e90885b70caa17dc44585930a26459c84585ac877f00cc20082f5a78e16da147c24f06ea122409781dd06820fd41078237004a10042dc85b70caa0f4480f82f90cb60a0a107c26b041e120a0eec24f06ea19ac19383290e760ce441f81dd036210042178035016e01820eec3390cc2198c127826b04ea227405b828f08020f4480f8144837b10c4081415187b60f645124103811203141ba824f02060f9c341866b025e13dc33f81dd068204ec09a815106260fd40de803504d208dc90892c108122b020eec24f06ea19ac330873b067220fc0de88b7016e0184140889c837b19f420381ef04d61fea081c5f1060e143402682d081130d641a9808904ae1a0c8fe85792476040c09784f720ee1a9434b91fd0cd619fc4708099042a06f41e183bf0b4e137a0decd5324f646041f4834100b2198c972898d27da21cc86a816c8207022412b91fd0052040c339868712ae04bc0de80990136025c04e80cb01a60c4c28b83170a6200344268800837b15e491d83e304ae41dc3528a7906820774012412f88521cda081c25723fa040c90a80d301aa186a07ac783062502261ac8353011203d409781778d06142a097c4e10d0606f41f3838f005219cc34287ef0ed204bc0bb82f50faa14a408d42f58706247c90781db87b60f6461741778e4e26d2097c38f005222cc4408fbb02ed046e29e8b2681eb00a434181db09ea1a0c27d8029080a024e33f8d371b5612ac4a3811b0a6205142fb849a8043032c10b802081130d64044812f06a600a433986850fde1f344ca876901ea253401486850fda1d7c17a809318f2247c67240938d0a1fe43be87ed22f2128c1ef83d506420c8c1928c2111da1b147a790b7197217fc2aa8092894715cc8bc84b50ee50bd65358ced1bce1754640412f86a6022433980290d0e1fbc3b4867f0d06128c07a852b0a3a258c4a682f5095624ec202845327ba38bc0978c78894719cc01486870fde) (q (ReplayFast.packedGroup 6 0x15242ee86048e373d948fa4717802a2e4400a8e311906425c677456d810600541c7856c821f0e3c299865b0205034e00a80d301aa043a282c50510251b46368933923dd04be4f283d907b604ba117c54913ca05441ec81db07b6170c649822f157d1c0e1c38383182115b641a856c8dff21dc25885148de3276429489da83ab075473d46d1a3de471c15690ae8d9b15ac545444994ca281c52b8a6d08922782364ce970c69186e4e585bf1385174606a80d3002a186c2e846c5a082468c8ad884122251a2e00a8d5a821f186c345402d805a101c087439381b60e4a2e8c045013a026c1c789b1106a1742345c09b071e26c444c88f1137626e441a8e808357370c0d58c4e8cfb36fc7e38db88cab1174294851d192e30c41bf8d5c8c9f033c068861c831725ac0c581d083bb160c0ee463585b20c5a317c45d1b56148c1c188268c4f00546b34617803e00cc04e8f57002e4e5a2d8c6770d5a16c440346058b8636ba301c4210f221a122facdc70bf2372a164d41d059115b600188ce8a9315242b68db48bcf1aec0bd45d9891212ba22ec45d0b4f0e0c96b4577802a155c715908b19c115b61eb83db1add15261ec83db1a8114f62b6817a874b0e947154505a3ea481415590b2852b141414a45338ffa0e0c4404521802a21f2282c5c50b862952038c49501b60a7403844d781b62a52257d0fd0b021944303935a8943387c2fc8e16874b38a42df8e1283df12846be410f874a23cc33f8245021e07ba253cecb1b9512967648dc6894314a46e1444f946a14a4522441f803e198432b866326ee137c1128e3a87ab0f641ed8b3c87a72dec2e08b8c87731e7412243a182a61bfc9b8936081130d0432b80891d510e063ef816502c6435a122c6910b0209121b7c6910cfe160426485b8848b12bc38d8034834f46ac825816322c1010e02182af034e1bc412242cda01a3fc214aca690b82295a147c53314350a36489826b051a113c06e4071892a11d448180d500e104fe018801f027d09ce3ee8494843b17d448d420fa5c6033c9af40ad843602b435f41ab85122d7209cc1390a561f8209cc84315bd017602e918f006204fa098c6930ac904be4eb8abe8237454453a40218efe06ac1b240158a92046c5e88029002a162c010822d0ce61a1c3f78755220a1fe43be876911ee04ba00ac549002904865b7852316b1005608d801502422f44014930f0ce61a1c3fc877d0fde1da414a867300521a1c3f787690fda1d7c813855b164104be33986870fde1da4987831b2542011c3e79226802b005408d8890802b046c09c8015025e048433980290d0e1fbc3aa813111261da40c88803187104e6090867300521a1c3f78015025e046c3aa8131112619cc01486870fde1da40c88803023614a46254131823a04e42ec412f825e046c1478529025f046c1e941218236008200cc5f10136025c00c82cc80df0f64037411b802a0d6408d8975023604bc014930f0472046c09091fd0515046e00a811b02420874098836f041e0e041399374870314a45f2436f8d0613b40e24131843a0054090858b023600a40ae84ed12ba0dbc1c08273074204c42948b4c874319cc4a74131835204c21c0c41f0a5223745a4436f8ce61a1c3f7930f04721fe43be87ed245e1da415385f306f243c4062853d1b76141452d42a5a55620e210ec21d0236250c1398daa848714a45a0413182622c6210ec979024200a4987823923fa26920d1c525185d04c698786730d0e1fbc3aa9289008e0c6c3f6875f0ed2135c1be880307de0d34083821d04860e840984121823600541c082a512ea00a40ae855d13ca19cc34387ef0eaa4a2498780470fda1d7c18d88830ff21df43e687690ae645e43a5836f117608ec251915f0a5a048429083b9094a068c36287410f2e4eac92c92830d8d0a961ea82a507fb44ac5ef42a587aa0e0400a84ed0ce600a434387ef0f8245e415283fc87ab00541c08673023600a434387ef0eaa4a2408e815d03520dbc00a8673023600a434387ef0ed20f5444980d713690f56339811b00521a1c3f78769136a135c89c899287030e048c18381023600a400a815d158a2b941b74381922e06a408d8029002a05744bc836f8ce63b4c8bc804b0d0e1fbc3e6874b0ae61fb43af87690eaa0c6c944823b22be128c44183d5094a129c60a414f8702053c1a6432589420dba08dc7fd002a0d6421d8015064a00a42d386730d0a1fbc2bb85e70ed214a408d45e78ed2224c0c88529194a4e9c60845778ce61a1c08e85768b4f19cc276895d190e32cc65b85f900450c961928029002a10ec27686730d0a1fbc3e0813d1e6e20c22bbc7ef0eaa4a249b243258052005421d867309da3b3c1928cac8a930d6400a443ba6a232ac2948c9883fb07f44b443df8a56276a0bbc69311cd00ae4e0843b141d00560158015112100ae0bb802b002a0f7a286c3d30a520a3e2918d6282ef00a433980150d0a1fbc3aa828f17a24a240bb87690a1a361c9b98089032219fc4018c708a1b0b5c1e943df9b7214a46b943a9940649a4625422d87be312a010cc9f0a5232c200ac3a900560a2c00a867302ee00a401086850fde1da411683a9005614342a482731b7e148c28e85771bee4dcc0c8880318ed15de4be8b728a9300540108029045a0ea4015850d0a9215d648f8c728a93320426b8b8e8a1b) (ReplayFast.packedGroup 6 0x3a5c2008635116e0214141400f802a128417b8e1b16f6387c66c8f872115002e006800b001e0ddc41f8043049e0d0402486130cae17b423b835b06b21a4402784f50a7a21bc06e404f801a010c1a985ed06b61a4427085e680930ca41938657049e16042da88ad04ea00d405b8110808719ac0218249066e003c0058377107e0954122835b06b213d402486130c22217c5524049808609c4708800c8087002c1bb800f068200340218279085e06c2021c00f00160ddc41f83410cae00341ad8359008622dc20088ad1ede184c02484f510be2a82024c377068222dc19484e108624e2c20f4043801e002c1bb883f068200341ad83590092184c308804f09ea217c02181d0809f002c1bb800f06820034024861109c210c403080b1092d012632b883f0b0216d40a2826b0806109c030804381620372005c00b0bda0dd4348835b06b219ac021891b09e9010e25c800c801717341ad8353071e010c3098533001609ec13891091db60172005c35306b60d64005826504f22114382804e8017003421b804306a6002c1414043801a010c1388e10808700342c0800f00861784352834108560512021c00d06b60d642c091ff09ea15741a9800f108a219c2db8341085e1a9414180bf26964d1c9298159005e0684299838f1de2010c362400f867e0ce400780490bda018c1a8802500aa09d408880b505190156007835b06b219ac19c813b067e01241a885ed077213d403181350d2205ec2b18073001a009420085b70c2618444574049801a10dc007833d06720cfc006835906b60d4c0248269026a04ec0d486910cd6021c3d484f50aba246c2b0856b0d9a02640398d5b071e195430d8054810f19ac12284e11de501260078339067e012400640719a9e14a46c84055a082468c8e6845922b501261a982830f1e002c07e8401050e0154012400f809209e4140800d010e0cfc1ac835b06a6099c088826707fe173400785b70c260e3c14e853300bb010c28240558b0209a411b829b249d01261ac804906b60d4c19e833f0d220034335838d085613d448d85ed0f1e0994422804f90fa19cc29986890fda1d7c1c787f30ffa0c0448f881b0692410438d816313a9012619c85810d220034335867f0cca12ac15a4043860221f2006c35b06a601c42b6873b001a0ddc0d4835b00e2000c1ac8353065a0124026828104fe09e408882db08a60744103838f0116014c26991cd241e48148ee90b3055e086c1ea804280930f9c00683770e761a44335836f001a0ddc39d804906a60d6c038845306b219ac027833700aa0e3c2698e3f020501562c3805509ee15ac254937680ab161c34884c90821013e229838f09a6040c238831680930d6c22983e706720d6c038835906a619ac1c784d3020638fc1e58782801b0d6c03883530ada0d6c038800306b20d4c196800d009e0134140827f04f20f9c1c78533239a444c859920523ba483c02482af01ca086c120872b0dde06ec054404f87ce0d6c229835b00e21cec1a9838f009e14cc081404f871e000c734841102da14cc097920e801b0d6c038835906a60034027808b01a2114c02e8003021e04fc206400d867a0cfc1ad807106b20d4c05982750e7a003402a80c10bda4a7a006c73d000631ec006845300ba032c1c0884d0205032e09f83ff081a036c13640b3867e0a0c19e873b06a619ac348891b01fa070c179408988e24eea038c73b06b20d6c038804d04fe09e411783770166032c0e881cf0682081c32b86610116007c04491b08197013c04580cb1d2e0fd496084f681670ddc02680b303a20d0441f82071226219a117c07104fe0d4c1ad8359050209e4290804d045e04461ba8110845f1a4433587810cc6195c43381b10c26448c66e804d08a60e3c2e68533045e1b448ec40b386721e02038c3e701661cec1ac835b06a601c41278391071e114c1d78015106a152415d810309ee1d2c204820c875f0ddc1a086570cba19ac2f684770ade21bc24a439180e2093c059873b06b20d6c1a9866b067204ec1c88015071e114c2e888350dc60fd408184f708e21ef4134823715824b021c8c3770cd61a441b7c5ed12350d462c0826910b901c605983770e760d6c1a9866b00e200541c788350dc60872038c0b306b20d6c335807106a209c419b836e86a30ddc1a083170cae11c47b7431786ee0c5c3e8820d03a10c5e665806080e30d6c059835909ee04d409d8339067e160434883530cd619fc33284ad062e09a401280cb00e10c5e141800b25810bde66c83831c3d02ce1ad80b310f90aee14a8391241d03c60b1903881670f9c3c3835306b6114c39d83590cd614cc27b87910cc60c9c194833706a60e3c2998103080e102433f80150b0202cc13a92c105b203c418b8063121d03c606580f100c20bda059c103080e102433f8353002a1604141862d050e0bdc0308351108a0aec05983ae86a31e141a84791871e040c00a85810d2213223c7c283001616da3c3c3530a6619ac1ad835906a6114c00a8581067201743c1c69109ee13241c081028f0319ac1b7c36f09ed1d2e887903902ca467a250c4a11c351d060a68de08727299453485f914d90e4652b83db14890e061c8839309290b361c082cd1fb11cee1ad835909f5040e30281028e4f4d344cb46058c0a40e420d92088c0b107420b903a87bb286c1ee8a1e8bbb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c3e185a50d8e175c6f4843902da37f2007c00b06a60e3c02a802506b601bc33583770352024c021855d06b202cc19080bf03ce003c06585310a9e3c340a6807081970c3424484f708a60f9c0e390d5000e040c16d81d0818314a45ae40bf864219dc1cf876705de0c7c3bc850108da1d8c2d2834d0292077a059c06f06b630f42948c4e816319ac1bb830d0d6a0f8c3d8937b017900960378024813307b41cf87770ed214ac0d593d88127010c03780550aba002c1ac835b0cd6281c4f0884b108e0c8433b809303520ddc1868a650892046414485ff0ed61da45cf87630eee0bac1a681d5073d024e1ac835b107a01be00580550d6a0d4c00a869111c6002c02a8353002a17a434883e300860d642ec806f14c2213c57c406f86a60d640058055008600542f4869107c6176448f806e810b0ba48ca406f80de3af40f68a9a80df26fc29689fa80870154005835b06a6021402181771991010e02a800b00861a442f483e30125010e1a9835b010a33645988c23064233bc33b8359142a0e3c3358ce7008615cc144876b0eda09743b187bf0f8617dc2d2834b093a1b1c6708cbd04ca10e42db867f017a10141198ca307ce01bc8f74093810a0d4c1ad881c810b01540058353002a1a442f483e312e20d4c0058055010a05dc2d6408586a6002c02a80150d2217a41f185d9155a0d4c0058055002a1a442f4808507c6434c9d9838f0cd606bc0d981b5061a0cf487580ef000102161f18a8f0a56304a02ac35306b6189c1a9862f001601544358285054e0d6c1a9862106b202140498e0b18ca261c6678a51131619dc9138321173e1dac3b787690ec620343bb834d252a422c1cf814b08da056a049c08500160154435828506a6024c04c83ef18cd02661a9800b00aa21ac142808501260a9c310909107de235c46c83548127334460c866f1231023e398876a810b0d6c6b38055001621ac14c828506ea0d4c1ac8307040202145758ebd07de07d4504408592a242442988aa91982096c966807280ab0d4c317835b1ace01544d24063820e077a02ad0ff06ee0d4c005835921fa19443038581095e211440a91ff0b6e19b40ba86890fda1fe43af877d00aa0e7c1ce81e705d210b4141833f1549015649685390a4a3252012c35b10f9002e1ac835b06a6002c12b8025002a01547168a6919d638cc33b8c7f00c6155c845831f100a20340f687690efa2bfc08c837711ea2e32031cc7f0cee15e40628b8d02321dac3b78763101a17549c3908b02de3792030c2570cd60dd42f98183268a4f9c12683e50cbe194c049820f059101561a9835b004a002c12b808500aa0d3c031405586a6002c12b835b004a023c042834f002a20d402a8060811f002c1a9835b004a005441a80c500c601840f7808f05da449a047d14716b90216012835b06a61482030c01519ce010c2fc8677170d015600a857717060e0c7c3404f86b62082012c8f900170d4c1ad8025002a20d41c7800b0aae020c02783a52431013e0058353004a00541ad8359009e00542ab8a5f18ea15dc33b831f100a201c0fa87690ec6381440185d5032237749b98d5a809f0d6c1a98ce0804b002c1ad8049004a17b41ba824f06b6002c1a98673009e0e9434387ef0ff21da43be805480bb146c628405599c643c463b404f86a6002c012824f06ea17b433984d3009e1a1c3f787f90ed21df44e790f114e23122012c35b00160094024cdbd0a5235da012c35b00160d4c3398025074a1a1c3fc877d19c62e1471484d3239d00960248025009f013c2ba8cde809f16fc48a8cd2809311742948702804b19cc09686870ff21df44e7839d05da247c58f400f86b6356a006ca370a52291a005c35306b6002c00a84a706a60d6c005800d00aa17440078015004a198c32b8661064e0ca41e88049036205148ef8e97031a12042898d5a809310042018035016e0172012c35b0cee0d4c00580550ba2003c1278375009e023c00a8835071e0d04042813b07ea1a2c0f78573009206f401284b100c210e4226890f058e070405a86ff01ba14c413582e70bee3c62047c015010f36d42948d6e810b0d4c006835b001601542e8800f049e0dd41a083f50802100c217802504d208dc141830510e1018628985190aa2070402ec90f1139013e1ad83530016189a024c2851cca4a3c7b0402d9cca0bd2007c353001600541ad800f071e20d4016835b06b209fc371833b009d010e00a8ce716620464611402d805a0d4c1ad800b002a20d4007827f071e1b8c19d827104aa0cfc0068359080a16dc74b84e10d76085c23a8efb12ca0742016c35306b6002c007833b04fe00341ac866b005a005441a838f0dc6010a016c353002a0d6c024400f86a60d6c0058015001a0d641c780d3106a0154007826904f209ac01686e306ee013e3358043843a13d2016c37706b219fc202802d0682198c194808f028900b61ac866b067204ec09a802d0049003e1a9835b0016018c02a8377002a20d4069800f001a0d64021834100ba047409d813507ea0a0c4318075086a10bc02786770b6e17dc2fd86ad046e0184012843903b9018e00a8b91190638cc67793010881018640288070f9a1c3c95a874102d101761bb834107ea4d343648237124216da027c393009d01561a9835b00161482027c4490cee29b2024c4e11599010e1a988670362) (ReplayFast.packedGroup 6 0x16fc1ae830302a60dec33983730412138449486890fde1d543b48099189a281406f8c5281a704d400c8209000e00a42e1837301a6122418685e902b627bca0340d38b16006400385c3026216fc069893e826313b43854019800e00a40228135003204c44a58205052104c600385bf1285006600380290b86011400c85e91ca204fc30589990261006600385bf126a16fc88f80190b1904c659c911f1779034e2df911f13122d6c09589de817b0424920409986ca15a41b640198a4a2dc2003c0191b5602f404c800700320d7447287ed0ebe1fbc3b482a70262250c292852301a630bc1c38d27103104c647287ed0ebe1fd436b87ef0ed21d544a1928905ae3114399838710324f6205ec01912f1026600c8979204e01f604c824316a5006605e835d0032105409a837304120c0c0a9812110a61ae41cb81a9086210dc369807d0262052614182e1090504c6161938280fb3c547c98e6b00fa3b7200cc135017a0c0c00c8152824325ec10a81ca822319fc26f865f21b500660038018817b02f409a8121022102f609a80070d06214c00c815306ba0c3c17e84f7017a240c463412185fa214c2414111826a054c1b9835d041210dc05ac39505c2159c1414019a60a09ca003c0b5026a0dcc00385f10616252c2fb80190ce604449be93f0822304446bf40198bee162c09a8373003217c418588e5246a1fd41bd937d276a23bc7b38c70816b162c09a8373000e006402180b502de252a05ac35d27d9010e1ae86910be20c2c1b9820902a6065432586ed00860c2405a93828087010c06e40078262001c4b980c311760522003c131000e122409089790946409c04c8b5282432f447d28120820f409c58c4007826204d40038211040a041c2c5870b0cde23943f6875f02da3d9c19083870bee26941a5826510a105b6337822d03b645e2003c1350622054c429813106ba1a0c27b8205260a02f40b68455000e42ac26741318bd204c4728816f8c1605ba083c10712e505be1088998826304d41ae8683062204fc339813109f6054c38483730bd21a44726864b02a64c442f0415b827e34a20a4d027171504d600581e10043008409a41458bee4fe205fd0271651009614292e0804343fc0108149004a16fc05f4025804a052406887370ffa19cc34387ed0ff248bc3af877d028a2494295885a82930024180800b004a14b429487370ffa25d443086730d0e1fb43fc922f0ebe1df40a2c7f3261e0c6c961932519720e0c06c927d0bfa078c8c38932804300842e184890589008601087f2811b17a41994021804a00542f486b5028a1c0c91a85f7011a23943fc877d0fde1da43aa800b12ea3e945938a7300422c5a0a2c8e50fda48bc3f787690f82009400a85e9001214b4294819d09121c2c798864108c20a141b58a92808717a416e8042827f17a419a4025804a43fa09dc15107b904d600489e4826304d47584025826200241808024818f0534585402586ba04ec063800913ca04ec068902700160a2c33986871f721fbc3fa880f0ed21b5c1b88115050a00949ec87f2827704c439b4139861e0bf410880dc82631ae40048311026200a42f484890c6e181c341885908a504c618881310716178c244835d009a0a2c4a582830c0e3992098c35d001600243f9813113c901ce43b8072826f06a40cb4135980e122c5c24131826219cc4078fb912e904c60058fa512e904be2f48636822314a46e24107a04e030a031c46d00c5030e5a6852916bd02f606180bc81df0de409840e5816e04da065c57b0bd617943048e4881874aac4d08054817b08241b986f881774ccc05e40b3830a062a02ac209053e242a004c055016200243f580cb002a1a4c06186730d0e1fd44a1850d10ae36aa02acd37001319a402a85f3016602ec00a93330c7e02f49b88303001102ee75980548167015406583790be619a40598eb300290156058800b00aa19cc34287eb019600541b986b904121fbc07280ef01761da43aa9289023a072c0c8810706da0dec0a9810f85d21c8a083c0cb002a082435c83730fde1d54058920b06ba0ea44088c7681cb1da443487690eaa4a2408e81cb03223d0c9d387711c5e0a245c740bb802a082435c83730ce61a143f787690eaa02ec267811d01ca4a24077cbd101de204489440e5a51221a205dc0bb019e227a02ac0cb01ca0dcc02a40ef97ca20445f440e58bde19a4726865926ad034e6a193d9185d032e02a843301950346005897481971cdc3f580b1018f1fcc4368890817f34fc2958aca817305fc15f40b38d721ec2058c7eb005102be05a9088814f067c06340998a4a221a04bc2ed00c1024e68c85d480e3152405c406f815e106c7d3406183fe43a48018161225d01563f58014809f23ac05e404385221782012c025152614b461740258a56145a007c5291889002e012800f04ae002c9ab86590fd60fac0308742804b0d4c1ad800b001e095c3f58015106a4d5c33085ef23160fac8fd838f06b20a8c012892f0086013c5c88b012602361405390a2809f20f463a809915ed010e00a8ce0804b095c21482611302025c38d8898801f0d4c007800b00aa0d6c41a80150bd21a441f18532801f01541a9838f00160d6c037800f0be205dc0588138801f01bc00580550d6a0d4c1ac835b001e320c5368e1f1722013c41293010e2e38c46c2876b0eda)) (q (ReplayFast.packedGroup 6 0x55c01b8103038e19a432c86610912194c324805924f615f48c0857909c60d9c2cc8683039a014c2b0856b02e6157401c8081000201040378fd71f92130c052cdd91b9e10fc6a4406f8b16188430f40418aba3f4c87790d121f2058c037804081031224329800b020619a432c86610c9249ec2bc81cd0ad60a941e3406f88b206a40d2806e80832874510843f143100e616680810b1214bc01c91b7218245bc02091d28073221401c84c3217646bc8e88041836e116201cd07f227645040db9082806f071c27184890ca6002c08186690cb219843248059006e49ec2be91810af20d9c0b9919b0d06073402985610ad6162c2ae81f3014200e489092232366487c85e82cd22d6221402040a189c6168201cc1f30c42049c01c81a9014a106c8d69119036e42e201cc1d5083600e405085ca83ab46b46f99162824f07cc80490551faa41347e18fed03b2057c020c4c30081040e3cc85ef0d6a071c2d190a50b36138c244827b0c6e05cc243932703aa0b54208868300a6162c3108f2b06be134c08140a58282049c00080a51fa9040e90b903d0206029485841d5838e0d7c2f786b5038e168c852859b09c61224005827b0c6e121c2b884110472014c0b985f7264e07540ed85ad0526459a0edcbd1087e2fe45d581db176d07560ea8bd7174e2ecc0edc38302050756882831b0ea6459c1498677064a1dca0e7c5291475071e24481c6839b0d7427781730d15071e0e2883a835b4d042ce4053891217bc334827f0b3a47ec32c86610ca6014c324419f84e22a0a0b9c6b50fd619a4150812f056d01f60b9807c83171604209407392d601ca0c4c04d00e506163348a0a82db13ac00741178af2166c2a982fa822b126c4f4410d8066007c13140f99cc241dc17d805f27e903b62ea8f0f212d03961c191b481c313548d440df8fc60b3c3a440db84ce06544b540a3830a4bc204dc31b03d64a22040ca4b149101f6084937e808306dc0c4933a806b0d0c020401b9d763ae435340178bf61c9a007c00b12f2005c00d843b006a245c8838753133e1d543bb875f245e0a9c06f831b1b56003c1c1917b252a0a4c93e9321210a20dc17581d90a8500d60058979006a00bc6b34035802e006c21d807d006a0bb44a182e901364d5c8fd80810afa028c1f4409b802e006c21d807d006a0bb44a185ef05d21ac431b85f7001625e411c82931b5501f600d862e806b002c4bc801b0876005c745839d04721ddc3f587690a1a425c007401b801625e400d8007122e00be0ce88e8805b0a242fc836b04ba1dbc31c880d1cdd006e1af8d66802f005c03e835f1ace001c0164017802e359c00d843a805b068448b401b801e247c6d5401780fa34dc0e38016801f026c0078c32802f269433d801b002e3994017865f0b0a160c29a802d01b600d42668558806b062c289402f8b6a16e423f8ac0802f006c00590ff005e4b3400b8663284e0cac28982310315005e87f801b005e4b34070867b0cce039400b82511119005e07290ff003600bc07080c50cf6002c34986670a1a245c4a189791b5615cc33b831b0bf200d43328017093a02dc3f282c70fb60ba43144035a59a197c2c184c10a2602dc0d6818a805f00bc01a80e5848e2bb201ac0e10cf6199c07285830f6e067c01a878b016e0b1c17c890f0b2611f413a85b681cb0de43498665002e143c05b825111a24de41d582c701ca03e2017c0e1001600bc1e1832a805f198433d801d048e08c490885b502da3a5c487855905061014274808a8037002c87f83790d26199c2f68eb301c2269433d858108ee073c298801b0bc2179448b89431b5617dc3098225079a19dc3558665101203b436b802f048e045438385c110ca47e42789240803717b400583790d260a5c14c80ed002e094400d40ed8656045c076810d11aa475200dc379003602dc19582d10cca219428781cc839f038487f81cf121e034a0e7c251048e0062069c5ed06f20b4438380b701a5071e03e90ff0b521a4c69b41c3847202c20b8c2ed22f5049e0938a1b157204945da40cb819605c209fc669027d06f67e58bc2837711cc06e4081886247ea009c00b0469001623580810d7e004c002879507f106d63ce891280af015c9ab41b1805248d20d7c9ff02a506ae18d838324ad068e0ce930e8343094c004419d847200220ccc5810ca21d1480841978cee06641a5418d80523b120c5c45508f6112a097c18b0bde04bc2188170831717bc09781710af60f22097d0dd21964692053c6d908a101ce0e881cd0216478202dc0070029015e039818d00ae016c114829d025e033c35a86b704264d6204dc523034501ce795818b013608a499e8171112e017c09792ff0d3e1adc9218019014e01cc15e93828317062c35a812e831708a40c5829c825f08a414e82b3267a182c097418d8452002c13140258c82009423040a38bde462c8fd80530146062e067849283070bfc205417b847a0c743e241778e72130c37a4011a62a4bf4261846900223f420bac14d22a505be23a861c82db1204222415b88ea141a09fc6910bd6288a099c3db178904c659d823d1785037e4bc823d00f9034e14c8018804f1a44013409987b60f6464940738036067c0998e3a80871d543b48098800f002c0034019a59a01ca003c0070052011409a801901a6010c09a801901a6001c2c585c30e16) (q (ReplayFast.packedGroup 6 0x6f40828b35047a05c20dec105026e016c2948201051e016c59b800f005608f427193b1029a116a082c105001d068e0a681a4820b1a9402d86971cc603342f681370346340c67e8911190a0c6c2fc857324620e0c14981a5100a203411f823b0eaa1df4273810483471a9402d86971cc603340d184e309de116c147822b026e05340de81a5a4624b5499241a38bda14a4687413786be016e37481370346016c3d241a38dd204dc00781a50052068a0d2c001019a002c5e881a5178504de37481370e1508be02692f103a108ae2948d14837b14a40154137826e002c37480cd045608bc00482390ce61a241cb87ef0ff21d543be9105037a473a117c6e9001608ac06680090472094c5828b3b261e0a4c311917a84571ba4005822b0fde1d54117800904724414484422f801208e48828ba5176604fc4f9422ba4561ba205dc6b901de2a640a98b2d0175077633b838700862472069c2590011032e00389c280af015c06540bf83c608aa036d08b01b211b41c1831b0efa1d7436d839d073e441493e80eb03b208ba016c9671bbe03641c18937211611b41ce80eb03b208da015ccaf00da321c0158cb3005a32d41238cad013202fc594863d03b902fe0158cb3048e32b40368c87005a32d42e286731d820ba404c8ed1047204d465b86870fda48bc00a80bf0a62034c2d6424783ba00b465a802b196601b464385c5034500b6007802d005632cc2778246805b00b400784e3020500b600580c5165232c465b802b19662ea418d8c1308ba00b2036c06d02da32d2036c06d001208e400588e9175101b60058cad02da32d465b802b196616fc33986870fda48bc5d4806d017f1174953406d995a05b465a805b005632cc0368b290bda32dc65785bf0ce61a1c3fa86d70fde1da431285f70d524fdc14282cb182500ae657800b001e12240158cb5001e00046568c870b862ea405f802b196a003c0008cad0b861ad4183808d196e32c404c93de8057003c08b84eb001613bc2718cb1141e329c0a68ba90636321c3338001195a324c1f380990a3e32a434981590f8a08f45948195028200ac867424984f2036a123ccad141e138c6538159029a13ac64385c1190e32b41f3809922c1077e47b9104820f311c0838b98820b077c08240df83be037a122c1df1cf5090e0ef91868483077c9f4423783be49aa119c1df25ed08c60ef93ae845f077c367422d83be3d72115c1df1d4108a60ef86fc844b077c44a421d83be1b2a10dc1df15e505be0ef87e88107193c041816f08ea0f843d94217a7ee012205dc5f30d2202ea099c3fb07b204ca109c561001d083e0058bee840f16fc49842058e621de2100c4ef001d07fe265923c83eb07d415682af1e9507d678e82ab1e4107ce34d86a307663962070d241028100c607080310dd5044e4d3833f1ced038621580e0806b059401a40e382fe038c346805881c705fc72c8112806b038c0db81d910ea1b8437292bd0e4a00d20f7c6430d5d03de71f80f7113507ae33b8c5883bf07ac3f7922b03bd07ae005876903d6233441b88aa83d71da429488a3106e23220f0cb892745077e0f081df001d06ae09581aa83bf07ac00584e309de08ac0ef88ff1066251446688370ed61d8c2ea41eb86be07820efc1df0a5220b20efc12b03be14a446441e192be14a449e41df9c8220da0eec00b1751076e270800e822748f4089866483ab16940218760839b002c49f41c7839a16fc0e341cd829a374a0e3c14d1bb5070e52e8a530b7e01220d6d133200a0584876402786f2009a048c09113f5054633983150fe244140e18686812314a44fe40418aba003a01bc6f10be2199c01b819506f2162c147815107ce1c540268fde806f0cb41af839b09c6162c1f3828f02a205043338091071e483c88781ad1ef60f1c0208036835b11d438a8605082216ac0c140db8af2036a082c5f9070648c418d8677100a20343aa87cd0fca1df494485d3077a04141cf84b7037230520d2c5cd005221b208bc607022d06362e6818c815f0de405741578ce2508a089c11302ad02e605c84fa833b10542ee419987063efa0a7c679029d05de3a38e49050a0ac2012c37f004904be339917b070608e40974173833a4b4209bc1c50002149a097c0b10da9049e3b48446822f1ac439785e92205040e33d85eb08ee045a06dc67b1506167a052c38700590286735808b9f3610647c9408193f20022037c135102d01660058362807700ec00c4053a61e0452020c607033100e6000800e806f18c4247848901b6022c76c801d0a21000624480010bde391409785610a25000624481c700b217bc0e380010206122401b81cd02e6466c0d6808107d20ed4020803909c61a0c02985610b16188400584dd00de171c3e392fd0142106c7ea8fd70fb23f22050c3f3088617240a688a480df116c20d80a51fa900de24481c7020615ac2b08053039a138c0b9919b24f602040378037023a1a6495687cb0396002c09b8ae2810349ec050406f8072014c2b08177006f12240e381030bde00040d680368083040c0e381cd00a612242b58059008201bc1668a4f0a3e28ba037d27b09c6055a02cc5ef01f100e62f781c7091203e401c404182060734244800b09b900e602981c709c617bc24484110e3200040d68103006f19a41f4800b0d1a0f12000c103038e138c0e6848924f6) (ReplayFast.packedGroup 6 0x3d7c05482b91d3100167cd8089000a09c47a2400582c200747b980e9261a1b7c0088fa9000a0d147d7853b1f09022632586472449014e00980a1014e02bc735801d1ee603a40328471002608e4334864b0c8e1a84335827100a63ebc2da8e69155e38fc74985df1f4613540868fa908ce3b74153867d03c6086c1ed808880a7199c33580311dba02cc27d856b1e2a058c029844e81673d141ae83450eca3e12057c0a708e2004c20e80b304e2392c0188e3d015e0d741a287651cad02be00986690cce19ac14a84fb0ad602144d381130282042c0578494814f004c33486671cb63e4c05980a700620d7476a829509f6058c2b58f0a816719a432586470cce000c13885b4814f09c40188ed51e7a0d143b28f78814719a42ed40899392383200fc0f301b9007605e808905b21f5c13a801f01120074334864b0c8e199c2dc86310005007e00f80cc81130a0400f864b0d42022405185df1cd6007c053801d0e8a397c009866907ce02ca051c01f005239aa044c01f003a19a433383e700e2396a00fc01d0146022400e80a701461d1400f8667060e0c44208865101fa005406040fd803e007400980a70cd2199c59e8b4b16862d1c0ab8b3e8147007404fc0130cd2022e1f3807580ea0384045401f803a004c05386690c96191c33582a7003e043413e916d04de46c420780a0803f0a9c00e80a7013e0a040518e91003e03f43e88e3481fb007405380a31d22007c212801301fa10743e88e9881fb1f4474640f5807e00f479340a38502007400980a31816028605080e181661c8472f40b3882e106c72d40a39d323a3c20d8e34813f02cc153809f01ea007400986690c96191c33380a301c23e2c20e8e5f04ee16e40ce40f5813e3e6c051c2d3017a1f5a04fc01d0026027c20d841901c23e4a04fc0cd003a004c20b83f3013e029c334864b0c8e1a8c333866b01fa038472d8f2704ee13cc051856b0b723ad40e88f0b036e4e12070c01d281d02ce00e866907ce038400e80a70cd2192c33386a100e202cc07a87450bca00a479782ad1ebd02ce00e801308320a9c05386690d46199c0388021020a0ab40598e46820b007405386a30cce393c059c0b309ed03d679482ad1ea9038679382ad1ea102f632680f4803b1054333866b025a04dc13a827b050200740a0806f1d4e3aac7528e39007a039c03f86df26161bda00ec12d026e0a0408280e104ea029c333801d017a4ea408440bd850209d400e8137025a041407080a70cce4f4c05e81099c7a13d4334864b0c8e199c2158489026100760968137020a09d4053801d1dfe042405e810f1d8504c62dc81c70091043e33383451e0e0e9c02c41098d463a940e5816127523b0a00ec12d026e041405386a302c6059400e81cb27523a7a00ec12d026e04140b180e7035209ec20a80a70cce19ac05e8ec709ea00f4268855d0dc21b9495e87250212042c0e081431cea007405482a710464d1c766410981ce06a43338ebf03a607ec1cb8058817b1a8c33593a90179038605386a30d361a843358f151cd6043c0b28edd00364ea40704105850219ac05386a30d361a8408481051e2a39ac09881a9028204e60dc801a826304c42ae803d1be6420c76e81d327523bda084c667089e09d4334864b0c8e1a840148e5906220c3c0e181b50b69038608480e0826f04b433383b100b104c633384f480fb1a8c34d86a10cd639ac78a816502c6006c03e8edc81570574351869b0d4239ac78a8e990156061c0db801a825b13b4007410f82c603361408e6a814f09d4066864b0c8e043c09c80a6810b04b420e8084825b06b472d81651d69043e20485b8819b033409880a7021e1a8c34d86670d4219ac1d383b11f0a3c5413a828106ba3d14735844f068a059476e801b02120854070410f819a04b408780cd026319a433381db0005041613d8f2e819b0c44053ce5909ca003a042ce3d0e26390a009c00b026e004a02dc675070e4a1a009c013181e016c0078105051e08ac0098c29046a04ac00981bd001e15744628246802704c44db805b037a08d4007824d06fe138c22d84ef051e067c3d28013019a029c7d58084814f08d418e80a6810b06f411a800f00b62ae459b81a30d86343a009c00f00b613bc14781bd09c6116c33a837f046a1acc2ae8013010a08f41278307166e21fc0958246849f003c02d84ef051e06f4271845b0cea08d418e86b3002618dc2b585f70d5a201416286d900860de459b424d80b6003c277828f046a0c741d6800f00b6138c22d80a7190d04c6098852b005504c60de805b046a003c8128130848f0e0c18d83310eaa1ddc1cf852b047506f611a805b001e0d7c271836108b60a3c68a926906361d4c3af81bc833f016c33d800f09c6004c83b819f1cc102164938085208908ee1c187610eee201479f814f073a03640758545048908ae271845a837f0bb449541bd875a3cfa082c20100b5004e0098137037e1a9434b81050f4a1a742b281bd0a522cdc0de852908ae1a9434b81050f4a016c8dc80cd0bd60bb49368d0e837b115c352869d0d2e04143d2856500b646e406685eb19fa4ac459a413189de0a3a082c105037a2cec09b8c91026203341d68faa826304140de8b3b220e1d643cf832d026217a46818d2b0c6634520dec137037a32140de81050456033459a823d0bd233f498b8c268457)))) (q (q (ReplayFast.packedGroup 6 0x356c01492af0042002c1b986b9041220445e8817318b5015e6ad8029255e002411c820f25a24d8a029c677070e1cd402d93a70d5a018c1a640458af6015a01fc5f7042d00f61ed8012806b31740008c56806717dc0c540319b9a00e46e840218c2a34d42968ad2803f002c602401d8f921ee4114822d00d20d2200dc7530eaa48bc3bb88df0d59001633785cd000a334c0089339011e0b2a008d1e70b621d842fb8126800b001499c91e70b621d8c311929c800b0b2c5cf876f0c4620340c940038022007434d86a10c6e007c0108011000a19a4351869b0cce1a84335817d009a13dc26a91570006196c01e801b03a20f1a010c011000a192c3338021086e01f427b8279258203da010c18f00090046008801f886e0012008c089000a063c00e937103e50016002804b003e0044009940f0065007e04f80118022199c266856109e5004602f866907ce017c04480530026007c0028035083a011478a86690cce004c2a4855d083a106401f8621003a1a6c35080e7002218dc7cd85f700623b740b1807b1be61b9c0d4875100421f8c1389233016604ec52c404580be004c00f800500a600d420e80891e2a017c33384fb030e004c00f800500a600d420e86a30d361a8400d805303b2017c33384fb02ba13cc25e864d0c8e02e40378013003e001401a841d10ea1b7c98a93311db900d60448f0b0c8e199c3268045017213ec37d818701e63ad401a8e8c808b01d4022846d08ca3e547c68e690c0e4352022c0891e16121c247801d1ed20194310807f1f2a3e4c02280df12023de203fc01d0d361a848ca407580ea004a029c05f003e3ea40098669083a014a02fc00500971224007401f9cce017c71e81e3000a199c03f850b02ba012c20a842b0862397c72d84c308d21d3c3c492672662007a025c66709e6012c002866709e619a41f38e5b00e2121c00983f3155e1d1432886730052180a03fc05f000a007433486470d36199c35086dd08e210ac00983e71cb601c431b8e6b00fe06741fb802880bf399c00e8e53000a1a6c33386a102fe142c25e84d51cbe01ac234804b09f610542468485086218dc7358e5b008a1d3c064878d1cae079411480eb1c8652244cd829100520122025c0050cd2122400983e700670384735401f830e38e2008c01d1ee500160088005003a19a4333866b003e004c001803d050609a4019804b01c211c42d7808b052a13ec72c80850282125400e86690c96199c35080f3061206bc2f0805f00520f4a045c6690cce000c2d78471007a004c00e864b0d461a840c38491092a1394079874505a207442ef83570042017c1e9404b8cd2007c1f34033802619a4037817f01c23f3c9c5401f80220114002801d0d461a84019804b08ea0b8c045801f05a1022e01988450066012c17184750bee004402280050116007c02f408b802219a4045809916fa16fc5c740998cd248cc4268007070e2c72045c66704ca19ac5c88b13063613642d84077825a016202fc01d03ea3a1c73e82a91d05012e2158033000a007432586470d461a842d9860f000a004421580330c8e192c2d986a1009621142f0404b803a199c01483571706155c7ba8f3305523d8a019c00500bd0046002801d00661054215843100963e4c7358f731f364e9436f92fd002212f438e40118066105473580050862012c00e8f731e5e4e9436f92fd01d210ac7cd80110cce01dc2b088c309ea4ff47d793cd1e8a0b8416081bb01e602ac1578e9880ef10ac7cd84311f260edc20a8fa908d20fe2019ce6b00260044002801d00ee0a0c26d80331aa638fc03a4077811601dc735803d000a3cbc78a91571f5e01bc236816f1db9022e735800508ea004c00e86690506022c03fc5af0c5a00cc206407784263ea2029c3e71f1d00f6333803c80230044735403d8ad601fc0bc84fa8023004400e864b0c8e01dc01e8415085610c42dc8f9b22ae3e4c7b982e3076e03a426886df0dce4bf43a883f9238611a47d18fa9013a0b040298f148113199c044403d80ee199c01e80898ad6498201ec01d1ee63e1401e86a30d361a8478a81f303ae0e640ae8187027221e203fc66701f626cc2b5849909e611c436e407d8cce13ec27b85610db901de0028f2e80df199c0bf873e80a317d46e14011800a1a6c0078e6b1e5e00f47c2801d1ee61a8c2b583b31e2a0e640378f9b00220142037c02b0cd249342158f9300260f5c04c8c9a80bf00741414053803a3dcc7c286f3101601dc7af405183ae00747b980e91f3601d403f82310dce11ac23187511f5e3e8c37986191ebd012e07a8e5b0096391a008ce6b007a00747b986690d461a6c3508f1503ae00442318fa30fce0f0474c8f4900a2006a008ce6b003a3dcc074807d0481001632586470cce001402f80a304e216e4024800504e2191c325805f014616e43cd801d0cd200440148f9b1f4639ac7b98f4508c603a41c2841507cd004632586a102b6177a002c0110cce001433485bb0d010046029842b01110016029842b00a6105400e86a30d361a847358f731f263e6c01f83b70022006c0028edd02fe09c403786e1274901be00e8f7301d23e6c32586470d46199c33585b91e8a4f347d780a11ebe261407f8181042a490403740a188ea0b7a008c01d1ee603a4334866b04e2061c08981411e8a269c15381a9274a03fc3708985257a) (ReplayFast.packedGroup 6 0x1fbc3f687690ebe156a019c96d00ba0df433981a100b6030a013c033030a009c1ae86b901de015402680bb074e0e82019c37306ba0824090835f00160e5c013803307ce0624038871500d20dcc005820903120f9c1af8071010e113c00984a50b82069a013c6b904120d740058303086e0e84013815310a6052203ac21f046501060f0877e804f0de402093828007000c013406f8006060a034c0030abd0196001861680c7000c4f5405f8006065202bc0031c99010600182c2807719e427c401b80161a0c01d801b00b100ee01980130082006c0ae803b023a018c02f800f0aba04d40d485c311ca1fb43fc922f0efa015c65c904f03320e0c8458b09114e0e7c23682eb03b2091202bc00f0aba04d40d485c30a523d3c0cc846d00ad018e00d80150082004c019803b054e04742e185cd00c619bc47287ef0fda1d543b4875f2512156c9b440638082017e00985c30ce61a1c3f78755251225ca01dc003001e04d410185c3002a017c013822726b2064405b86730d0e1fbc3f687f90ed248bc401803b0a522e5c0368c3e807704d400a8c510b8619cc34387ed245e1fe40cc908b00c614c42fb803a80c701b4959405f8b8600542e686730d0e1fbc3f687f90f821da43af877d00be0f642c885970c8214a422e8107073a0d2c34a922680bf170c33986870ff21df43f6922f0fde1da43e0805f07b6165c0318b0711ee2e5a031c48b00da2d3202fcbc509162cf202bc3830ce61a1c3fc877d0fda48bc03688a1126e0e742aa80eb048900ce0098041003600ac33981350b86005434186850a521fbc652876900b2327460893a7006606443528dac80a7015c9154041803601040058135027a06a40ae8053116230141c1922b1d7a424491987ef0fda1fe429881d908da1da4917877d197203ac12291910a6e2fac002814701ae2e72029d22b0fda1fe4917806d12d9011623682448083006c014803180160ff2014d22b0fda1d7c3f78755006200a4237858f005500a691587f90fda48bc0368a1080370d4c00d835d000e00a4018ca5908de36da014c007005200b64918a3c8053032c003922b0fde1d5401481a90fda1d7c917876909fa003c2ae846f0636014c6234029903e4a22011c51d0009006e00783530036001c3398013180640cc3f6875f0fea1b5c2e28c050d7200a41b98209179a008c3158c010bee0ba41ae83b3022a0dec09088010a6200b45f5811117be0fcc1eb8728805b16945ce402986a6001c542401b80060d4c003801b161e003c01486910bd2288c542402986a630140148bd111ca1fbc3b481191739006e1a980030d6e001c1b885f10f621d32002c005003615fa002c35f0009008619080a48037002c959801b0402001200dc0410036017c9578005001e008401c896f1b2e04ac1238044804300b4002800f0036017c01092af0706018c095926901361d54034877709c6091c1ce82ed0061018e0028d971b3a0bb493684e30206366a016c00f1b32001400d812b255e49a404d87530eaa01a4917877709c6091c016405f801e017c0028021047a4abc00d84eb00260fc40b88d9c80bf008411e92af0036001402f84eb022e004c1f88c43262e366a02fc005004208f400d84eb00260fc46cc403586360e0c3ab4021801e4abc010888f0aba006c01a80048043000c00286b30042009c1bc839700be398c9bd804e80bf017c4e592af003635140d18d5680bf138c002404589c6373201acb510256091c2718b608037073c514401181d608da002d2af000a00d46ad8021002a018c00882a7008a37c46ad8063006a005400882a7004200140228c570642330c1c190fd050a434c1b5401180c6004462b805f00c90046032806300de004402f801a80df018c6ad80350342330a032c0631ab600d400a8005004201145b440118022018c6ad8b6b034237c2008c37f063a018c6ad8035002a001487e828525c24204842876f0ed208e4406877701623eb40c993a326422da423681d904860042031c003000a356c01a80150d220084007819500c617645b54063800600840028d5b006a005434885e9001e0f8c03181950bb22fca031cd5b000a003c81385c30912004a02fc1a11ab5006e0058bf0800b356c01a8015006a00146638d5b255e247c62e4005806a15fc6ad800500364abc47280578fda48bc03687f8803700146ad92af11ca1fe43be87ef0ed2006c005803500422eac02b83790bda43c45cd4057806a002c5d58d5b11ca1fe43be8b0d05da4e8c5cd40059ab6015c01a85bf19864abc3398383000a2da402dc205239d00166ad80570b7e002c5f8803519864abc1c1831b054e001462b401b8472015c0058d5b255e19bc02d801b00be2fc45ed88b51791017e49889c28037356c33785bf17e20e0c00d910480b7356c02b800b006a330c1038baa80af00d42d692af1ab6002c02b802f17e9015e1c18d5b0ce606840058057025e2c348e780e500121ddc2fb823902ed015e6ad81a100160bb458681510012201c11c908b0c464c3a01ac03500ae016c6f58021041200d402b8c5700162fc46ad92af0cde0dcc1c380431635016e01a8057232500ce47287ef0ed23d9c01993d880af001c6ad4035804200d409f800e806b016c6ad8029004206842c5800b255e0dcc02b800104122fd45b68df9006a23943f7876920f615a49fd405b801e)) (q (ReplayFast.packedGroup 6 0x1c440a6816703e20c6c3a9875f029e00ec33c87ab044607dc2638469043902c6007855d25121d543bb87530ebe48bc6c98d8f12824c9404d867701b249fc008814b0a8213fc111821c81434a243ad87a70ea61d7c18d851d001e148c01080a1097618ec24f888312c2004694487550eee1d4c3af922f264a03648458383029611b41ce8011073d0286007802125121d4c917875d063612d403c8025014202c404d86772116099432285f70ae216d418c40b1801e00844b040a18eb61c443a987ab029a19e426380a102d101be005847100dd006629886770ed21dfc9ec81910a02173c00c849d06d102be3b087630eaa1da43bc81de80cb0c6c4028807101a1d543b1877d06624e4c992404f8cba019402740ad8ad6003a055d1dd216647340569204812b04ac040406580ca4caa004c03524b64ec4149917b03b2019c00440238a56008a025c021001d00ce019845f0095000608b8000800f001c071404f800e013a01bc0370001024e07c8000811f001c381408d8b520002043c82b000102161cd80008103001c22e407f8d86000203ed011000101ee277800080f31a3400040778cf60002038c007194901a6003825e8057001c015405b800e2e9a02cc007193501560038a0c80a7001c5d74051800e2eb2025c00717610126003890c808f1a3c000404582da0002021c00709ad0106000827f049100fe000827504f6036a019c00707064b2a018c0070b4d00be000836110f637ec04a4029800e0e3a013c2010001008e0078855000213bc011802589d60002011c023004a07f4003902500550096003800b0cea00ac08a8383029a07b405489370a8a151c3bc870f0ec605ac1a6834900f20c8c10e40238a5a003c699802189c6000200dc13308f1001e013800e8003003c0138081012606a4000831b016601fc014801b005e00ac33b800f0aba00841bc802500460ba41788033050a00c4022800703ba079c18f4033a5c242143b58769008e1d8c3bb932503f24c82018c5ed0e0e00fc2844023a4da2e7c8d38045050a05140244021806605c40108fab004500a600080af0002024c059802900b60cb403486770a5201dc0288021088206fc0438045050a17ac01f402980b601fc00080b301260c6c05783790352003c291852900620154012811d0256048c04282031126010c0c88761100a022c02081eb264a036417885fd017d009633b8379054e0d940cd875303ce1d7c4cf81dd0ab5008e0438239008a17ac02c4001801e0094000803300f60202000c025005e002c0298001010e1ad403e804b047a008c0bd8927008a0ba40468048804b002c047807d009601c43ac87530f3e48bc4cf80290002021c29480810a3a001402f803100ee08f40bd8595008a17a401240718052020400080871dfa08f428e800500be02c2025c08100960714038407b80f6003c28f800500bd029e007805f0a3a0012049c00b012501a6294803080b714a402d402786ba009a02cd0770091014602c805b00d201440b840a58bf239bc96792b4812b07fc00c4027816e02ac04a815306e60824013800b0fba4c1424a843709c2029c0529382815702540a983730412009c0058489091e08bc05a402786be009c0404095815609d410882fd096602543eb85b6816f0d7c04040b3804600a62948028816314a403b40af8a520162055c35f009102a60f78f0c814f214c1d3835f029213da052c96b0fba0e5498e82e1150e0a0a009c4210025028e211801281431064009407980f2004a04fc41b0025027620b80128133170400940058d26001204ac0d50129018e013806280cb0f3c032409380a6023e294806880af015c007408b87061ddc11d839e80fb016c294807c81130f64009405d8cf2024a028c069047a01da022c0450a520172003c00700a1021e0038086807f001c01f4085800e113a024c007009101c600380708103001c43e407f800e20d203ec007196901ee0038d4080ef001c5a54069800e2f5202ec0071af9016e0038ca280b3001c6c04055800e24e2029c00717cd01160038dc28067001c5ae4031800e3612017c0071b9500a60038c3c8047001c627401b800e371a00cc515000900569668004801303ac0224007800e00bc00440078012001c00a8db70032014c6564019801e001c00a8c471b6e19bc0048387254a4a643f78769274e06cc56b83730412010a00ac009000e00540148033001d00561ae8007001211bc491400981a2002c4b9800f001600c40d080091612006c49f801517a217e40c681b105d20bb41bd815300550056005801b127e00c4004813f0056005495940098046003c018800b003624fc00c8531243a2f4402a85f7263e234c105803102aa4c7c00489f91c92034c09f81a10d063b6c067931d00b2080c0e440558062003c00d83a30033002c49f801900aa2f4200cc0d30032092c0044055a5321fe43be87ed245e19bc0d0800b031a39bc174837b02a614a402a40318016001c1fe401b800e003c0008030800f001c2c5868300ee006a02acb07174e2e5c38f8bd6806713b400d40158066247c00a8033070619cc02a86ad01ca0b9440382ed136a002c0d081511605015633985f700aa188c34387ed0ff248bc036800b26d101563398cb91f121de429887f110ee4b3434385bf136a4c7c0404033802a1734339805d06fa00cc2df91eb0d0e) (q (ReplayFast.packedGroup 6 0x351a000c0050022005c05380150002001400b80110352003400786210aba000c11e801302560022001c0270c4200dc09580128003000c0028001002200f40068015001e01ec010801913c62d94095801b893e02ca00cc31b047a1f1463e8a671bc60df40578f3e8023000c0568017002a00340138005000200445238dc5001e00846c9808118a203b40ea837916bd00460028001001a0054008800f00ee001400080270352157401080810052006c00c808500be1834027401993b6222458c8b59169e0c6c47e80650e6a0064045401b804e08f400d93170d7a4ec200dc027012223046204011802a009c0068a3d1b6223f42fb808516aa003c0108d8901da311a001c0110006009c51f40038022005c6df8daf002a003447e85f7000602145ab823d2762003c0a680210631000e00a8dbf070636bc0068dbb0cfa3eac0018b568023009c006801513a6006c4c7801114a5006e01e89d3001a005400d925b22f60a4c01a9125276244140ec846d01d6019c3ac82250f3e1ee41a385968037003411e801b0a522d1200dc3e7002a274c1c1803d002e00a47bd808d0009004609581ab0a3a004200bc027002d000e0238002802f008c002828b13ca00540068001002e07f4310800d025614a40098ace802f140c55f896921e6022418d88fd0f8a17dc11e8085023500461238010802b0114007801507ce00ac01e802100d200a4013802b0a3a14a4017807100aa023c0ba4015805614a402c400d801e25d44d58005005200cc01c804500360f9c0068021004e0454056919f002a1a940ac807301e2454a00ac049004e04540028039008a006c01483e7006602b48cf81e903e200040108f7b241e003402b801723de01e47bd806f0ac24824906809f08d240e410c827923b10036002806312e9001e01c8005804e00140068015001e157400e80050016045400f8007047205c41ef8008800f0014003801d002a007c3f5802525621bc2012c3bf1481007e003800f000a4f9c32c808703f90076002801c800f005400380050016045400e800f00420034016855d0352007c5128a2710520c6c1c18677093e022c7d587e513b215cc03f8a30803f15740d48529105e28e418d83830cee00240458fab047e1d543e689db251201fc52081a5032e02941dd843d0202088200ec02b0a52015200ac0051401004e1c1928901361d4c3aa922f0ebe1ddc84580d9264a0e741cf846d03c603ac121801d224a1802003c1fd000b002c0028015025604740ae80131b92153418d804b00621d843aa832f001e00ec0568025000e36dc11e8099003e2d7a003c0ad005603140498579008200fc5af8697000e025a01dc015025636fa018c015000a04ac009804b1b2600ac2ea8c508027001400a812b005600c4009803b14ee012c6c7403b802a0014095802b00ca422c94a846d063625643b087630eaa1da43bc832f073e0e740f481f1043623dc62640138062001400a812b0056047c0948125008a003c010804302be05940f481f106360194918908b0cee4c9494a93b100da11b43b187930ef20e7431182ed0026028c01d806b097e0edc03a864480870054002812b005600c4022800f004205741cf87790ef61dd43b186d7245e01340219229013200d49928a7704721af43f58d88809b48c40154043825600ac0928a7700772b446c6807f169d00c6002809500290016019800f004a00c40078021015a005402192b7005e053400280790075010e018814d001e00840568015015214fc03c8005005e00ee0ae802900de44c48ad915502ca02747f385bd22a500c60078021015a005408e8bed17b200c428e802e80630c64034803101322fac02080c5007e01841768b0a80630574166828104fe09e402680290155007e1bc818902b20b3200ac00f0042002c01d801f17a200cc4b98677002a2f945ec8e6f100e1d8c3608b98802b003c010800b0076005400f8bd1006625cc00586770a522f1c28e80050a52127c0a686af0a8a151c4ba8bd300b622840438e6f24da2f3440382f1014a3ec4189401f801e002c01d801500fe25d200ac03b039a0114007805325da010c14082e90016005401d815d00420564018801f00a22fac1c1814d2836456c04f8fe6806300ec0108031007a026402e856b059901760ae83ed041a069a018cbe900622f7c5ec809911f5014e00a800b00760574029802b16122fa401880a117be19dc17691b517a202645f0800f0bee4814886858100424c14855840b00f9014e00a800b007644ac01d800b002a057404c805d07da443428e800f005e008402990d680bb026401e803b222e481c025800b0e024584029c05305da031a029c14d00d100560058045007625cc01d801500a601745e8808301434ac458440838a524ac4583405d8bd615ec04980832691014e01d8049805614a402d4015801e008401d815d001630345f28bed00a62e8424f837f0052053428e90c50a560c8402e802f0a622a242b890cd002a27da01dc31b014200ac01d8049009601a40a68679093e1b6438687ad02ce05a426284c703b2039c23482290f761474291854a80770284015803b0ea649a201dc677014200ac18d875f0f56003c0108069029a3cfc01d849f0db213141c482230e1a15140b3816901ce0872050c0a125121d4c3af800f004202c40a685d5264a3142059d2890eb6) (ReplayFast.packedGroup 0 0x450016001c0078011000201ec0108529002a00343968a2d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36801 : (runProg 6 (evenMask 217) (s36801,get4 s36801 0) p36801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h51 h64 h79 h84 h92 h93 h102 h104 h106 h108 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z6776,(R u1 Z4 1)⟩,⟨Z796,(R Z4820 u93 93),Z7698,Z796⟩,⟨Z1794,(R Z5403 u51 51),Z1794,Z1794⟩,⟨(R (R Z2848 u23 23) u51 51),Z5839,(R (R Z2848 u23 23) u51 51),(R (R Z2848 u23 23) u51 51)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4209 u102 102),Z6917,(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4944,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2023 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6052,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4432 u106 106),Z7104,(R u1 Z389 1)⟩,⟨Z1217,(R Z5056 u127 127),Z1217,Z1217⟩,⟨(R u46 Z2299 46),(R Z5661 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3417,Z6300,Z3417,Z3417⟩⟩,⟨⟨Z583,Z4650,Z7314,Z583⟩,⟨(R u27 Z1559 27),(R Z5304 u51 51),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2544 121),(R Z5750 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,Z6580,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3988,Z6811,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4845,(R Z7830 u116 116),(R u1 Z823 1)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5518 u93 93),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2878,(R Z5863 u51 51),Z2878,Z2878⟩⟩,⟨⟨Z261,(R Z4269 u102 102),Z6971,Z261⟩,⟨(R Z1073 u93 93),(R (R Z4978 u93 93) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2089 57),(R Z5605 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6104,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,(R Z4510 u127 127),(R Z7161 u116 116),Z446⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5231 u93 93),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5697 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3470,Z6358,Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4700 u51 51),Z7455,(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5337 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R (R Z5767 u106 106) u127 127),Z2611,Z2611⟩,⟨Z3706,Z6664,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4030 u51 51),(R Z6854 u116 116),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z4864 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1883,(R (R Z5542 u93 93) u106 106),Z1883,Z1883⟩,⟨(R u57 Z2946 57),Z5968,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4312 u127 127),(R Z7034 u116 116),(R Z298 u102 102)⟩,⟨Z1118,(R Z5004 u102 102),Z1118,Z1118⟩,⟨Z2206,Z5625,Z2206,Z2206⟩,⟨Z3319,Z6172,Z3319,Z3319⟩⟩,⟨⟨(R Z489 u106 106),(R Z4553 u106 106),(R Z7213 u116 116),(R Z489 u106 106)⟩,⟨Z1339,(R Z5261 u102 102),Z1339,Z1339⟩,⟨Z2415,(R (R Z5715 u102 102) u106 106),Z2415,Z2415⟩,⟨Z3521,Z6428,Z3521,Z3521⟩⟩,⟨⟨Z683,Z4738,Z7513,Z683⟩,⟨(R u65 Z1692 65),Z5361,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z5783 u106 106),Z2678,Z2678⟩,⟨Z3776,Z6724,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,(R Z4083 u106 106),Z6887,Z87⟩,⟨Z910,(R (R Z4897 u51 51) u127 127),Z910,Z910⟩,⟨Z1977,(R Z5566 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6004,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4402 u51 51) u93 93),Z7059,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5020 u106 106) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2273 108),(R Z5645 u51 51),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3352,Z6232,Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4584 u106 106),(R Z7270 u116 116),Z548⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5277,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R (R Z5733 u51 51) u102 102),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3574,(R Z6488 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),Z4782,Z7612,(R u7 Z722 7)⟩,⟨Z1734,(R (R Z5377 u51 51) u106 106),Z1734,Z1734⟩,⟨Z2767,Z5812,Z2767,Z2767⟩,⟨Z3832,Z6751,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3884,Z6787,(R u1 Z10 1)⟩,⟨Z800,(R (R Z4825 u93 93) u127 127),Z7769,Z800⟩,⟨Z1808,(R Z5414 u127 127),Z1808,Z1808⟩,⟨Z2854,(R Z5851 u127 127),Z2854,Z2854⟩⟩,⟨⟨(R u84 Z187 84),(R Z4213 u106 106),Z6921,(R u84 Z187 84)⟩,⟨Z1032,Z4949,Z1032,Z1032⟩,⟨(R u104 Z2073 104),Z5589,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6060,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4456,Z7119,(R u65 Z415 65)⟩,⟨Z1222,(R Z5198 u106 106),Z1222,Z1222⟩,⟨Z2308,(R Z5665 u106 106),Z2308,Z2308⟩,⟨Z3427,Z6316,Z3427,Z3427⟩⟩,⟨⟨(R u92 Z589 92),Z4666,Z7334,(R u92 Z589 92)⟩,⟨(R u27 Z1572 27),Z5308,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2551 121),(R Z5755 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z6600,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4005 u102 102),Z6820,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4851 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R (R Z5522 u93 93) u106 106),Z1848,Z1848⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z5867 u51 51) u127 127),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z268,(R Z4274 u106 106),Z6983,Z268⟩,⟨Z1077,Z4984,Z1077,Z1077⟩,⟨Z2105,(R Z5609 u106 106),Z2105,Z2105⟩,⟨Z3231,Z6116,Z3231,Z3231⟩⟩,⟨⟨Z454,(R Z4520 u102 102),Z7182,Z454⟩,⟨(R u121 Z1271 121),(R Z5237 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5701 u51 51) u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3489,Z6374,Z3489,Z3489⟩⟩,⟨⟨Z652,(R (R Z4707 u51 51) u127 127),Z7465,Z652⟩,⟨(R u92 Z1638 92),(R Z5342 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2655,(R Z5771 u106 106),Z2655,Z2655⟩,⟨Z3715,(R Z6702 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,Z6860,(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z4868,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,(R (R (R Z5546 u51 51) u93 93) u106 106),Z1895,Z1895⟩,⟨(R u121 Z2950 121),Z5976,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4379 u93 93) u102 102),Z7041,(R (R u7 Z317 7) u23 23)⟩,⟨Z1124,(R Z5008 u102 102),Z1124,Z1124⟩,⟨(R u108 Z2217 108),Z5630,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3323,Z6180,Z3323,Z3323⟩⟩,⟨⟨(R u27 Z496 27),(R Z4560 u106 106),Z7227,(R u27 Z496 27)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z5265 u102 102),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2423,(R (R Z5720 u51 51) u102 102),Z2423,Z2423⟩,⟨Z3545,Z6448,Z3545,Z3545⟩⟩,⟨⟨(R Z700 u110 110),Z4743,Z7532,(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5365 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2689 u20 20) u51 51),(R (R Z5787 u106 106) u127 127),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3799,Z6731,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,Z6892,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z4901,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),(R (R Z5572 u51 51) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6020,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u93 93),Z7071,(R u7 Z340 7)⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨(R u108 Z2278 108),(R Z5649 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3359,Z6248,Z3359,Z3359⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4602 u51 51),Z7280,(R (R Z570 u28 28) u44 44)⟩,⟨Z1464,Z5286,Z1464,Z1464⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z5737 u102 102) u127 127),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3591,Z6502,Z3591,Z3591⟩⟩,⟨⟨Z764,(R Z4789 u106 106),Z7634,Z764⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5381 u106 106) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),(R Z5816 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3841,Z6756,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3931 u102 102),Z6798,(R u1 Z16 1)⟩,⟨(R Z806 u79 79),Z4832,Z7776,(R Z806 u79 79)⟩,⟨Z1816,(R (R Z5510 u93 93) u102 102),Z1816,Z1816⟩,⟨Z2863,(R Z5855 u51 51),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4224,Z6934,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u23 23),(R (R Z4968 u93 93) u102 102),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5597 u127 127),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6076,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4469 u102 102),Z7139,(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5205,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,(R Z5669 u106 106),Z2336,Z2336⟩,⟨Z3437,Z6328,Z3437,Z3437⟩⟩,⟨⟨Z599,(R Z4674 u51 51),Z7364,Z599⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5312 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5759 u106 106),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3658,Z6620,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u106 106),Z6830,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4855 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5534 u93 93) u102 102),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u104 Z2914 104),(R Z5871 u127 127),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z284,Z4289,Z7003,Z284⟩,⟨(R (R Z1098 u30 30) u54 54),Z4988,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5613 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3301 126),Z6128,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z462,(R Z4530 u102 102),Z7193,Z462⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z5707 u127 127),Z2401,Z2401⟩,⟨Z3498,(R Z6396 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z657,Z4716,Z7476,Z657⟩,⟨(R u92 Z1649 92),(R Z5351 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2659,(R Z5775 u106 106),Z2659,Z2659⟩,⟨Z3722,(R Z6712 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R Z6867 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z4887,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1914,Z1914⟩,⟨(R u121 Z2954 121),Z5984,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4388 u93 93),Z7046,(R u71 Z322 71)⟩,⟨Z1128,(R Z5012 u106 106),Z1128,Z1128⟩,⟨(R u108 Z2222 108),(R Z5637 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z6192,Z3327,Z3327⟩⟩,⟨⟨Z515,(R Z4566 u106 106),Z7242,Z515⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z5269 u106 106),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2429,(R (R Z5724 u102 102) u127 127),Z2429,Z2429⟩,⟨Z3550,Z6462,Z3550,Z3550⟩⟩,⟨⟨(R Z704 u110 110),(R Z4750 u127 127),(R Z7550 u116 116),(R Z704 u110 110)⟩,⟨Z1706,(R Z5369 u102 102),Z1706,Z1706⟩,⟨Z2735,Z5793,Z2735,Z2735⟩,⟨Z3821,Z6740,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,Z6898,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4923 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5577 u51 51) u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3021 57),Z6030,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4416 u93 93),Z7076,(R u71 Z363 71)⟩,⟨Z1202,(R Z5042 u51 51),Z1202,Z1202⟩,⟨(R u108 Z2288 108),(R (R Z5653 u102 102) u106 106),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3378,Z6268,Z3378,Z3378⟩⟩,⟨⟨(R u92 Z575 92),(R Z4630 u51 51),Z7293,(R u92 Z575 92)⟩,⟨(R u126 Z1541 126),Z5295,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R (R Z5742 u102 102) u127 127),Z2507,Z2507⟩,⟨Z3608,Z6524,Z3608,Z3608⟩⟩,⟨⟨Z775,Z4796,Z7653,Z775⟩,⟨(R (R Z1764 u102 102) u106 106),Z5391,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),(R Z5823 u51 51),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3860,(R Z6762 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3974,(R Z6804 u116 116),(R u65 Z20 65)⟩,⟨Z811,(R Z4838 u102 102),(R Z7796 u116 116),Z811⟩,⟨Z1822,(R Z5514 u93 93),Z1822,Z1822⟩,⟨Z2874,(R Z5859 u127 127),Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,Z6950,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z4973 u93 93),Z1056,Z1056⟩,⟨(R u104 Z2081 104),(R Z5601 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 Z3199 126),(R Z6094 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4475 u106 106),Z7152,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5225 u93 93) u106 106),Z1235,Z1235⟩,⟨(R Z2346 u110 110),(R Z5682 u51 51),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,Z6348,Z3445,Z3445⟩⟩,⟨⟨Z621,Z4688,Z7420,Z621⟩,⟨Z1614,(R (R Z5330 u93 93) u106 106),Z1614,Z1614⟩,⟨Z2596,(R (R Z5763 u51 51) u106 106),Z2596,Z2596⟩,⟨Z3666,Z6644,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,Z6848,(R u1 Z36 1)⟩,⟨Z864,(R Z4859 u106 106),Z864,Z864⟩,⟨Z1871,(R (R Z5538 u93 93) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z5958,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,Z4300,Z7016,Z294⟩,⟨Z1108,(R Z4992 u106 106),Z1108,Z1108⟩,⟨(R u46 Z2154 46),Z5617,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3306 126),(R Z6162 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z478,(R Z4545 u102 102),Z7199,Z478⟩,⟨(R u92 Z1317 92),(R Z5253 u51 51),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2407,(R (R Z5711 u102 102) u106 106),Z2407,Z2407⟩,⟨Z3505,Z6408,Z3505,Z3505⟩⟩,⟨⟨(R u46 Z665 46),Z4724,Z7495,(R u46 Z665 46)⟩,⟨(R u1 Z1668 1),Z5356,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2663 u116 116),(R (R Z5779 u51 51) u106 106),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3754,Z6716,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R Z6881 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R Z4893 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u102 102),(R (R Z5561 u51 51) u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2958 121),Z5996,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4395 u93 93),Z7053,(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5016 u51 51) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨Z3337,Z6212,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4577 u106 106),Z7262,(R (R Z544 u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5273 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5729 u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,Z6470,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R Z4773 u102 102),Z7597,(R u7 Z714 7)⟩,⟨Z1724,(R Z5373 u106 106),Z1724,Z1724⟩,⟨Z2757,(R Z5807 u51 51),Z2757,Z2757⟩,⟨Z3825,(R Z6746 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z159,(R Z4197 u93 93),Z6906,Z159⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4934,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2018 71),(R Z5581 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6040,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4426 u102 102),Z7088,(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R (R Z5050 u51 51) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2293 108),(R Z5657 u102 102),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3386,(R Z6288 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z579 108),Z4644,Z7300,(R u108 Z579 108)⟩,⟨(R u126 Z1546 126),Z5300,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R (R (R Z5746 u51 51) u102 102) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z6570,Z3616,Z3616⟩⟩,⟨⟨Z780,(R Z4814 u93 93),Z7661,Z780⟩,⟨(R Z1788 u51 51),(R Z5396 u127 127),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2827,Z5832,Z2827,Z2827⟩,⟨Z3864,Z6768,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z6782,(R u1 Z5 1)⟩,⟨Z797,(R Z4822 u93 93),Z7699,Z797⟩,⟨Z1797,Z5405,Z1797,Z1797⟩,⟨(R (R Z2850 u23 23) u51 51),(R Z5844 u51 51),(R (R Z2850 u23 23) u51 51),(R (R Z2850 u23 23) u51 51)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4210 u102 102),Z6918,(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4945,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2061 104),(R (R Z5586 u93 93) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3071,Z6054,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4434,Z7107,(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5194 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2300 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3422,Z6304,Z3422,Z3422⟩⟩,⟨⟨(R u92 Z584 92),Z4651,Z7320,(R u92 Z584 92)⟩,⟨(R u27 Z1560 27),(R Z5305 u51 51),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2547 121),(R (R Z5751 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6592,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3996 u93 93),Z6812,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4848 u127 127),(R Z7840 u116 116),(R u1 Z825 1)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5519 u93 93),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2885,(R Z5864 u51 51),Z2885,Z2885⟩⟩,⟨⟨Z262,(R Z4271 u102 102),Z6973,Z262⟩,⟨(R Z1074 u93 93),(R Z4980 u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2095 57),(R Z5606 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z6108,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,(R (R Z4514 u102 102) u106 106),(R Z7170 u116 116),Z450⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5233 u93 93),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5698 u51 51),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,Z6360,Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4702 u51 51),(R Z7459 u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R u92 Z1633 92),(R (R Z5339 u93 93) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2612 u116 116),(R Z5768 u106 106),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3708,(R Z6666 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,Z6855,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4865 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5543 u93 93) u106 106),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z5970,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4372 u93 93),Z7037,(R u7 Z304 7)⟩,⟨Z1119,(R Z5005 u102 102),Z1119,Z1119⟩,⟨Z2207,Z5626,Z2207,Z2207⟩,⟨Z3320,Z6174,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u106 106),(R Z4554 u106 106),Z7220,(R Z490 u106 106)⟩,⟨(R u27 Z1355 27),(R Z5262 u102 102),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2417,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2417,Z2417⟩,⟨Z3522,Z6440,Z3522,Z3522⟩⟩,⟨⟨Z689,Z4739,Z7516,Z689⟩,⟨(R u65 Z1694 65),(R Z5362 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z5784 u106 106),Z2680,Z2680⟩,⟨Z3780,Z6725,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4084 u106 106),Z6888,Z88⟩,⟨Z915,Z4898,Z915,Z915⟩,⟨(R u7 Z1990 7),(R Z5569 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6006,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4404 u51 51) u93 93),Z7061,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5021,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2274 108),(R (R Z5646 u51 51) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,Z6236,Z3353,Z3353⟩⟩,⟨⟨Z551,(R (R Z4586 u106 106) u127 127),Z7272,Z551⟩,⟨(R u92 (R Z1443 u91 91) 92),Z5281,(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨(R u108 Z2486 108),(R Z5734 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3575,Z6490,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z4783 u127 127),Z7620,(R u7 Z723 7)⟩,⟨Z1741,(R Z5378 u106 106),Z1741,Z1741⟩,⟨Z2769,(R Z5813 u127 127),Z2769,Z2769⟩,⟨Z3833,Z6752,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,Z6790,(R u1 Z13 1)⟩,⟨Z802,Z4826,Z7770,Z802⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨Z2855,(R Z5852 u127 127),Z2855,Z2855⟩⟩,⟨⟨Z189,(R Z4216 u106 106),Z6923,Z189⟩,⟨Z1041,Z4950,Z1041,Z1041⟩,⟨(R u104 Z2074 104),Z5590,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6068,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4464,Z7122,(R u65 Z418 65)⟩,⟨Z1223,Z5199,Z1223,Z1223⟩,⟨Z2310,(R Z5666 u106 106),Z2310,Z2310⟩,⟨Z3432,Z6318,Z3432,Z3432⟩⟩,⟨⟨(R u108 Z590 108),Z4667,Z7337,(R u108 Z590 108)⟩,⟨(R Z1577 u23 23),(R Z5309 u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2560,(R (R Z5756 u51 51) u106 106),Z2560,Z2560⟩,⟨Z3649,Z6602,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4006 u102 102),Z6822,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4852 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5527 u51 51) u93 93),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5868 u51 51) u127 127),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z269,(R Z4275 u106 106),Z6986,Z269⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z5610 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6118,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R Z4524 u102 102),Z7185,Z456⟩,⟨(R (R Z1282 u91 91) u93 93),Z5241,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5704 u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3491,Z6380,Z3491,Z3491⟩⟩,⟨⟨Z653,(R (R Z4708 u51 51) u127 127),(R Z7466 u116 116),Z653⟩,⟨(R u92 Z1639 92),Z5344,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2656,(R Z5772 u106 106),Z2656,Z2656⟩,⟨Z3716,(R Z6704 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R Z6861 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z4872,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R (R Z5547 u93 93) u106 106),Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z5978,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4380 u93 93) u102 102),Z7042,(R u71 Z318 71)⟩,⟨Z1125,(R Z5009 u102 102),Z1125,Z1125⟩,⟨(R u108 Z2219 108),(R Z5631 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3324,Z6184,Z3324,Z3324⟩⟩,⟨⟨(R u27 Z499 27),(R Z4562 u106 106),Z7232,(R u27 Z499 27)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5266 u102 102),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2425,(R Z5721 u102 102),Z2425,Z2425⟩,⟨Z3546,Z6450,Z3546,Z3546⟩⟩,⟨⟨(R Z701 u110 110),Z4745,Z7533,(R Z701 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5366 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2692 u20 20),(R (R Z5788 u106 106) u127 127),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3800,Z6732,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,Z6893,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z4902 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R Z5573 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6022 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4408 u93 93),Z7073,(R u7 Z342 7)⟩,⟨Z1196,Z5036,Z1196,Z1196⟩,⟨(R u108 Z2285 108),Z5650,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3372,Z6252,Z3372,Z3372⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4603 u51 51),(R Z7281 u116 116),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5287 u51 51),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z5738 u51 51) u102 102),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3593,Z6504,Z3593,Z3593⟩⟩,⟨⟨Z769,Z4791,Z7637,Z769⟩,⟨(R Z1761 u102 102),Z5384,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2803 126),Z5817,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3854,Z6757,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3935 u106 106),Z6799,(R u1 Z17 1)⟩,⟨(R Z807 u79 79),Z4834,(R Z7780 u116 116),(R Z807 u79 79)⟩,⟨Z1817,(R (R Z5511 u93 93) u106 106),Z1817,Z1817⟩,⟨Z2864,(R (R Z5856 u51 51) u127 127),Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4236 u51 51),Z6937,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u23 23),(R (R Z4969 u93 93) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5598 u102 102) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6078,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u102 102),(R Z7143 u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5206,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2342 u110 110),(R Z5670 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3439,Z6340,Z3439,Z3439⟩⟩,⟨⟨Z609,Z4681,Z7367,Z609⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5327 u93 93),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5760 u106 106) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3660,(R Z6622 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4011 u106 106),Z6831,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4856 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1857 104),(R (R Z5535 u93 93) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2920 104),(R Z5872 u127 127),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z285,Z4291,(R Z7007 u116 116),Z285⟩,⟨Z1103,Z4989,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z5614 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z6136,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z467,(R (R Z4535 u51 51) u102 102),Z7194,Z467⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5246 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R (R Z5708 u102 102) u106 106),Z2402,Z2402⟩,⟨Z3500,Z6398,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z659 46),(R Z4718 u127 127),(R Z7477 u116 116),(R u46 Z659 46)⟩,⟨Z1656,(R Z5352 u102 102),Z1656,Z1656⟩,⟨(R Z2660 u116 116),(R Z5776 u106 106),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3742,Z6713,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,Z6868,(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R Z4889 u51 51),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1919 u102 102),(R Z5556 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),Z5986,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4390 u93 93),Z7047,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5013 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2223 108),(R Z5638 u51 51),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3328,Z6200,Z3328,Z3328⟩⟩,⟨⟨Z523,(R Z4567 u106 106),Z7257,Z523⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5270 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2438,(R Z5725 u102 102),Z2438,Z2438⟩,⟨Z3563,Z6464,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4768,(R Z7564 u116 116),(R u7 Z707 7)⟩,⟨Z1712,(R Z5370 u102 102),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5802 u51 51),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3822,Z6741,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R Z6899 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z4926 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5578 u51 51) u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6032,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4418 u93 93) u127 127),Z7079,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5047 u51 51),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5654 u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3382,Z6272,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z576 108),(R Z4632 u51 51),Z7295,(R u108 Z576 108)⟩,⟨(R u126 Z1542 126),(R Z5297 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),(R (R Z5743 u51 51) u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6526 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z776,Z4797,Z7654,Z776⟩,⟨Z1765,(R Z5392 u51 51),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z5828 u51 51),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z6764,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,Z6806,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4839 u106 106),(R Z7801 u116 116),(R u1 Z814 1)⟩,⟨Z1828,(R Z5515 u93 93),Z1828,Z1828⟩,⟨(R Z2875 u127 127),Z5860,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4252 u127 127),Z6953,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,(R (R Z4974 u51 51) u93 93),Z1062,Z1062⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5602 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u126 Z3200 126),(R Z6096 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z436,Z4490,Z7155,Z436⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5227 u93 93),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5686 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6352,Z3446,Z3446⟩⟩,⟨⟨Z623,(R Z4696 u51 51),Z7428,Z623⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5332 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2607 u116 116),(R Z5764 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3668,(R Z6646 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,Z6849,(R u1 Z37 1)⟩,⟨Z873,(R Z4860 u106 106),Z873,Z873⟩,⟨Z1874,(R (R Z5539 u93 93) u102 102),Z1874,Z1874⟩,⟨(R u57 Z2940 57),Z5960,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4304,(R Z7020 u116 116),(R Z295 u102 102)⟩,⟨Z1112,Z4995,Z1112,Z1112⟩,⟨(R (R Z2160 u44 44) u58 58),Z5621,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3315 u127 127),(R Z6164 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z483,(R Z4546 u102 102),(R Z7200 u116 116),Z483⟩,⟨(R u92 Z1325 92),(R Z5257 u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2409,(R (R (R Z5712 u51 51) u102 102) u106 106),Z2409,Z2409⟩,⟨Z3506,Z6416,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z670 46),(R Z4732 u127 127),Z7503,(R u46 Z670 46)⟩,⟨(R u1 Z1672 1),Z5357,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R (R Z5780 u51 51) u106 106),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3756,Z6719,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u102 102),Z6884,(R u65 Z69 65)⟩,⟨Z907,(R Z4894 u51 51),Z907,Z907⟩,⟨Z1923,(R Z5562 u93 93),Z1923,Z1923⟩,⟨(R u121 Z2959 121),Z5998,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4397 u93 93),Z7054,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5017 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,(R Z5642 u127 127),Z2234,Z2234⟩,⟨Z3339,Z6224,Z3339,Z3339⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4579 u106 106),(R Z7263 u116 116),(R (R Z545 u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5274 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5730 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3569,Z6472,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4774 u106 106),Z7599,(R u7 Z716 7)⟩,⟨Z1726,(R Z5374 u106 106),Z1726,Z1726⟩,⟨Z2758,(R Z5808 u51 51),Z2758,Z2758⟩,⟨Z3827,Z6748,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4200 u93 93),Z6909,(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4940,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2019 71),(R Z5582 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6044,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4428 u102 102),Z7089,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1212,Z5051,Z1212,Z1212⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5658 u51 51) u102 102),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3388,Z6292,Z3388,Z3388⟩⟩,⟨⟨(R u92 Z580 92),(R Z4646 u127 127),Z7301,(R u92 Z580 92)⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z5747 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,Z6572,Z3617,Z3617⟩⟩,⟨⟨Z782,(R (R Z4815 u93 93) u102 102),Z7667,Z782⟩,⟨(R Z1789 u51 51),Z5397,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2828,(R Z5836 u127 127),Z2828,Z2828⟩,⟨Z3866,Z6770,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z6785,(R u1 Z6 1)⟩,⟨Z798,(R Z4823 u93 93),(R Z7703 u116 116),Z798⟩,⟨Z1799,(R Z5407 u127 127),Z1799,Z1799⟩,⟨(R (R Z2851 u23 23) u51 51),(R Z5845 u51 51),(R (R Z2851 u23 23) u51 51),(R (R Z2851 u23 23) u51 51)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4211 u102 102),Z6919,(R u84 Z183 84)⟩,⟨Z1023,Z4946,Z1023,Z1023⟩,⟨(R u104 Z2062 104),(R Z5587 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6056,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4444,Z7109,(R u1 Z396 1)⟩,⟨(R u84 Z1220 84),Z5196,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2302 46),(R Z5663 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3424,Z6308,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z587 108),(R Z4654 u51 51),Z7326,(R u108 Z587 108)⟩,⟨(R u27 Z1565 27),(R (R Z5306 u51 51) u127 127),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2548 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z6594 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4002,Z6815,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R Z4849 u102 102) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1845 104),(R (R Z5520 u93 93) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z5865 u51 51) u127 127),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z265,(R Z4272 u102 102),Z6976,Z265⟩,⟨(R Z1075 u93 93),(R Z4981 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2097 57),(R (R Z5607 u102 102) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z6110,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z452,(R (R Z4515 u102 102) u106 106),Z7176,Z452⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5234 u93 93) u127 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5699 u51 51),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,Z6368,Z3472,Z3472⟩⟩,⟨⟨(R Z650 u93 93),(R Z4704 u51 51),Z7461,(R Z650 u93 93)⟩,⟨Z1635,Z5340,Z1635,Z1635⟩,⟨Z2651,(R (R Z5769 u51 51) u106 106),Z2651,Z2651⟩,⟨Z3712,(R Z6668 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,Z6856,(R u1 Z42 1)⟩,⟨Z889,(R Z4866 u106 106),Z889,Z889⟩,⟨Z1888,(R (R Z5544 u93 93) u106 106),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5972,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4373 u93 93),Z7038,(R u7 Z306 7)⟩,⟨Z1121,(R Z5006 u102 102),Z1121,Z1121⟩,⟨(R Z2212 u44 44),Z5628,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z6176,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u106 106),(R Z4555 u106 106),Z7221,(R Z491 u106 106)⟩,⟨(R u27 Z1358 27),(R (R Z5263 u51 51) u102 102),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2418,(R Z5717 u102 102),Z2418,Z2418⟩,⟨Z3524,(R Z6442 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z692,(R Z4740 u102 102),(R Z7520 u116 116),Z692⟩,⟨(R u65 Z1695 65),(R (R Z5363 u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,(R (R Z5785 u106 106) u127 127),Z2683,Z2683⟩,⟨Z3783,Z6728,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,Z6889,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5570 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6008,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4405 u93 93),Z7062,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2275 108),Z5647,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3355,Z6240,Z3355,Z3355⟩⟩,⟨⟨Z557,Z4590,Z7275,Z557⟩,⟨Z1458,(R Z5284 u127 127),Z1458,Z1458⟩,⟨(R u108 Z2487 108),(R Z5735 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z6492,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),Z4787,(R Z7621 u116 116),(R u7 Z725 7)⟩,⟨Z1754,(R Z5379 u106 106),Z1754,Z1754⟩,⟨Z2770,Z5814,Z2770,Z2770⟩,⟨Z3835,Z6753,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R Z6791 u116 116),(R u1 Z14 1)⟩,⟨Z803,(R Z4827 u102 102),Z7773,Z803⟩,⟨Z1814,(R Z5416 u127 127),Z1814,Z1814⟩,⟨Z2857,(R Z5853 u51 51),Z2857,Z2857⟩⟩,⟨⟨Z194,Z4220,Z6925,Z194⟩,⟨(R Z1044 u23 23),(R Z4951 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u104 Z2075 104),Z5591,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6070,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4465 u127 127),(R Z7126 u116 116),(R u65 Z421 65)⟩,⟨Z1224,Z5200,Z1224,Z1224⟩,⟨Z2332,(R (R Z5667 u51 51) u106 106),Z2332,Z2332⟩,⟨Z3433,Z6324,Z3433,Z3433⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4668,Z7344,(R u108 (R u92 Z591 92) 108)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),Z5310,(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨Z2564,(R Z5757 u106 106),Z2564,Z2564⟩,⟨Z3651,Z6606,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4007 u102 102),Z6823,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4853 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1851 104),(R (R Z5531 u93 93) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2907 104),Z5869,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z270,(R Z4276 u106 106),(R Z6990 u116 116),Z270⟩,⟨Z1082,(R Z4986 u51 51),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z5611 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6120,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R Z4526 u102 102),Z7189,Z459⟩,⟨Z1288,Z5243,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5705,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3493,Z6392,Z3493,Z3493⟩⟩,⟨⟨Z654,Z4709,Z7468,Z654⟩,⟨Z1640,Z5346,Z1640,Z1640⟩,⟨Z2657,(R (R Z5773 u106 106) u127 127),Z2657,Z2657⟩,⟨Z3718,Z6708,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,Z6863,(R u65 Z62 65)⟩,⟨Z897,Z4873,Z897,Z897⟩,⟨Z1908,(R (R Z5548 u93 93) u106 106),Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z5980,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4383 u93 93) u106 106),Z7044,(R u71 Z319 71)⟩,⟨Z1126,(R Z5010 u102 102),Z1126,Z1126⟩,⟨(R u108 Z2220 108),Z5632,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,Z6186,Z3325,Z3325⟩⟩,⟨⟨(R u27 Z503 27),(R Z4564 u106 106),Z7235,(R u27 Z503 27)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5267 u102 102) u127 127),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2427,(R Z5722 u102 102),Z2427,Z2427⟩,⟨Z3547,Z6452,Z3547,Z3547⟩⟩,⟨⟨(R Z702 u110 110),(R Z4746 u51 51),(R Z7537 u116 116),(R Z702 u110 110)⟩,⟨(R u65 Z1703 65),(R Z5367 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z5790,Z2719,Z2719⟩,⟨Z3803,Z6733,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,Z6894,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u91 91),(R Z4903 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5574 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6024 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4409 u93 93),Z7074,(R u71 Z361 71)⟩,⟨Z1197,Z5040,Z1197,Z1197⟩,⟨(R u108 Z2286 108),(R Z5651 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3373,Z6260,Z3373,Z3373⟩⟩,⟨⟨Z573,(R Z4618 u127 127),Z7282,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),Z5289,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),(R Z5739 u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,Z6508,Z3594,Z3594⟩⟩,⟨⟨Z770,Z4793,(R Z7641 u116 116),Z770⟩,⟨(R Z1762 u106 106),Z5387,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2807 126),Z5819,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3858,Z6758,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3955 u51 51),Z6800,(R u1 Z18 1)⟩,⟨(R Z808 u79 79),Z4836,Z7784,(R Z808 u79 79)⟩,⟨Z1818,(R Z5512 u93 93),Z1818,Z1818⟩,⟨(R Z2872 u127 127),Z5857,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,Z6939,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,(R Z4971 u93 93),Z1050,Z1050⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5599 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u126 Z3195 126),Z6080,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4473 u106 106),Z7145,(R u65 Z428 65)⟩,⟨Z1228,(R Z5222 u93 93),Z1228,Z1228⟩,⟨(R Z2344 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3441,(R Z6342 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z615,Z4683,Z7405,Z615⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R Z5328 u93 93),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5761 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z6626,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u106 106),Z6832,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4857 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),(R (R Z5536 u93 93) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u104 Z2924 104),Z5954,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z287,Z4292,Z7010,Z287⟩,⟨Z1105,(R Z4990 u127 127),Z1105,Z1105⟩,⟨(R u46 Z2141 46),(R Z5615 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3304 126),Z6138,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z472,(R (R Z4536 u51 51) u102 102),Z7195,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5247 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2403,(R (R Z5709 u102 102) u106 106),Z2403,Z2403⟩,⟨Z3501,Z6400,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z661 46),(R Z4719 u127 127),Z7478,(R u46 Z661 46)⟩,⟨Z1659,(R Z5353 u106 106),Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z5777 u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,Z6714,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u93 93),Z6871,(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4891,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u102 102),(R Z5559 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2956 121),Z5988,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4392 u93 93),Z7050,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5014 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2224 108),Z5639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,Z6202,Z3333,Z3333⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4570 u51 51) u106 106),Z7258,(R (R Z540 u79 79) u91 91)⟩,⟨(R u92 Z1432 92),(R Z5271 u106 106),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2449 u79 79),(R Z5726 u102 102),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3564,Z6466,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R Z4770 u93 93),Z7572,(R u7 Z710 7)⟩,⟨Z1720,(R Z5371 u102 102),Z1720,Z1720⟩,⟨(R (R Z2741 u54 54) u61 61),Z5804,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3823,Z6742,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4120 u127 127),Z6900,Z141⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4927 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5579 u51 51) u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3030 57),Z6034,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4420 u93 93) u127 127),(R Z7080 u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5048 u51 51),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5655 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3384,Z6284,Z3384,Z3384⟩⟩,⟨⟨Z577,Z4633,Z7296,Z577⟩,⟨(R u126 Z1544 126),(R Z5298 u51 51),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2524 57),(R (R Z5744 u51 51) u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3614,Z6530,Z3614,Z3614⟩⟩,⟨⟨Z777,(R Z4798 u127 127),(R Z7658 u116 116),Z777⟩,⟨Z1770,Z5394,Z1770,Z1770⟩,⟨(R Z2821 u102 102),(R Z5829 u51 51),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3862,Z6766,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,Z6809,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4841,(R Z7815 u116 116),(R u1 Z817 1)⟩,⟨Z1834,(R (R Z5516 u51 51) u93 93),Z1834,Z1834⟩,⟨(R Z2876 u127 127),(R Z5861 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u93 93),(R Z6957 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),(R Z4975 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,(R (R Z5603 u51 51) u102 102),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6100,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,(R Z4494 u51 51),(R Z7156 u116 116),Z440⟩,⟨(R u57 Z1242 57),(R Z5229 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5693 u51 51),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3447,Z6354,Z3447,Z3447⟩⟩,⟨⟨Z625,(R Z4697 u51 51),Z7438,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5334 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z5765 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3670,(R Z6648 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,Z6850,(R u1 Z38 1)⟩,⟨Z882,(R Z4862 u106 106),Z882,Z882⟩,⟨Z1877,(R (R Z5540 u93 93) u102 102),Z1877,Z1877⟩,⟨(R u57 Z2941 57),Z5962,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4306,(R Z7025 u116 116),(R Z296 u102 102)⟩,⟨Z1114,(R Z4997 u51 51),Z1114,Z1114⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z3317,Z6168,Z3317,Z3317⟩⟩,⟨⟨Z487,(R Z4547 u102 102),Z7202,Z487⟩,⟨(R u92 Z1326 92),(R (R Z5258 u102 102) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2411,(R (R Z5713 u102 102) u106 106),Z2411,Z2411⟩,⟨Z3517,Z6418,Z3517,Z3517⟩⟩,⟨⟨Z679,Z4734,Z7506,Z679⟩,⟨(R u1 Z1677 1),(R Z5358 u51 51),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R (R Z5781 u51 51) u106 106),Z2665,Z2665⟩,⟨Z3757,Z6722,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u102 102),Z6885,(R u65 Z70 65)⟩,⟨Z908,(R Z4895 u51 51),Z908,Z908⟩,⟨Z1931,(R Z5563 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6000,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4399 u93 93),Z7056,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),(R Z5018 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,(R Z5643 u51 51),Z2235,Z2235⟩,⟨Z3341,(R Z6226 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z546,(R Z4582 u106 106),Z7265,Z546⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5275 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2454,(R (R Z5731 u102 102) u127 127),Z2454,Z2454⟩,⟨Z3570,Z6484,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z4780,(R Z7603 u116 116),(R u7 Z719 7)⟩,⟨Z1729,(R Z5375 u106 106),Z1729,Z1729⟩,⟨Z2761,(R Z5809 u51 51),Z2761,Z2761⟩,⟨Z3829,Z6749,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,Z4204,Z6911,Z163⟩,⟨(R u84 Z1008 84),(R Z4941 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R (R Z5583 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),Z6046,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4430 u106 106),Z7095,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1213 84),(R Z5053 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2295,(R Z5659 u102 102),Z2295,Z2295⟩,⟨Z3390,Z6296,Z3390,Z3390⟩⟩,⟨⟨(R u108 Z581 108),(R Z4648 u127 127),Z7308,(R u108 Z581 108)⟩,⟨(R u27 Z1554 27),(R Z5302 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2541 121),(R Z5748 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z6576,Z3619,Z3619⟩⟩,⟨⟨Z783,(R (R Z4816 u93 93) u106 106),Z7675,Z783⟩,⟨(R Z1790 u51 51),(R Z5398 u51 51),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2833,(R Z5837 u127 127),Z2833,Z2833⟩,⟨Z3868,Z6772,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z6786,(R u1 Z7 1)⟩,⟨Z799,(R Z4824 u93 93),(R Z7710 u116 116),Z799⟩,⟨Z1805,(R (R Z5411 u51 51) u127 127),Z1805,Z1805⟩,⟨Z2852,Z5847,Z2852,Z2852⟩⟩,⟨⟨(R u84 Z186 84),(R Z4212 u102 102),Z6920,(R u84 Z186 84)⟩,⟨Z1028,(R Z4947 u51 51),Z1028,Z1028⟩,⟨(R u104 Z2064 104),(R Z5588 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6058,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4452 u51 51),Z7112,(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),(R Z5197 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2304 46),(R Z5664 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3425,Z6314,Z3425,Z3425⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z4665,Z7332,(R u108 (R u92 Z588 92) 108)⟩,⟨(R u27 Z1566 27),Z5307,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2550 121),(R Z5753 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,(R Z6596 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4004,(R Z6816 u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4850 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1846 108),(R (R Z5521 u93 93) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5866 u51 51),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z267,(R Z4273 u106 106),(R Z6980 u116 116),Z267⟩,⟨Z1076,Z4983,Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z5608 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6114,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z453,(R (R Z4516 u102 102) u106 106),Z7179,Z453⟩,⟨(R u121 Z1270 121),(R Z5236 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5700 u51 51),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3488,Z6370,Z3488,Z3488⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4706 u51 51) u127 127),Z7462,(R (R Z651 u79 79) u93 93)⟩,⟨(R u92 Z1637 92),(R Z5341 u102 102),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2652,(R Z5770 u106 106),Z2652,Z2652⟩,⟨Z3713,Z6672,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,Z6857,(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R (R Z4867 u106 106) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,(R (R Z5545 u93 93) u106 106),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z5974,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4374 u93 93),Z7040,(R u7 Z315 7)⟩,⟨Z1123,(R (R Z5007 u51 51) u102 102),Z1123,Z1123⟩,⟨(R Z2213 u44 44),Z5629,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,Z6178,Z3322,Z3322⟩⟩,⟨⟨(R Z492 u106 106),(R Z4556 u106 106),Z7224,(R Z492 u106 106)⟩,⟨(R u27 Z1361 27),(R Z5264 u102 102),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2420,(R Z5719 u102 102),Z2420,Z2420⟩,⟨Z3528,(R Z6444 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z695,(R Z4741 u106 106),Z7531,Z695⟩,⟨(R u65 Z1698 65),(R Z5364 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2688 u20 20) u51 51),(R Z5786 u106 106),(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3793,(R Z6729 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,Z6890,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R Z4900 u127 127),(R (R (R Z940 u20 20) u23 23) u51 51),(R (R (R Z940 u20 20) u23 23) u51 51)⟩,⟨(R u7 Z1993 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6018,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4406 u93 93),Z7070,(R u7 Z339 7)⟩,⟨Z1177,(R Z5031 u51 51),Z1177,Z1177⟩,⟨(R u108 Z2276 108),Z5648,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3357,Z6244,Z3357,Z3357⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4601 u51 51),(R Z7276 u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨Z1461,Z5285,Z1461,Z1461⟩,⟨(R u104 Z2489 104),(R Z5736 u102 102),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3589,Z6500,Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4788 u102 102),Z7622,Z758⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5380 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2771,(R Z5815 u127 127),Z2771,Z2771⟩,⟨Z3837,Z6755,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,Z6797,(R u1 Z15 1)⟩,⟨(R Z805 u79 79),(R Z4828 u106 106),(R Z7774 u116 116),(R Z805 u79 79)⟩,⟨Z1815,(R Z5509 u93 93),Z1815,Z1815⟩,⟨Z2858,(R Z5854 u51 51),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4221,Z6926,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u23 23),(R Z4966 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u104 Z2076 104),(R Z5593 u51 51),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6074,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u127 127),Z7137,(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5202,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,(R Z5668 u106 106),Z2334,Z2334⟩,⟨Z3434,Z6326,Z3434,Z3434⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4673 u51 51),Z7347,(R u108 (R u92 Z592 92) 108)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5311 u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2576,(R Z5758 u106 106),Z2576,Z2576⟩,⟨Z3656,Z6618,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4009 u106 106),Z6826,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4854 u51 51) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1853 108),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u104 Z2912 104),(R Z5870 u127 127),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z271,Z4278,Z7001,Z271⟩,⟨Z1088,Z4987,Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R (R Z5612 u51 51) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6124,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z461,(R Z4528 u102 102),Z7191,Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5244,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2370 46),(R Z5706 u127 127),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3495,(R Z6394 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u46 Z656 46),Z4711,(R Z7472 u116 116),(R u46 Z656 46)⟩,⟨Z1642,Z5349,Z1642,Z1642⟩,⟨Z2658,(R (R Z5774 u51 51) u106 106),Z2658,Z2658⟩,⟨Z3719,(R Z6710 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u127 127),Z6866,(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R Z4878 u51 51),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1909,(R (R Z5549 u93 93) u106 106),Z1909,Z1909⟩,⟨(R u121 Z2953 121),Z5982,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4384 u93 93) u106 106),Z7045,(R u71 Z321 71)⟩,⟨Z1127,(R (R Z5011 u102 102) u127 127),Z1127,Z1127⟩,⟨(R u108 Z2221 108),Z5636,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z6188,Z3326,Z3326⟩⟩,⟨⟨(R u27 Z512 27),(R Z4565 u106 106),Z7239,(R u27 Z512 27)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5268 u106 106),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2428,(R Z5723 u102 102),Z2428,Z2428⟩,⟨Z3548,Z6460,Z3548,Z3548⟩⟩,⟨⟨(R Z703 u110 110),Z4749,Z7549,(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5368 u51 51) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,(R Z5791 u51 51),Z2732,Z2732⟩,⟨Z3806,Z6737,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,Z6895,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z4921,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5576 u93 93) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3019 57),Z6028,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4412 u93 93),Z7075,(R u71 Z362 71)⟩,⟨Z1198,(R Z5041 u127 127),Z1198,Z1198⟩,⟨(R u108 Z2287 108),(R Z5652 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3375,Z6264,Z3375,Z3375⟩⟩,⟨⟨Z574,Z4625,(R Z7290 u116 116),Z574⟩,⟨(R (R Z1472 u30 30) u61 61),Z5294,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),(R Z5741 u102 102),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3596,Z6512,Z3596,Z3596⟩⟩,⟨⟨Z773,(R Z4794 u51 51),Z7652,Z773⟩,⟨(R (R Z1763 u102 102) u106 106),Z5390,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2809 126),(R Z5822 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,Z6761,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,Z6803,(R u65 Z19 65)⟩,⟨(R Z809 u79 79),(R Z4837 u127 127),(R Z7785 u116 116),(R Z809 u79 79)⟩,⟨Z1821,(R Z5513 u93 93),Z1821,Z1821⟩,⟨(R Z2873 u127 127),Z5858,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,Z6940,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z4972 u93 93),Z1053,Z1053⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5600 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u126 Z3197 126),Z6092,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4474 u106 106),(R Z7150 u116 116),(R u65 Z430 65)⟩,⟨Z1232,(R (R Z5224 u93 93) u102 102),Z1232,Z1232⟩,⟨(R Z2345 u110 110),(R Z5679 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3443,(R Z6344 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z620,Z4686,Z7417,Z620⟩,⟨Z1606,(R (R Z5329 u93 93) u102 102),Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5762 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3665,Z6632,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4014,Z6833,Z35⟩,⟨Z859,(R (R Z4858 u102 102) u127 127),Z859,Z859⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z5537 u51 51) u93 93) u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2926 u116 116),Z5956,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z290,(R Z4294 u51 51),(R Z7014 u116 116),Z290⟩,⟨Z1107,(R Z4991 u102 102),Z1107,Z1107⟩,⟨(R u46 Z2143 46),(R (R Z5616 u106 106) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3305 126),Z6148,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z477,(R Z4540 u102 102),Z7196,Z477⟩,⟨(R u92 Z1316 92),(R Z5248 u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2404,(R (R Z5710 u102 102) u106 106),Z2404,Z2404⟩,⟨Z3503,Z6404,Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z4720 u127 127),(R Z7486 u116 116),Z663⟩,⟨(R u1 Z1663 1),Z5355,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R (R Z5778 u106 106) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3752,Z6715,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,Z6873,(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4892,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u102 102),(R Z5560 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2957 121),Z5994,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4393 u93 93),(R Z7051 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5015 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z5640,Z2226,Z2226⟩,⟨Z3335,Z6208,Z3335,Z3335⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4571 u51 51) u106 106),Z7259,(R Z541 u79 79)⟩,⟨(R u92 Z1433 92),(R (R Z5272 u51 51) u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5728 u102 102),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3566,Z6468,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),Z4772,Z7582,(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5372 u102 102) u127 127),Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5806 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3824,Z6745,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z152,Z4192,Z6901,Z152⟩,⟨(R u84 Z1002 84),(R Z4932 u51 51),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R (R (R Z5580 u51 51) u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6036,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4424,Z7083,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5049 u51 51),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5656 u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3385,(R Z6286 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u92 Z578 92),Z4636,Z7298,(R u92 Z578 92)⟩,⟨(R u126 Z1545 126),Z5299,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2525 57),(R (R Z5745 u51 51) u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3615,Z6532,Z3615,Z3615⟩⟩,⟨⟨Z779,(R Z4813 u93 93),Z7659,Z779⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨Z2825,(R (R Z5831 u51 51) u127 127),Z2825,Z2825⟩,⟨Z3863,Z6767,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,Z6810,(R u65 Z23 65)⟩,⟨(R u1 Z821 1),Z4843,(R Z7821 u116 116),(R u1 Z821 1)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5517 u93 93),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2877 u127 127),(R Z5862 u127 127),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z247,Z4266,Z6965,Z247⟩,⟨Z1072,(R Z4976 u93 93),Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R Z5604 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),Z6102,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z443,Z4506,Z7160,Z443⟩,⟨(R u57 Z1245 57),(R (R Z5230 u51 51) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5696,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3469,Z6356,Z3469,Z3469⟩⟩,⟨⟨Z632,(R Z4699 u51 51),Z7453,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5336 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),(R Z5766 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3703,Z6652,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,Z6853,(R u1 Z39 1)⟩,⟨Z884,(R (R Z4863 u51 51) u106 106),Z884,Z884⟩,⟨Z1879,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z5964,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4308,Z7026,(R Z297 u102 102)⟩,⟨Z1116,(R (R Z5002 u102 102) u106 106),Z1116,Z1116⟩,⟨Z2200,(R Z5624 u127 127),Z2200,Z2200⟩,⟨Z3318,Z6170,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u106 106),(R Z4548 u102 102),Z7204,(R Z488 u106 106)⟩,⟨(R u92 Z1328 92),(R Z5259 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2413,(R (R Z5714 u102 102) u106 106),Z2413,Z2413⟩,⟨Z3519,Z6424,Z3519,Z3519⟩⟩,⟨⟨Z680,(R Z4737 u93 93),(R Z7510 u116 116),Z680⟩,⟨(R u65 Z1689 65),Z5360,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R (R Z5782 u51 51) u106 106) u127 127),Z2677,Z2677⟩,⟨Z3763,Z6723,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4082 u106 106),Z6886,(R u65 Z71 65)⟩,⟨Z909,(R Z4896 u51 51),Z909,Z909⟩,⟨(R u46 Z1933 46),(R (R Z5565 u93 93) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2961 121),Z6002,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4400 u93 93),Z7057,Z334⟩,⟨(R u71 Z1171 71),(R Z5019 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2241,(R Z5644 u51 51),Z2241,Z2241⟩,⟨Z3351,(R Z6228 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z547,(R Z4583 u106 106),Z7269,Z547⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5276 u106 106) u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2458 46),(R Z5732 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R Z6486 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),Z4781,Z7606,(R u7 Z720 7)⟩,⟨Z1732,(R Z5376 u106 106),Z1732,Z1732⟩,⟨Z2766,(R (R Z5810 u51 51) u127 127),Z2766,Z2766⟩,⟨Z3830,Z6750,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4205,(R Z6915 u116 116),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4942 u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2022 71),(R Z5584 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z6048,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,(R Z4431 u106 106),Z7101,Z387⟩,⟨(R u84 Z1215 84),Z5054,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2296 46),(R Z5660 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3413,Z6298,Z3413,Z3413⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),Z4649,Z7309,(R u108 (R u92 Z582 92) 108)⟩,⟨Z1557,(R Z5303 u51 51),Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R (R Z5749 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6578,Z3620,Z3620⟩⟩,⟨⟨Z795,(R Z4818 u93 93),(R Z7676 u116 116),Z795⟩,⟨(R Z1791 u51 51),Z5400,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2839,(R Z5838 u51 51),Z2839,Z2839⟩,⟨Z3875,Z6773,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36801 ok36801)
