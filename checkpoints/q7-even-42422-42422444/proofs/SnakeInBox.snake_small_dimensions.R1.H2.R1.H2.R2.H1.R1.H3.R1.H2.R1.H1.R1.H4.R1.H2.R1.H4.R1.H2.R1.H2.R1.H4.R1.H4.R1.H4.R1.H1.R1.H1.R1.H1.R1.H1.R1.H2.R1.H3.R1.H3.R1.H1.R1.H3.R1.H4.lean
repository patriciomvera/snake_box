import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 1044957173300052048) (lf 57349)) (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 900825484362317888) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 7305631306099873546252) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 13691314252) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450159) (lf 1117015860944044072) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 1008926169741606998) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 7674728321559367811092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 981890280943468608) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 126458870415456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 5534689829625983565832) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 6494019610548032061466) (lf 3408153) (lf 3408153))) (node (node (lf 51129505521691) (lf 10469687324) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 7305676339897124077576) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 828759099599880230) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 136348502523915) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 16643981352) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1116998268757917760) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7674728317161321299980) (lf 16040943847) (lf 16040943847))) (node (node (lf 112710479126669) (lf 16643981323) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 112162400469046) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 9150639026026098540640) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 6493974572352735019030) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 1053952273028038728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510063) (lf 1116992771199516724) (lf 12953510063) (lf 12953510063)) (node (lf 15101321435) (lf 6051207670890045292552) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 1044949473094664218) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 7379517370382741323804) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 900819986804178998) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777123) (lf 7305793433487435923464) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 891813892698193962) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 327691) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1026920777309929512) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 9150503904843137646664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 8191029990041315360788) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 125351036878859) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 109964048269376) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728709) (lf 765696607303057434) (lf 1728709) (lf 1728709)) (node (lf 17249018049) (lf 7305676347593705472022) (lf 17249018049) (lf 17249018049))) (node (node (lf 100066162565254) (lf 126452897726550) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559217) (lf 109956934729780) (lf 12953559217) (lf 12953559217)) (node (lf 15101321377) (lf 7305604282303086018568) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 999900283084193824) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 8412580074508629049372) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 1116992771199778870) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 8781650052977196253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 126452897726504) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1035937872303685672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 7305649324896429572116) (lf 958517) (lf 958517))) (node (node (lf 3288473609) (lf 1053942377423388726) (lf 3288473609) (lf 3288473609)) (node (lf 12282388631) (lf 13690912844) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 127557308473424) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1044942875756363798) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 837755296490520604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 128649974693940) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7231862342004387381256) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 1044926384021225508) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910173) (lf 8486421093999130017820) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490512069) (lf 7527172404258653405242) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261412394) (lf 8781316788803793485836) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375473) (lf 130857454469230) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 426024) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8486403099391829803072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 1044926382410612748) (lf 893029) (lf 893029))) (node (node (lf 221195) (lf 1138774) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 12885426228) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1117018059967332438) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 1044943975133790228) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 1116998269764829248) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 6124985639985762959368) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 7674611231267590848538) (lf 3162395) (lf 3162395))) (node (node (lf 51129237020685) (lf 126454307012636) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 8412553067204515938358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 7305703361494888349704) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 891813892429758502) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 85771235524636) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 109955995041832) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 8634058116775067467840) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 8191264172823892541452) (lf 16040943791) (lf 16040943791))) (node (node (lf 918813498284261508) (lf 102263641554996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 127552476585992) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249001695) (lf 7674566193072293806102) (lf 17249001695) (lf 17249001695))) (node (node (lf 10537312403) (lf 112159246434380) (lf 10537312403) (lf 10537312403)) (node (lf 1581215) (lf 1008908577555300404) (lf 1581215) (lf 1581215)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 8412535038512355262492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 8633977046484216512566) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777095) (lf 1044942874816839688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 1044943976610185258) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 100064618266664) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 900822184887795752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1053952271081717832) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 7453178241490100633620) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 837769595577647158) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 123158187999296) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 101165808181280) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139))) (node (node (lf 2214780937) (lf 1026940568519524363) (lf 2214780937) (lf 2214780937)) (node (lf 17248559289) (lf 1035937872303685684) (lf 17248559289) (lf 17248559289)) (node (lf 17248821409) (lf 1044919785072312328) (lf 17248821409) (lf 17248821409)) (node (lf 3522869) (lf 7674728328156437577760) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 7527172387765978988572) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 9150566945342316298294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 5903624713299868942348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 936856486981271620) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 425995) (lf 1237127) (lf 1237127)) (node (lf 1053937981793255562) (lf 981896874993221672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449747535) (lf 8265123241897275113548) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7674593213570546450452) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 900822189384204346) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 128656551526476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 5903588682303826657288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 1044943975268007958) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 981870486713860124) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570617411) (lf 1035947767908483124) (lf 5570617411) (lf 5570617411)) (node (lf 8634112179769926238370) (lf 1044925282630533128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 1044931881579446308) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938193) (lf 1026906483659030556) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035271) (lf 9150485882748046737466) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407546245291) (lf 7305586270103599759372) (lf 131407546245291) (lf 131407546245291)) (node (lf 3482023) (lf 1044946177378304068) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 13422362664) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 8043699256020504772672) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 828759097855049740) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 14630469684) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 8486511200076538052698) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315186360) (lf 1044957169273520148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 981894678989979720) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 864791188308672564) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 828759098794573850) (lf 3326235) (lf 3326235))) (node (node (lf 10478164980977407000588) (lf 900805692213329948) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571876035) (lf 7379562420672666271798) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 1044931879700398088) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457357) (lf 127555698212902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 123151745187880) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8634085138372831739968) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449747505) (lf 5903633724897170210836) (lf 7449747505) (lf 7449747505))) (node (node (lf 647199) (lf 109960491499572) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 109963645616186) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 693631316683603980) (lf 1728595) (lf 1728595)) (node (lf 16577847519) (lf 7305649325995941199894) (lf 16577847519) (lf 16577847519))) (node (node (lf 5838659603) (lf 1008918473160097803) (lf 5838659603) (lf 5838659603)) (node (lf 1499311) (lf 900825483422728244) (lf 1499311) (lf 1499311)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 7305676353091263610912) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413179532) (lf 7527109337371195686940) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630151028807) (lf 8412634131997808754742) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1044943974328483848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 891813893100847152) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 900825483422728232) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 8412724213885960978504) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 6493974571253223391252) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 918834388602028086) (lf 1695919) (lf 1695919)) (node (lf 12416639155) (lf 112163608428616) (lf 12416639155) (lf 12416639155)) (node (lf 65426780905495) (lf 101166881923120) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935))) (node (node (lf 153933104447496) (lf 1035951068658057312) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115557171377) (lf 1008918473160097844) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 828750301493461000) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 8191246169420499304480) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 6493920523659648335884) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 936857586492899398) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2751537157) (lf 12214951990) (lf 2751537157) (lf 2751537157)) (node (lf 1433647) (lf 1117004865827602472) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 7674638249566820237332) (lf 2040055) (lf 2040055))) (node (node (lf 14026940557) (lf 1026922976333217803) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 15435874390) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 6493884492663606050824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 6272613645666841002010) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 1053928081825529884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 1035951066443415604) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426148) (lf 7231871349203642138632) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293509) (lf 127555698196516) (lf 3293509) (lf 3293509))) (node (node (lf 1008894837821505680) (lf 8412697168098940895260) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399365) (lf 8265123232001670463546) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424627) (lf 7674755370644922777670) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 15033172008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 9150503900445091135552) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 909828289194442764) (lf 7449960551) (lf 7449960551))) (node (node (lf 9887580933094851559428) (lf 15301640203) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105564995960976) (lf 15704342580) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 9150621008329054142554) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 7231817313704694988822) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 12013723795) (lf 12013723795)) (node (lf 12953542839) (lf 981884780365135924) (lf 12953542839) (lf 12953542839)) (node (lf 12913153249393756454942) (lf 1044916486537379848) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 936849887898239002) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638235) (lf 1008892084880834588) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840344261) (lf 8412580088802280210486) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7674737338654227218470) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 1008892087766876188) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 864791188308672552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8043699260418551283784) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317387923504) (lf 828744804740546580) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1187975) (lf 119855827861556) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 125356808634426) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 101165137092630) (lf 1728707) (lf 1728707)) (node (lf 140753999085790) (lf 7231871356900223533078) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 84023517546408279781031942) (lf 119855827861590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21475369008) (lf 1008911876090232884) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457250336) (lf 5903651732698609958920) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 1044931881311010848) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 8486340029205837201436) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1008906378532274230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1044946173351772168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 127555698294832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 5771689995) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508168) (lf 1026926274868150312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 936861435992506508) (lf 8486529204579442917448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 16577405111) (lf 125357748158536) (lf 16577405111) (lf 16577405111)) (node (lf 1843401) (lf 114361558327376) (lf 1843401) (lf 1843401)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1117021358502264843) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695665) (lf 119852807929908) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 7674566185375712411656) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 1044949473497317408) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 918820091662532636) (lf 6509830173) (lf 6509830173)) (node (lf 1477224663142154308) (lf 9150639002936354357302) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 127556906319946) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 12885426187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1008926169741606952) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 999900282278887444) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 900825487650652224) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 7453115184498247565320) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 1044923084815204378) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 1117018059967332404) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1044926382142177288) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 7674737337554715590692) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453062800) (lf 8412724189696705167388) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 9150593969139103825978) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458690218) (lf 1044919785340747788) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3424633) (lf 8781587036667273412678) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 8634103132980131954716) (lf 3422871587) (lf 3422871587)) (node (lf 8560226109437932765320) (lf 8043681241621995257920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893035) (lf 1044923083875680268) (lf 893035) (lf 893035))) (node (node (lf 109960827576454) (lf 13690830859) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 1117021358502264872) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1026943867054456918) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 7453376399873705295892) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1543675923) (lf 1026926277217255488) (lf 1543675923) (lf 1543675923)) (node (lf 12685107371) (lf 128657893703776) (lf 12685107371) (lf 12685107371)) (node (lf 6241869901) (lf 5682263782215928414216) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 828755800259641370) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 837769592020877366) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132933) (lf 1044928581165465608) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 7305703377987562766374) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 85771235426332) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 100059182432296) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 7453376395475658784780) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479093893) (lf 16644137080) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 12214517814) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 9150639028225121796196) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 828750302432985110) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 1053952271081603083) (lf 1220629) (lf 1220629)) (node (lf 12953510047) (lf 900822184887795764) (lf 12953510047) (lf 12953510047)) (node (lf 123710025195679) (lf 6124994647185017716744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 828752502127362080) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 7527091322972686172188) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369609413) (lf 8265042165009354391606) (lf 15369609413) (lf 15369609413)) (node (lf 128108608643271) (lf 7453367386077380771848) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 936849888971980842) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 1138728) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1035927976698888232) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1008916274136924232) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 1044917586854330388) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 126452897726516) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 112163071557696) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728661) (lf 909811795379175450) (lf 1728661) (lf 1728661)) (node (lf 17248821441) (lf 7453250300183650320406) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559201) (lf 981894675969933364) (lf 12953559201) (lf 12953559201)) (node (lf 123710025113761) (lf 7453178234893030866952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 127555698163744) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 8486367050803601473564) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 8265123229802647207990) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 1071984263790706696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 1044949474571059248) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 128652189450280) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1053952271081603112) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 981896874993303628) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 5435957257) (lf 5435957257)) (node (lf 12282290327) (lf 119860458373196) (lf 12282290327) (lf 12282290327)) (node (lf 52233044189259) (lf 5460866824533992112136) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 7453376400973216923670) (lf 3178765) (lf 3178765))) (node (node (lf 87421711769747) (lf 864776894657396764) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 136347495612468) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 7453250307880231714852) (lf 3473729) (lf 3473729))) (node (node (lf 123705863954589) (lf 8633995046589074866204) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288167125515646877738) (lf 5903633720499123699724) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408241) (lf 7674737355146901635140) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 8633977051981774651456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893005) (lf 828755799320117260) (lf 893005) (lf 893005))) (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 1433767) (lf 13422362676) (lf 1433767) (lf 1433767)) (node (lf 1712209) (lf 1053968763756265558) (lf 1712209) (lf 1712209)) (node (lf 17249018089) (lf 7674755343157132083220) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 12550824091) (lf 128658296356966) (lf 12550824091) (lf 12550824091)) (node (lf 6241755165) (lf 6493920521460625080328) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 8191120065332397817882) (lf 3195163) (lf 3195163))) (node (node (lf 10477894764999764770828) (lf 128653330300956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940559313576148996) (lf 8486340043499488362550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070778040516) (lf 7453277314084833198088) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342667) (lf 909828290939273254) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 819740903148535836) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 112155286732840) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1044946173620207628) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095555379338) (lf 102263909990452) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 127552476635144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105591) (lf 8191075027137100775446) (lf 2105591) (lf 2105591))) (node (node (lf 10537312389) (lf 981896874993221643) (lf 10537312389) (lf 10537312389)) (node (lf 1532087) (lf 1026922976333217844) (lf 1532087) (lf 1532087)) (node (lf 14967070879) (lf 7231799291609604079624) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7305658338692754096160) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413228692) (lf 8486322014807327686684) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8412634141899923931268) (lf 9150485880549023481910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 7453376393276635529224) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 8781541985277836836906) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 100064886702120) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 918836583665713192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1117002666804428872) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1044919785877618708) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 864791193073483830) (lf 1695879) (lf 1695879)) (node (lf 1396180759362289702) (lf 125357211287616) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 47834326425623) (lf 936836691678330912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907))) (node (node (lf 2214764553) (lf 1035947770123173978) (lf 2214764553) (lf 2214764553)) (node (lf 12953460897) (lf 1117002666804314164) (lf 12953460897) (lf 12953460897)) (node (lf 1153045214564843680) (lf 6051252706886319079432) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 8191237162221244547104) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 900805693153017884) (lf 1302683) (lf 1302683)) (node (lf 1035941177416278150) (lf 8412724203990356328502) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117020816129425608) (lf 6051198665889813790732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 999906881764573252) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1138740) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422538) (lf 1008918473160097832) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5302214727) (lf 8412697194487219961932) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 918836587625283642) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 136353133035596) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 6051162634893771505672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 7674755344256643710998) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 1008892084880736284) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 1053962166686400564) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 891813892295540772) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454621) (lf 1035913683047989276) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 130307900334283) (lf 7453160222693544607756) (lf 130307900334283) (lf 130307900334283)) (node (lf 3539313) (lf 8191291225207982391364) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 13690830888) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 7453277316283856453644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 15033171979) (lf 1400971) (lf 1400971)) (node (lf 3288719401) (lf 15033172020) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 8634085152666482901082) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 5903651740395191353366) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 981894679258415176) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 900819985864507444) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001999) (lf 7453151213295266594824) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 882806692369694746) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875768844) (lf 918820090991247388) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13758931139) (lf 7527136373262611120182) (lf 13758931139) (lf 13758931139)) (node (lf 1062977070777794724) (lf 882806691161735176) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490125) (lf 1071957877524906022) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 125351036878888) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 9150593972437638709312) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315529777) (lf 6051207677487115059220) (lf 7315529777) (lf 7315529777))) (node (node (lf 647215) (lf 112159246352436) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 112162668904506) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 936830094205911060) (lf 6107619411) (lf 6107619411)) (node (lf 2023663) (lf 7674584207470803320854) (lf 2023663) (lf 2023663))) (node (node (lf 3691241495) (lf 1008918476045942860) (lf 3691241495) (lf 3691241495)) (node (lf 1499295) (lf 918839882200645684) (lf 1499295) (lf 1499295)) (node (lf 1585320401457348688) (lf 8191029983444245594120) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 7453250305681208459296) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 8043618171436002656284) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 8486421108292781178934) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 909828291610361904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 109955994943499) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 918839882200645672) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 8486511190180933402696) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 100064618528822) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 13422477384) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 127555160940592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251))) (node (node (lf 153933775552520) (lf 1117018060974129252) (lf 153933775552520) (lf 153933775552520)) (node (lf 106115557171361) (lf 1026932871938015284) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778806339) (lf 7231844327605877866504) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 1044943975939096608) (lf 3359035) (lf 3359035))) (node (node (lf 1826975) (lf 8486403079600620503068) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080077512) (lf 828743704692031500) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359083) (lf 999907981276201030) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899020805) (lf 12483354682) (lf 4899020805) (lf 4899020805)) (node (lf 3288719403) (lf 119852807929896) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 891813891221798932) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 1035930177937129530) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 16643981398) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 828739306377019400) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 1116978477548240924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 1053965465221333044) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 7305658325498614562824) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 7305793448880598712356) (lf 3342661) (lf 3342661))) (node (node (lf 1008911880453079196) (lf 8486484144393913319452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035269) (lf 8412697184591615311930) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 8191264204709729747014) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15301640232) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 981890277923536960) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 936849886958714892) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886352046) (lf 16643981364) (lf 12886352046) (lf 12886352046)) (node (lf 123709085573321) (lf 9150639022727563657306) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007709) (lf 7453178242589612261398) (lf 1007709) (lf 1007709))) (node (node (lf 14161207443) (lf 1026930672914726923) (lf 14161207443) (lf 14161207443)) (node (lf 12953542831) (lf 1008906378532012084) (lf 12953542831) (lf 12953542831)) (node (lf 12913153249393488019486) (lf 8781316786604770230280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 999900282681540634) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1026906483658752028) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 8633941017687197483062) (lf 112713432342661) (lf 112713432342661)) (node (lf 65427854647335) (lf 999900281473581064) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 1044943976341749798) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 1053928081825431563) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 100061329932328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007733) (lf 7231799298206673846292) (lf 1007733) (lf 1007733))) (node (node (lf 1302673) (lf 119856096297012) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 936831193717538838) (lf 1728659) (lf 1728659)) (node (lf 2105593) (lf 7305658333195195957270) (lf 2105593) (lf 2105593))) (node (node (lf 819742003734659206) (lf 123154362794070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475368992) (lf 1035933474257109044) (lf 21475368992) (lf 21475368992)) (node (lf 1585320401323032608) (lf 6272586614173472079880) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211569) (lf 882806692772347936) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1026920777310191670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 8191291192222633558024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7231862348606289805445) (lf 9328836648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333091880732491784) (lf 918844280247222312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062963875027697804) (lf 8634103157169387765832) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 135255098540210) (lf 8191075026037589147668) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 1026920779659116598) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 126457259802696) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 122058139721822) (lf 2040033) (lf 2040033)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 10469310492) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197695649) (lf 123151745466420) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 8191075019440519381000) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 8043699236229295472668) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477220814650114056) (lf 7379562422871689527354) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 58830516477995) (lf 7674512144379207122956) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539307) (lf 999913478834339920) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79174032212100) (lf 13422878792) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1035947767908483112) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 8634103159368411021388) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 127555698065428) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 900825487919087680) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 128657491050586) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489179290) (lf 7674476113383164837896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 7453223280784909303834) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1117019159478976564) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 6494019600652427411464) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 1044943976207532068) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 8634103149472806371386) (lf 15638077641) (lf 15638077641)) (node (lf 1071986469458493610) (lf 8781343810401557757964) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3449251) (lf 1044957172628963398) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 9150611967044938924060) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 6272631652368769122316) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 1106006) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 12214255668) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1117015860944044118) (lf 14966972615) (lf 14966972615)) (node (lf 25233924212) (lf 7674737328758622568468) (lf 25233924212) (lf 25233924212))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 12685107355) (lf 136354475212896) (lf 12685107355) (lf 12685107355)) (node (lf 6241869853) (lf 5903624711100845686792) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 7305676349792728727578) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 8043618185729653817398) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 828759097586614280) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 1044931881713664038) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 11074289796) (lf 102258474123304) (lf 11074289796) (lf 11074289796)) (node (lf 8634004080183119200394) (lf 8412697187890150195264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 7674737324360576057356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 702640716170477700) (lf 100064618266676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 666607519493423112) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 7231844335302459260950) (lf 1941693) (lf 1941693))) (node (node (lf 29139004465171) (lf 1117002667811340360) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581239) (lf 102260353220660) (lf 1581239) (lf 1581239)) (node (lf 15101321423) (lf 6272568599774962565128) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 7305649331493499338784) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 8043600157037493141532) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 8412616117599299239990) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643239) (lf 7674728314962298044424) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 127555698245674) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 9060122664) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 1026930672914841672) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 828747003763834900) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 136348502523956) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 12885606464) (lf 1499191) (lf 1499191)) (node (lf 1613973) (lf 936833393143447578) (lf 1613973) (lf 1613973)) (node (lf 3162371) (lf 7674611229068567592982) (lf 3162371) (lf 3162371))) (node (node (lf 2214780949) (lf 1008926169741606923) (lf 2214780949) (lf 2214780949)) (node (lf 12953526449) (lf 1008916274136809524) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 7674539163777948139528) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 1071957877122252832) (lf 3473717) (lf 3473717))) (node (node (lf 1319071) (lf 8633941003393546321948) (lf 1319071) (lf 1319071)) (node (lf 927851487757353094) (lf 8412697182392592056374) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835916005) (lf 5534689831825006821388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 891820490707484740) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 136348502523944) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1117002666804314152) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1053954470104973388) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 864793392096739386) (lf 3288604689) (lf 3288604689)) (node (lf 16577388711) (lf 123158993305676) (lf 16577388711) (lf 16577388711)) (node (lf 52232909840411) (lf 5534653800828964536328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7674737329858134196246) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 900805692213231644) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 1008926169741606964) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 7674584199774221926408) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 828759099465662500) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454623) (lf 9150503880653881835548) (lf 123708011454623) (lf 123708011454623)) (node (lf 110514274869385) (lf 8412616119798322495546) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245347) (lf 6272568601973985820684) (lf 131407546245347) (lf 131407546245347)) (node (lf 3441009) (lf 8191246189211708604484) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 12482723880) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 9150485886046581620800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645))) (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1117019159478976598) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018041) (lf 8191291198819703324692) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422773267) (lf 918844284475113544) (lf 3422773267) (lf 3422773267)) (node (lf 12550758555) (lf 136354877866086) (lf 12550758555) (lf 12550758555)) (node (lf 12839366271999406604316) (lf 828743704423596040) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3244315) (lf 1044928582373425178) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 136349911810076) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 112713432342723) (lf 8633913996089433210934) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070778040484) (lf 7674638242969750470664) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391821) (lf 936849888703545382) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 5771788328) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 8412724209487914467392) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 1071984264059142156) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095354028164) (lf 105562176487476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 666609718516678668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105583) (lf 1044923084546768918) (lf 2105583) (lf 2105583))) (node (node (lf 85771907383428) (lf 981896878281670732) (lf 85771907383428) (lf 85771907383428)) (node (lf 1532079) (lf 1035930175722176564) (lf 1532079) (lf 1532079)) (node (lf 1008928926708908190) (lf 7305586267904576503816) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375401) (lf 8191102054232423186464) (lf 3375401) (lf 3375401))) (node (node (lf 846764701413228684) (lf 9150404801462079504412) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 7674737322161552801800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 7674755355251759988778) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 105562176487464) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 102260353220648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 8265123239698251857992) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395718072385586) (lf 6051252713483388846100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 900819990092513334) (lf 1433759) (lf 1433759)) (node (lf 1396180759362289686) (lf 128655746220096) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 65427317907527) (lf 909820591472197674) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489326342152) (lf 1053962166686400523) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 17248559281) (lf 112155958018100) (lf 17248559281) (lf 17248559281)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 1044942876427452448) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 8486511180285328752694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 6124985642184786214924) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 127556503666756) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (node (lf 1053944578863022218) (lf 1035940071326973992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 828759098391920660) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 102263641784378) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 14630469718) (lf 12886417590) (lf 12886417590)) (node (lf 104576584816600607743361050) (lf 6124949611188743929864) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 1044949472826228758) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 1026906483658653724) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1117012562409111604) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 6494001586253917896712) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 936849888569327652) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454609) (lf 1116978477548617756) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512009) (lf 8412634134196832010298) (lf 13490512009) (lf 13490512009)) (node (lf 130307900137643) (lf 7674521151578461880332) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359091) (lf 1044949475913236548) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 704552) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 8486421113790339317824) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307833233612) (lf 882806691430170636) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1663115) (lf 15033524320) (lf 1663115) (lf 1663115)) (node (lf 4362477609) (lf 15301640244) (lf 4362477609) (lf 4362477609)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 6272586621870053474326) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 1008916276754251848) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 918834384642424884) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 7674512142180183867400) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 891813891624452122) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 85767678754844) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 864791189785149494) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455)) (node (lf 3539277) (lf 7305793449980110340134) (lf 3539277) (lf 3539277)))) (node (node (node (lf 872488965) (lf 85771235803164) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 136347495333928) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132458688581) (lf 9150639008433912496192) (lf 51132458688581) (lf 51132458688581)) (node (lf 202317522370640) (lf 6124994653782087483412) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81605370723245044590002182) (lf 9060401204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 936830094608564244) (lf 5839151123) (lf 5839151123)) (node (lf 2023647) (lf 1044925283570057238) (lf 2023647) (lf 2023647))) (node (node (lf 5838725143) (lf 1026932871938015243) (lf 5838725143) (lf 5838725143)) (node (lf 864793395251757214) (lf 105558888153140) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1585320401457348640) (lf 1044917586049024008) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260715) (lf 828759099197227040) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 8264979100320919928860) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 9150503894947532996662) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 7674755336560062316552) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 936849889374634032) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 109960491499560) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 105558888153128) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 8634085142770878251080) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 7231844334202947633172) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 981884783385329718) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 119860189937736) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856248672278) (lf 108864000188486) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 153933775536136) (lf 1117018059967332363) (lf 153933775536136) (lf 153933775536136)) (node (lf 106115557105825) (lf 1035940071326974004) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7674755349754201849888) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 8633977032190565351452) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 127556637884486) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4899086345) (lf 12482723851) (lf 4899086345) (lf 4899086345)) (node (lf 3288719399) (lf 125351037157416) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8486511192379956658252) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 909828289731313684) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 123159932829786) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7453205266386399789082) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 10469408796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 1117015860944044084) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382180388) (lf 7674593206973476683784) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162439) (lf 7674728330355460833316) (lf 3162439) (lf 3162439))) (node (node (lf 8265006124671624773776) (lf 8634058096983858167836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638012101) (lf 8486484160886587736122) (lf 15638012101) (lf 15638012101)) (node (lf 129207851638955) (lf 7305604284502109274124) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 8191291226307494019142) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 102263641554955) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 15435874344) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416439491) (lf 1026926274868330560) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927727) (lf 127555697999884) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 15704342539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879694480) (lf 105565330604086) (lf 11879694480) (lf 11879694480)) (node (lf 123709085556937) (lf 9150612004428334268512) (lf 123709085556937) (lf 123709085556937)) (node (lf 893021) (lf 6051252714582900473878) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 1026930675532202056) (lf 12013756563) (lf 12013756563)) (node (lf 12953542815) (lf 1035927976698888244) (lf 12953542815) (lf 12953542815)) (node (lf 12913148743045081579550) (lf 5682272789415183171592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 1044942876024799258) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 1035913683047710748) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369576645) (lf 9150449851752004452406) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219142) (lf 127555697967112) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 1044949473899970598) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 1116978478555529244) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 981884780365135912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947084) (lf 8412634141893413404744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007735) (lf 7305586274501646270484) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 123154362794036) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 128655343566906) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 936831194120192022) (lf 14698569923) (lf 14698569923)) (node (lf 2105569) (lf 7674593214670058078230) (lf 2105569) (lf 2105569))) (node (node (lf 86871553228934) (lf 123154631229526) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926222913568) (lf 1116998268757737524) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321425) (lf 828747002958528520) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 7379562406379015110684) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1035927976699150390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 1044949471886704648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473761) (lf 7305793455477668479024) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 119855827861544) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 9150611991234194735176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991349) (lf 1044923084412551188) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 1026920777309929483) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 128656283091016) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 15570763899) (lf 2040009) (lf 2040009)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 85765396955164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 125351037157428) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 1044923083607244808) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7305658340891777351716) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 8265060165114212745244) (lf 6510092321) (lf 6510092321)) (node (lf 1477224663142154248) (lf 7527136375461634375738) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 109412288176133265261609034) (lf 8191020978444014092300) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 127557308973136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 13422362635) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1053962166686400552) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8634112166567665778764) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 918839886160166976) (lf 14027202705) (lf 14027202705)) (node (lf 1414197357163462698) (lf 136354072559706) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 120410617757850) (lf 8190984947447971807240) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 6272640667264605274138) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 109961632350236) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 1117021358502264884) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 828755799051681800) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 1044949473765752868) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 8634085118581622439964) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 9150639005135377612858) (lf 14027399305) (lf 14027399305)) (node (lf 1062978719843958954) (lf 6272613637970259607564) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3473785) (lf 8191291228506517274698) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 9150638988642703196188) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8412616123096857378880) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 828753600296828940) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 704523) (lf 106507) (lf 106507)) (node (lf 1433771) (lf 12482723892) (lf 1433771) (lf 1433771)) (node (lf 16040714439) (lf 1053967664244621398) (lf 16040714439) (lf 16040714439)) (node (lf 16712130793) (lf 8191246162823429537812) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 1053947873035026443) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 128658162139236) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 6051198663690790535176) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 7453250302382673575962) (lf 3522841) (lf 3522841))) (node (node (lf 51129505521685) (lf 125354795368476) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953832472922519257092) (lf 8264979114614571089974) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 7231916385199915925512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 882806693175001126) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 10470121500) (lf 1204363) (lf 1204363)) (node (lf 15302172834) (lf 105557411659816) (lf 15302172834) (lf 15302172834)) (node (lf 8634058124478226456714) (lf 8486484164185122619456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 1044943974596919308) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 100064886702132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 666607519896076296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17181802684) (lf 7305631311597431685142) (lf 17181802684) (lf 17181802684))) (node (node (lf 3557007381) (lf 1117002668079775816) (lf 3557007381) (lf 3557007381)) (node (lf 1581231) (lf 981886979388424244) (lf 1581231) (lf 1581231)) (node (lf 15101321375) (lf 6493929528659879837704) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 1044925284241145888) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 8264961085922410414108) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 8486403093894271664182) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 8191237149027105013768) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 7674737340853250474026) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 9328558120) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 864793387331960872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1035937872303800392) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 837769595309211702) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 14094467220) (lf 101165808132128) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 828759098526138390) (lf 3187075) (lf 3187075))) (node (node (lf 1543675913) (lf 1008926172627337306) (lf 1543675913) (lf 1543675913)) (node (lf 12953526433) (lf 1026930672914726964) (lf 12953526433) (lf 12953526433)) (node (lf 15101206689) (lf 8191047997842755108872) (lf 15101206689) (lf 15101206689)) (node (lf 3506485) (lf 7305793446681575456800) (lf 3506485) (lf 3506485))) (node (node (lf 14966595743) (lf 9150449837458353291292) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 8634058111277509328950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 5682263784414951669772) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 909834889216999492) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 1105972) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 112155958018088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 1117004865827684428) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7305658332095684329492) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 900822189115768890) (lf 5436088337) (lf 5436088337)) (node (lf 16577388695) (lf 125358016593996) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357961290) (lf 5682227753418909384712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 918820090991149084) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1026940568519524404) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 8191093033839028895752) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881))) (node (node (lf 106113677893777) (lf 981870486714236956) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027399367) (lf 8486403096093294919738) (lf 14027399367) (lf 14027399367)) (node (lf 131407546245323) (lf 7231799293808627335180) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457393) (lf 1044943978355015748) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 12885426216) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 918839882871832640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1044928581433901068) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 1958063) (lf 704564) (lf 1958063) (lf 1958063)) (node (lf 5436448841) (lf 1117021358502264918) (lf 5436448841) (lf 5436448841)) (node (lf 16712016057) (lf 1044949472692011028) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659219) (lf 109960223178824) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 136355146301546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8781415875692177211418) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875817996) (lf 864776894657495068) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490495683) (lf 9150422830154240180278) (lf 13490495683) (lf 13490495683)) (node (lf 1044961022799544484) (lf 8191147077034557440008) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440973) (lf 999900283486847014) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 837755301926486044) (lf 1597587) (lf 1597587)) (node (lf 15302172804) (lf 119852807651368) (lf 15302172804) (lf 15302172804)) (node (lf 44535388921925) (lf 8486511185782886891584) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 5682272796012252938260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253969) (lf 109960223064116) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 666609718919331852) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105567) (lf 828752501456273430) (lf 2105567) (lf 2105567))) (node (node (lf 3691175955) (lf 1008918475777507404) (lf 3691175955) (lf 3691175955)) (node (lf 1532063) (lf 1116994970222805044) (lf 1532063) (lf 1532063)) (node (lf 1843297) (lf 7453160220494521352200) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 1044926383752790048) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 7379535384781250838556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47833655337027) (lf 8265060179407863906358) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 8191246156226359771144) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178845) (lf 882806693846089776) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000375941) (lf 105562444922920) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1053944574500093992) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 8412697192288196706376) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 6125039689778361270292) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 900819990360948790) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 136352327729216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 101166881873968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))) (node (node (lf 153933775552532) (lf 1117012563415990362) (lf 153933775552532) (lf 153933775552532)) (node (lf 17248559265) (lf 981896874993221684) (lf 17248559265) (lf 17248559265)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7674737335355692335136) (lf 3424567) (lf 3424567))) (node (node (lf 1302679) (lf 8265042150715703230492) (lf 1302679) (lf 1302679)) (node (lf 1646665) (lf 8634085132875273601078) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 6272559594774731063308) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359079) (lf 909835988728627270) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1053954470104891432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 8634058123372137234508) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7305703368091958116372) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 15033172054) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 6272523563778688778248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8781587010278994346006) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1035913683047612444) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1026943867054456884) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 828753600028393480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227973) (lf 999900283352629284) (lf 3227973) (lf 3227973))) (node (node (lf 864779649745649808) (lf 8265123215508996046876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128106595147913) (lf 1116994970223034426) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391859) (lf 1044957172494745668) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 14630469672) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 8633995066380284166208) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 891813890684928012) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 15435874356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858317001) (lf 8634103167064992415834) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007675) (lf 828747003898052630) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1008916277022687304) (lf 10403111059) (lf 10403111059)) (node (lf 105565801365660) (lf 100061329932340) (lf 105565801365660) (lf 105565801365660)) (node (lf 105784551419033653416149022) (lf 8191020976244990836744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 909828290133966874) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 981870486713958428) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758963909) (lf 8043645207327418089526) (lf 13758963909) (lf 13758963909)) (node (lf 56631493189671) (lf 909828288926007304) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 7674728331454972461094) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 981870490002604060) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 837769590141796392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 918844280918343752) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522370608) (lf 6493929535256949604372) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1187979) (lf 9328836660) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 747680009770287126) (lf 1794259) (lf 1794259)) (node (lf 1958111) (lf 828753600967917590) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 1117004866834595916) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 981890277923356724) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 8781325793804024987656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 981884780365398070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 8191264170624869285896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 999900284157935664) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 9060401192) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1008911876090232872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062963875027697860) (lf 9150593976835685220424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859763) (lf 7305631310497920057364) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 12416639127) (lf 123158724870216) (lf 12416639127) (lf 12416639127)) (node (lf 12618104419007622332438) (lf 114361558278224) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 127555698081814) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1117004865827602484) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 7453205256490795139080) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 8191291205416773091360) (lf 3440955) (lf 3440955))) (node (node (lf 4362346525) (lf 9150485866255372320796) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 7305577262904345001996) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 936859785516154954) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899282953) (lf 12483387450) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 136347495612456) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8634085144969901506636) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 936849887495585812) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 1116994971229945914) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 125358956118106) (lf 16644571321) (lf 16644571321)) (node (lf 122060489244874) (lf 7305541231908302716936) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 7674566195271317061658) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 1053967664244621364) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132963) (lf 8191102041038283653128) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211591) (lf 1044942876695887908) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079184) (lf 9150566931048665137180) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 8634058113476532584506) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458690250) (lf 7453178237092054122508) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3408249) (lf 1044949476047454278) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 9060401163) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 15704342568) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314800843) (lf 1053947873035206720) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503516619794991923246) (lf 7305793435686459179020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797112474236461066) (lf 16644104312) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 105564995960976) (lf 109963377180726) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 9150621011627589025888) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711434936395595868) (lf 6125039690877872898070) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 1581243) (lf 1053942375476805684) (lf 1581243) (lf 1581243)) (node (lf 123710025195727) (lf 5903633718300100444168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 1044946174559731738) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 1116978477548339228) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 7527172402059630149686) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219110) (lf 1071957875511640072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 828759099868315690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 1105960) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 8633995070778330677320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 123154631229492) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 136351925076026) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 1071939182941552662) (lf 14698569875) (lf 14698569875)) (node (lf 2105537) (lf 1044926383081701398) (lf 2105537) (lf 2105537))) (node (node (lf 100065692762246) (lf 125351037157387) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559225) (lf 918844280247222324) (lf 12953559225) (lf 12953559225)) (node (lf 17248821471) (lf 7231817306008113594376) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 936849888300892192) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 864776896133988380) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 1053942375477067830) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 1044957168468213768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 7674728336952530599984) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 1026930672914726952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062963875027648652) (lf 9150620998433449492552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958565) (lf 828752501322055700) (lf 958565) (lf 958565))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 2214731785) (lf 2214731785)) (node (lf 12282388647) (lf 136352864600136) (lf 12282388647) (lf 12282388647)) (node (lf 16644833480) (lf 936859781019861066) (lf 16644833480) (lf 16644833480)) (node (lf 3227913) (lf 8191237156723686408214) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 819740897712603164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602263833815416992) (lf 126450683002932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772475619) (lf 828752500516749320) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 7674593222366639472676) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293649) (lf 8412634117704157593628) (lf 53330676293649) (lf 53330676293649)) (node (lf 1477224663142137864) (lf 8043645209526441345082) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 109412288176133265261609002) (lf 1044916486805815308) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 127558248497246) (lf 3309935) (lf 3309935)))) (node (node (node (lf 900799099506311300) (lf 13422911560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9150639015030982262860) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 7305793440084505690132) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7674638256168252833928) (lf 105562176667712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414197357163462682) (lf 125359358771296) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 999919527894007962) (lf 1044912088490803208) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 112160655638556) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 7379535399074901999670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681061) (lf 7231889363602151653384) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 828755801064947750) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 7527172407557188288576) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071985919098699946) (lf 828750301761896460) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506553) (lf 1044949476315889738) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p33951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26419b9140a1fb011c075903e8e1f022438743cd80da0f32387c1610e1e098239ac68f09bd1c3e39a870e8f171d6c3c5506180964182384c8030e1142b613a80db21fa42b28aac08701b600fc04c5153843e405a8a8c1c301a5406e049901aa29f019c025807e8deb12142e140b58dea02d2820c04b2081453607e914b88f6034a862d0c50139452614182a0a28f03c40d844cd899a132480e51458eea1b6a367c05f011a1b3c89547eb8fd61da43b3833ca2871c2c3bb514182f607ba89fd05d0b85431e86380b4a27b09e4856513b8a16407213ec0fd04f944e63bb8785900a1e1213ec09304fa034a213c095084d1bbe02f80b50dde200c36d8079000a42ba89bc0f903e110ae04a842aa26b0f5c24a5133817e034414e51318cde4072893d127085544be01a809ca257118c02f8367225544b602f912b87aa0ee2379c6f3016944a68628098a24f009406946f38de61b7c03c51258a8e12b237cc6f90169448e05d80cd053944862ec840e8d9b017c366511f8dde02d2857d0af0471447634782f08fdf202c3f7864ca1fb0264394d0fd0e51446e02a812ca18f431c11e5119819a0a8285cc015016a42e436451178f661cda85dc093217544560879110827f01a409f511381a212b2888c06903a204f2887c069021e443a3b7c7f30edd443e0e1813c8eff1d6c3bf510d868a0a82862d0c50169442e028910984120892378c6f10169430610390c0a20f1b7c37344e98a0212cc28884e8a20b1cbc3fe475590161d5239ac7dd0e69440e34782f6a2031e743ad86eca1ff1cdc87ec7b30dd543ee3fc87608d031a0487cc69f0fee202c40450f787461642397c7e90e5d43d6034810f027d1e9e40587a6a1e717142c650f1852a0ce23fcc7fb0ff11bde37b80b4a1df198415382bea1db0a9c15e50c381da430a3a9c65d054e0bfc3a988150fea1a02875c47d01a51c860758720a15702ec06090aaa1d301a40e782d702751cc64018730a0bf012c82f47258fe61c9236fc7f30dbd432603080b5219204e2873c8150ea5439607d854703ed1b9640286e4a03b193434f901d0fd9434e04580630402434c12f90e38e4643864028732a18f431c39250df83d60d7a86ec06321a5436e0da817f016a026c862c6ef10061b8a390c08f008e0292368c047009206ba367c77f016a1b4437c46c78e421ca436386cf0db61df486247798de602d2366c0b50dde1bcc36386cd0db61de4862d0c500f1436605a83b90de6435e3f98778a1ab1ca43d9877ca1a7080411c50d186ce133c1de50cf809640e2866c099052e1b94402873a80f7012403d50cb812a11dc06946fb8fe61bea864c6fb218f1fcc379473d8d9e1cf2862c0070771430e04781a121554306145806b05aa091285fc7dd0e1d42de85b8720a17b200c390470b900a1c2a85dc20904dd1dd64018774a173201437847898e1e1f743c44175812205d2393c10f02751bf637e87dd0e4d42de40186da845f024c11750b58d9e1ca23eac80b0fa942ce14090b181de0a72857c729016a1b3c37b422f850e09aa113c227003a08ba0bcc09102f142b6100823682f3045c0bc4739852e02d439c88030ddd42ae02780a48103019c04050a980d60a2c10382468fcf18dc36ac6d50fcd429e036836d0791429600f90a380620892403c8070d3d428607a829ca117122c22b4751812205e236cc6d90ea1084e845875284230844109865aa0f70c5483d509f8a12076429a509d8142117a84dc159031942663fb874190161d02369c7f90da61d8419c50978cd60ecc269508f8d3e14dc8478808a12b412c019509383ba0cea848c33b059a1d763ae874b902a1d2a847c80b0f7142360ed833a8e871d0c19d86d30ec1422e40a873ea1130afc826c69f209a1d0a843c13705991fc63f8864c8e0b047432d46d78dae1c12842c05504511e9640a87a48f3f20543cf50838e2e42063fd8742a0ff00b40178568a0fb02840f481aca0f7079c05081aca0f319bc09b84d4a0ef0a1c1335075850a09a2839c6130746115a838c387002a1dac40186c4a0df184420d8456a0db19fc29984af8ff21fec3dd44a5894a02fc257506b8d761a42834c20b04120c3a833c30f012608241438268a0cb08241335063890a410a830c06701ea01ea82fc06708020202813c375204d417604a847f06ea10aa82dc12d005a08aa82cc0bb017e14b282bc0bf019e07c21e2c06d078901f603380f300f91dee3bd87dd0df941561e390538b4616b432d5051818a032c019504f8d3e1f24826c7fb1019412e105820d0cb54126036847f0789411e03380fb07fa01f2822c48901a5410e0e3852ca08303cc81fc06700f540f6079903b80ce0fdc03e41f98172031c0fa41f383f202ec0f9503980ce0ffc03f50378a8640d623d84aca067019c07a807ea063019c1fc807ea05f03e414f502d81f240ae1ab82a0a05319c433b85caa04f025423f8422a04b1a7c19c880910161d7a811c3150d4d40862818695080e181c80fc4e70d3e1e9480ec815100d406e144826aa033083c13350178cba1a042b890158fee1f1e40587c6a0271a54281840709d9404624d84a301a51a0e32e86670d05403e08f8172a01b1974805c6690d05402625c84bb0065401e34b82ad05f9401610782850499400e28086950a2212cc273443b8c16141c21d467f8cba19fa1ecc3b307b1) (ReplayFast.packedGroup 6 0x7a40f180d2a44f1f4c3d74713a1ce1c4a912c7170e3a1fe4911c69f0c7a19fa180c807054e439c180522186221a9a90fc2a7060148761048268a42f02340439216a43702340459212a4331fe43eb5215a42a1c5a90bc4910879063e044808703b6063a90ac7f90cfd484e2a885e2a423120c31747198f221c623bec0630efa435c85a8779001608e2907c08f01da034a906c2b92417006c11252098d4a115a903c36d07c20f12902c053014d480e3728776a28b0ee48a28078a403071c07d914a8ef7018426787f30ef604e28ffc55f0bed47f60208810a3f711f431751f98392045c0b85031809a40c28fbc58707ea0eaa8fac111038206540b850ff84f2080487f51f381ba010421c809ca337183c8cd51f182e205d408f84f6a3df012c200807ea3db0a7406884a8a3d71b6c03c51e983860d2c0fb51e78a921a9a8f2c3fd0105478e0e7813ca3c303f414e515b8ace456a7fec4e10a593fce7f9846708e23fc27f9cffd08ca3fca2d9c5b30b6a196a8efc4b709f9446607c91188ad315a432d51dd8cf21ae28edc37906ee196a85bd0b704710d76140834523a50d561ae83550d4d0d3623c83c686830d041a686a6a3b31c9411b51d7838604f28eac0f52219474e07e82a0a3a30f8c1e351cf868a0a6e140829aa39b119c3c151cb80d2073c06951c980aa471e3ee91c5805a04b28e1c357205d47061a886a6a37f0b140a051bd8c2217f28ddc75d067146e631386b8a36f0a0414e51b5803640fa8d9c5590b1546c60e78281068a0b5c19a51af8a021b2a8a8c06922a146b606681eea3570d2c817c281205d46a62708160a34f074c19a51a585020a828d1c31d01a5453614081d3229941160e99044a3430d8c1db515f839e01a48af42e785ce0b8432d519f890a0f32822c28f2089467624283caa33715642fe5199839e42b28cbc485078946560a48d42a3270a9c17e51918872026a8c7c3f7010140e607b9038a31b11e41e2518b857a1d043af8338a3131a3c2e951878b2a17421a4c3490d4d46161b683c4a30700c41d551818f061be436d877f00f245fe00383b687171db41c5517d899e04e28bdc53d095941a68348224a2f3074c2965177a2d60cd28bac2f906691bae0708273011600d43755173809e02928b8d04b045945be36f8078a2db012c81f516b851e1ae28b4c3630771459e1a382eca2cb1e5c24a51638c221a9a89ac2d7225f073c0a0512d8b0e089a890c0f108a202a287fc09921fe097a88fc69f21b71d9c19d437186e60dc432d50d380a2115405450d1837a1e0a866c0f3218f012481f50c590121efc29950af84ea093c40ac0db007e20523c9c793101142b6087813ca0b70f3c26f50558d1e174240ac0872199204e04390ac9023021c862480f80c642ba406c063218d1d4e33487529017036486d480580da4152367c46b0d9d1b1e03286c69007038c89a47fb811a44823f9c46d21a11fc602a905a8fdb119489647e9810e44ba3efc27921a51f7602a822480f3017c03c45e18d2617822f1c6930bc5177e34985de8bbb1a4c2ee44eb8d2a13aa273c69509cd15ce32f857282bb02240ae423780c608da04ec0870139097e045825e82bf02240af4161811205821dcc0650771026604380988817023420543b780ca0eda1dec06507790eee03283ba8477018c11d423f80c608fa11cc063047108f6031823c8273018409c4409811a1022206c08d0819026e043809a813f021c04f443b892210ea160c66105810afe33082be8587198416142bd8cc20af2130c08b04c1103e046840e85fb1a5c17e44ed8d2a13b2180c69706010bfe34b82fe8d0b197434245758cbe15d22b7c65f0add15c632f857080f701a403d47d98ff61fc23d1c7fb0f451d3e3fd874e8e071fec38147c98ff61f223e0c80b0fd91e36405878c8e2b202c38a40158fe600523c1c803223d1b1640186c48ed3200c3c147678ed21d9a3acc7690eb11d263b487488e3b1da438e47078ed21c1a3dfc7c10f7d1eb63e087ac8f271f043c9471b8f821c6a3e9c7e90fb11f463f487d08f231fa43c847818fd21e023e5c7e90f95193640a864c8f9f20543e947b5902a1f3a3adc75b0f691e763ad879c8ee71d6c3b947b38f661f7a3d8c7dd0f611b2640286c88edb20143b6471f900a1c7a34fc8130d3d2026408869e8fdb202434f47af901e1a7a365c80d0d3d19363f6864c8a1b1ebc28640158d960052364c6c900291b163628014a27b018c89e50ed8cc243b2274c69509d141d60499074a0ef024c83b50638a82418a832c09320c940de07d90368847025421140ad811e02b2054c08f015109160358244884b02542124429812a10a2126c06b049909260358248848f01ac123424b80d6092a137c09304dd099e049826684d3024c134426b812609aa80cc093203109b6049826c878f01b41e3414380d2050a041c0670105029e04780a68157023c055413d80d204f203fc06700fd403e048900e82e702440b94171812205c20bbc09102ed0f2603683c8879701b41e5504986ea4122819c04b2065433e07b90cea07b013481e500580d640128b0c6bd0d4d457e14790eaa2bb184c353472780d21c9a8adc5650065456622884a8a2af0d6c35391418c2608a239bc1c3028301a40a0473381da029604780a4827701a40e1813a8dd7097c3998737100a1ecc39d86eb052e)) (q (ReplayFast.packedGroup 6 0x2e42568f9c9f8704dc4874f9d80ce005c011934d04564d1c6de806b00ee233448f82331f390a6606580b926aa12b406480b900d64d5c7ce825305323f0a9abc0671b794d5606380b903ee217c42681dd26763d629a9c0c901720a829a8c21f112d4d3603580671b7a3e741288f7ca69319c406480b900d601a4033906b269a0fec9a4534f80da01a40338ed11b2a052479e534d8196032405c806b00d2019c25693499da63e346cc9349064a2124129829d1f69212642b813710914d2e12982511ec94d2606380b903ee01a40338ed31b32052479f534780da01ac9a2c5570b7d4d0e1298fb0a6831fbc920533f802e008c115533d8a661e7c3db533b819602e42565339819202e414e53378802020a99ac01d04894cce13a880e8d8f1b1c11c5091837642423aec75d06754cc60e4813ca65f09ec11c516f892a45bc3cd5311808e4c428c7c04d231d4cb6231842f08120e1c3c3c76f0f0d0f1e24383c6a657157c2ff5329819e02fc0fb53278c46157c2dc532588964c8e1b7842289e313c43a853218422091298fc0a5263b0c4c353531b89ca058298cc1bb021604e298bc061037e1bda98ac37d0cb54c4e13c823ea62303ac03f530f875201542c8530d83ba4c2e9148684a61306749305307a602196a982c1ed0942152a981c1ad036204443a85301890617bc1be8424a5ff078c2a552fd8f5e1f4c2ee52fb80d6091c01480d2a5f31fdc97bc7c70add4bd633b86b8a5df183497752f380920202978c5510add4bbe1c2856ea5db1a940d681ab009e02a292dd25b0bed4bae20d845c90e3155c43844418f5e1e4422052e98a0e1e4c21d52e78c3215542ee52e58942028483e86a508b50e861c883a100654b8e02980ac90b7198442d52df89ba173a969cf7f1f1617647c950b78ce6223e36086909113048c16048778ce21a42413d0b700f115de43b857709b6209c4514577904e15dc45148718b8e162a41cc66d0aaa40722bbc577111120de24786349047153c32f901c8bcb025404884fa8aef20dc18a88230d82031406086710d224b6429686b9012a023c0138029012213740d786a725be130c26284590572196c2f285770c2920de06280c125b214b4438882325a6024497081371d2e223c41c8511106d223e0ac888ea5c304dc76a52df818a02dc25652dd8572196a96dd2850a694136334865d0d2e1a02805c6bf22b921ae7298e4502fe374a413c87110464b4c96c888f012221ac41381591d2e04dc444486b8cba023c0488315035e048c805886b1c5f1fdc49ec74121dd236695f82be919f180435348bb8c0620d245bc7cb0e8922ae1528127057d229e15282be912b023c04881ae905b0c5404780911059216e82690ec90971fdc3a090ec908f19a441ac65d0d01208e41182f2905f0254048852109f520b60f581ac9047208c435831525ae07ac360808f0122198496c86a7035e18040918877111e225434b90ef0a024132414c5510ae1208e9698829104620b409388a6905b006405b903f25b2049c4558847117605644168137116d20b60488d1d00ee13744584823803202dc81f882d10b6208a414c84b105a20bc41482ad057e1cfc3a5883511930ab4843485ba5b220dc06280c109ba136c41888350a5a20e403b81370a2234ca425c84b004e006409680c30052091405b903f25a6030404780911c5e04dc26d81f111924b6c42d48c983b224f2425c8c9114e212c15382bf0e8e1b5c46781d909b62362467c15500ee13744674e2f868e38ba96dce4f1a0a094c1a28e509c5f38bc6e2817f1c61421e3379086a5b3025404891dea5af023c04881aca5ab00640148224a5a703040138142a5a3168432d52cf8f5e4b3636a86348fcf1f9c3d752cb8f5e1f2c2b752c98d2e1f02963c669258d4afe3a492bea58f0b34962c67f0db22002961c4ad08b54b061539088a57f200433f52bd850a083c12352bb80a602a210bc215042e196a95cc6a3056a4ade32d8217061d4ad63d387b90a694ace10382468d8b018c0fe86c4a3a30db48e852b188de0d9c2cc83bca55f02342368782a55b036c0728ce8a557072c1868170a55303e4953c1c501a54a9622486a6a54703e4950c1c701a54a7e24383caa53b0714140834b06690ed608581bb00c21bc43bc90c90d921c941da823ea53718249335299a02a19fa94bd28301a602441875295886610bc6ea5293a1f24032948d2190bbd4a3e31b928d8daa1ff2945c5ff0c22108a944c0fb01da376a943c4e508114a163df8808a507024c14380d2a50318442fc527f85160912869c039007638cc8698e3aa4fb1b2436e527b8b0e08aa93cc6bd0d7149de2b092758cf6196a939c27303fe097a938c1c9022e050a92bc47f24ad49be0e5830d050e0cd2936c30d20ed49ae07780a8a4d342043b052678a9e15c2932c7b50f89498e36086a6a4c304440b8525f8e2a1ee292ec609100d496e1449064a4b303c4255525786ea0f1a92ac6610f5d494e3d786d50c71494607880a8a49f140429a524d8c0a486a925c4b7098d49260b681aea48f12dc1d184c68eaf1d5c84090eea48b15642fb5243883613da920c7b90a6548fe0b684f8a47b0a8c15f523b83ba14ea91cd233057d48de09584c6a46b15742ad8032831f14240c752338c8219fa918c4b709ed48be0b6922d896e13e2915c65109ed48a687d833a83c7) (ReplayFast.packedGroup 6 0x8c09684c50626099c6bf48b380ce13146d4436991664ce41b448b388ca03a41008279011601a40338021002e04b426286a71a5606749a68d3f058a0ed21b4c067098a361a17ed3990a7e081468180670042005c6cc8dbd0d1e4e9468180671b3236f434783cf1a0a4e642908d0300ce08146cc8dbd098a369434780691a620bf403380cb004a108c6da80b9002e10dc0548cfa85fb24dc49488b3026e199c468867f06561fdc49e88ea8593340c03680671b5a0b246898d0300ce01b46ca8db10d1e4e646d785411aaa039c0358d7300d234b402e937d116a20844a788c5026e12cc471832b11ee43bc153873f21ce1e7c84b88b908d20da410082fc917301b4033936e916b199c33f87f70fea1d043cf84d3096622e409b90ef11aa0cac47742c99a06019c0368d951b621a3c4a18d131a06019c0368d951b621a3c9cc8daf00d635cc0348d2d1a2e0b14164867f0fee1d0445a82f121de346e18f88ec9a2f019c03685411aaa039c0348d2d036e019c03680691a5a031c010937d0d6e207c4698db3065611a43a890c902163502689cd0300ce01b49cc85211b5d340e9cc806d00d2340c1eb83d31a263fd4772854102923d3a689c06d00d214f42a38ee702923d42685c0cb017211142544d03840a340c9cc4d09a57e43ba683c4a91a0b184c2e94d03898a01b40348d0307aa3f9476d85412705340e6818feb1dba15040a48f489a0714f42a38edf02923d2a653c3cf0ba5329632082be90bf1fdc3a088a6840b3294102806d00ce34449d5885e994b081403680671a223a1c0348e3d0a820dae0a48e56858f0f3c99d4205879e032c05c820507aa0b1c747917b1d210b1e10293ab079e0b1c99d83d307aa0dac740485f80ee217a1b5c36b270a398a1b5c06b1cd2094442f42c7840a0f5403482c70a7a15049aa8e58858f01a47468e410a8e4d82102c0671a2e0f3c9cb806700d634240348d011a1a032c02e85411a0a06dc29e8d151276254423283d101ce1a3c16383b309961344102836b06d2021c046808919c6344c68184f326490dae033806b1a12032405c8275221a342a1b4c1b70dee42d41b4420580ce34343478ca700d6342465281fd040a080c68387c50fea161c2b9867f12a50da609b823e84070814101864c858f019c653806b1a1201a46808ca500ba207c4a1801100ce1adc68d40118b3209ec3bc90d7077a00441b5836921920b2416393af8cfe19343fa53ad895a34529d5c52f27314ea6353831502594e9e1198864a74b4e7435353a38aa218142b853a18aae16329add35b1af14e7e41e81db12113e5e2e985d10aae1642097c27500ba1bdc85a812f046d388606380b900d63d247cb939103e20d5c0d0833702f63efc8578e20a73b04b49cdc31505ed4e661e793978532137a9cac54f0add4e4e2568e8e8b831d0416145bd8b82193c2de5391818e02e40fb538fa6764e2a9c6cecf02923cea9c5cfd127130f4c7e45387834e02929c2c587267d4e0e0a48f46a703160c3534ea780da01a475381471cad4dfe20d85f6a6fb01ac03680671ae609ec9b7c6b71b654d761a381f6a6b30d9c204534d862a0bc28a2c7f720d71d0415e4e2f843e43b2487ce2f0d09213606380b903ee235a14cc0c70172019c14c8849109a1a3c48781f720d60f541e88d93098a235a835c68f269d3e7643b8d948e871d0c877495180ce3462426c84d121d247e009800522892136424829900da01ac48f8671109a1adc2e048ff80d2019c69a486182923d4a426c0c7017207dc036884d11fe215c430935d07663d4a47fc0c7017207dc03b890503ba3e7447f8950920b019c6ae48ff80da019c835484d80da019c42688ff120a01dc835c3b31b613fee338906a9f870c4c9ac4f8387ae3b6a49dc06d12760f541eb8e7e927701b40338d1107a2343a46bc06900ce4dba424c32510921a3c14c88d7121e0f541eb806d00d23b447e28147098a39ca487c4dd10f5235e26e884911ae233449d890e91af212434782990926235a49dc1370d1e01a40338d2891af235c49d806900ce04dc694412f826604bc85c487787aa0f5c7e2484990a2137442448518cea0bac44748498d820a64034806710a221dc7e183d51a6a21240348fc307aa019c69a83d11b5201ac6bc8689002e008c7c19347045635a4262824f1a3236440a283571ab93e0e0338fc300d60f547c18d789f8701b40338db100da01a403b934d1dd1247e03680671ff624661ea8dbe90a323340348fc300d63afc4578069002e008c4288233123e19cc9a389190456087c75a518b854a462a9bdc7410ebe4dd614a833c9f07124c9ba4f5d80da01ac0338d731eba09547c15379916e0af29bbc363070d4dd646b823312a14dce4a088d30466215a9b7d36d26de3434034806726e30514694536f80d24db40338d50a6db4db40a4814b1c714db6729936b828e3a8a37ec23f0dfa04e29b4cd31028a34529b3c60f08494d960a38ed2a6c7031c05c81f7062a07c29b0c1470292396a9afc06900ce34cc6ad81451a2d4d7642f81dd109945068a086a6a6b7093c6c85141802e008c8a0535982da06aa9abc741057d245648a81dd11f14d560a4814b1c7d4d2684087ba9f3b24ec0ee88fe85334d24347806909ba0a641758f9d26aa2124776535589ba4cea9a6c2eb10913e769a4868f09ba0a6417586710196))) (q (q (ReplayFast.packedGroup 6 0x1b40118d0b1bce1bac10081fd1c2e35fc3ee8f789c2f0324036801700463ea47bd82690c1e08b26f3c06d1d0a3a246bfc68f1a0d342e40f803b07ae0d440078205079e032c06480b900da01a402e802327163b446858cb5037e12a47e78f3d085a1844229846d01be09a470b8fa110c309e440846eb903e0f5c1a883cf00da01a43758ee91fee32d443046eb903e0f5c1a882050a1e0f3c065806d00d2009434793391a0e3b947e08d7f037e038412986eb102e174c2ca93330c26183c23684251fe5341e06580b91a0d35fe350850f0a96137a65ac54726751bae06580c9018e02e40368025002e008c2e586130c1e12a4212862f04d202a47f88ff91f4e1bac712481f86a2003c10283cf00da01a47e28e7f1db606fc40f8fe301c6119c7f3868f196a35fc7a38e1f00da01ac7ca93391f7a094c13a8de7230e08e270fc06d00d63e5401181fd0fba3dca6f3c06d00d63e5413a805d0e4a1de404390c31c3d1bae2ec86ea9aff143c0ea86bd0a9532d60368fe719671a3c82d481f879e032c05c881f095925462ab858a903f003c1a8806d00d23b6c2a3938286d71ff43424351801e01b403483d307aa207c1b5938b06a23b3a1b5c07707aa0f4c102800f00d20dac6bf8edc86d7207c1e9800f00d2151c1b58e3b029239521b5c81f0a8a151c1b5807307a6003c1028db3085a11c41e780691dc23a943478d0500d201ac75c805d0042005c353812d19fa4ce40ce8de71d923a6404382751015207e1b583d507a6003c1e7806912a2207c65981490e6a3b82659c0c701724cec7108f491eea340c0fb835b228125461e7806d271d207e99d8e8086d70f3c00783d307aa032c05c806906d612a476e436b80ee35fc10243518292151c79d400f879e032c05c806906d6003c2628351103e0f547218e8f1c6e129a40fc067098a34621a8ce530d1e0f3c00784c5040a0dac23880cb017201ac034805d06a20f542548e3f1cd232d465981bf099e24a440f89430d0a01d430587fd00224b321a8c00f00ce13141b5820500d234042678929079e032c05c80670952123c68a400f898a003a11ac06900ce06e40df8d1e801f08141b58e531cc208d41a8800f12a23a3c71bc54702923972007c20506d6394c730823506a2133c1c0868f001e0f7c3c087fd1c671a144a1400f9ca608141b58e61046a0d4426781bf08e201ac99c8e331c6e11442258e691ce23a2c0468367001d38de6ed85471c6b05246e44e33885a0d440df868f267238cc2a380d7006a06fc1e7806b00ba174c2c38e3500ee052472783b11c9938d60a48e509c67398c7384351885a0f3c06480691c7e0b2422885470a8a371471886a7037238cc1a88e369c6701a40338d0101ae00d4721806b1c6a017400b802304a60ec493d8e32846b39841b583cf040a01a411a84cf267638fa11ace61040a0dac2388e53079e01ac0348e671cde4cec71f8e69037e3a346ed844b08aa3a2c1b38e831ce20234007c27504a6038402e877900e6435c09783bd001e08d48644e8d879e4cec2168e63267239c2741d35306b30d648e04e6381ae00d40358e6900ba005c0118253076249ec7314e6f819602e49c94e6780ce032c05c93ac9cc30e8c1b583d51ca6019c68c868f194d0dae729820500da3a342628e85092601b40338d111d1239bc34780691c7a06fc23380e300d6399c1e7805d06d63a443bc87250ba6161c730825103fa052411b8e57058a391e1a382f086d701b40338d1100d238f41b584e100da019c6888e891cde1a3c0348e3d037e119c07183cf0a1e031c05c805d1c8e1de437c87250eb6145c26f84c10a9213dc27c8e83254a3b9e1a98edf833207ba741c06d00ce344474480691c7a01ac7338025002e47dc03b81371cc207f411b4e47817201b400b8087011a02246eb8e831c8e065c22580a69cdf01ac0368e6704ea39bc1a293529d23032c0368087011a375c9928e829d1b0b1c262806d00ce151c0348d1106d638f2743c0c700421d4418981729ca73a1c1e780cb0172131474691251ca53a360348e3900ce05246864e8780da019c2628d0d1ce60f5473b451b8eb6146a6dbd099057d36ce26788849aff133c42b4d71819202e48154d6b8402203a6a0c27921b90b2606580b90591345e14882531eb9344e40881351109340e0108017034604b239dc71f0e750ec613a81fd076133f605c8017270d0ec6408809d07621b9c392823886a30d448e948eb849e4cca45cc021002e04b245ac0230fb90da6035806704ea09cc6b542fda57e229a164c44f095108169cc8205079e019c68182c90a7a151c2a28d9b1ab636fc03382fd2672363a17ec06900ce34cc0db80cb0172008400b80e5220612a42628da7275210b4033806b1aee09d40368daf00ba342c2298db719fa11ac8fe42c99a06081403382c905fa36ec1e884c51b4d0bf610293991a060b241e785410a7e0bf41e88067116a0da42628d92916b01ac03384c51ae10da61b488b5098a019c01080171b521a9c347939c916b02e40338017098a36a434785d30c2616140548d61007e33d21b4c06900ce0da42628da91a56354c0db80e70d1e22ce232806700ba22d46bf808b04f21e0c37188b30ba6032c05c8067004a005c30980a9084a33d46d18433013922d6064802304d222ce30785d286d322cc353868f06d203240338021002e) (ReplayFast.packedGroup 6 0x37404b846507aa122c0648023085a116c3088269010e0324035806700ba40b41b48d6d1b1e362c6bd8d0b037e0d9c679436980ba0da46894139879e009400b802302724e449b1835b06ae1a9c28b83ab085a455c8c480dd07aa01ac033805d1af236441d88d688a2f03741ea806b00ce01742c185891af236e46c88d6908660ec209cc3d5120a1a3c497848b20e614fa008c6ed10920f541e780110272145c1d1868d26c62414347853e8d1b1a9c346835b0a7f0f5465389048a2f0044497435b86b64e4209cc0cb004a005c22493670755004600786ed1092037401e808708ca0f5408180cb00d6019c02e80250a5e136c29f89051af232a46558541123206fc26789430022370c09c8423084a13842f985171b061ec413c80b48a7f003c376884909b6130406e803d07aa0f3c081806b00ce017429f93850a9215046a3842d089204e41ac84cf1b1e35dc1d88d669a8f009406580c70172005c1d584230b0613e477386a68a7f003c3768849004a032c1ea80671a8e108c6d0853f1b66356a6d0c48b1b0314842a54d4787aa019c0358d4d09b6037401e805d085a11241d183591a9e1bee99f83b11a950d661ac82f6876307f413a824f013a0ec4373813323b104e621680c70172019c2a48541254a0d4c0f7817b0332026c17886e7058a1bec98c8139037e351a6bfd2850a7524be2478493125d358e18190649a8715143534cef8112021c04580c900ce008c6a18ce719de358618482669a8702240468067002e33f492884471a8533ce67986f09aab0b149374d53867a14ec68ac7bf0ec92126007812311ae019c37683cf00d2212469483d5196a4d92424c00f0246235c37683cf018e02e40338147110a133c6cd854103ee212426f4d11819602e48ac4d038172005c05448b9888612a2376c6ed001e01a403688b9028e3b4245cc3cf1a22003c3768d031ae200dc03680691a2a4e1445c814700ea354c765481583fa09d440a8099066e1b9c3928237058a0bc26a9c06900da01ac75d93851d6207f413a868f018e02e40128017068e391c0f782c502f608dc39186e5013237a468385831a2f11541d54d15828e01b40348ee89a231bb40078d031a22051c03680691f063b92688c3cf1969343e7f383d71fed341e06380b9272207bc2a481a50d4d340e00786ed1a06048c7534d03801e052c3764cfd8172005c0cf80a499ef09ec13c8faa9173345c0368f5d04a23d9a376c06d00ce003c0348d951a5a22e43764cb3830a32ca67ac0b9002e0292679c08b04021b22659c0d9013522e645c893b868e4e4245cc4db117207ac17b48b9818e02e41a381ee916b1a9c1a982f691670e0492546ed828a35521a8c58b040b1954263400f879e032c05c8205095a0d44007806d00ce1bb46ca8d9307a23662376c00f06a21bb440f488180da019c6a98d5907a2355240fc06d00ce36c4409cda907a236f2376c20519651bae67d83d119e908161a8800f040a0324036806900ce017437586ed1026207c6d08d551a5a34442a381bf1b5a430c2338cf70082037421c902d1b1209d4408481f879e01a4033881f1a1e34ac6a981bf0a8e340c6d290c309b636a467a80dd116600fc6b085850ba5207e0338069103e151c6d98d1e90c3143c683481f87a211c429780c900ce017449d8de71ab206fc26790c319f640b46c6851b8a36021c13a80db0df1204e3768351001e01b40338d951b2635441e885471b311bb6375852f06a2003c10283cf00da019c0dc88131a1a36546c9847107a2366440f86ed19e633f468a46ed8dda032c05c806700ba008404380d900821be413c84a91afa10b404d817b02fe4aac69e481f80ce01b46ca80691a52133c238851a90271bac1a8800f040a0f3c064806d00ce0174011881f1b4234446d8868f1afe33dc0208861116a22e499c8d6302f60c4c9a68d8904ce0b1412788131b01218603680671b4235fc67b804101b206e40ea850f1102151443086a69103019c0368cf71b42152c6d686a10872117c4404d7f8d1e07542878cfd1a2a152c35088b51f2d34562a28e170d4d218606580c9017201b4033805d004612a42168611088a09a46d58d8108da218240fc3cf06a2081468a850f03aa1a842a58e17103e06e403480671c0234d467f80d91afd385e06580b908a612a2700c4db040a143c0ea8d15079e341a685c2751a15379e03480671a560f446984d1586a2081440f91609277019c49d8d149a0f1a84683854a9aff021c0078351040a133c26d84710dd6019c02e8ca9195636a41e88dbd0a8a1a9c3008943002235ce342928d0c69342e13c8d7a9a030f3c03480671a560f446988d350a8a1a3c685481f80d2019c6d98d011a6a22e4347939a8dd70d44102806d00d601a40338d731b66348a1a8c3cf00da01ac0348351103e0f5c3758f891d763e647cd87350a8e05247954d0b9a0e1a9a375c81f00760d443758d0b1afe151c2a28de71c0201a403681491da138062a2806d0042005c7008e890d4e04b426d939a9c03151403680691c02052471e4e018d1e008400b93a49bcf0324036805d0042005c0118e571e7a3d4c34788b50d4e3c94128812d19fa4ce40bd8313269a380479b8267058a204c7984d7f858e342e375881f07ae0d4400783cf00da3f447428ff7116a342a681cd0323cd342e3478f968dd7207c1eb8351079e)) (q (ReplayFast.packedGroup 6 0xa2c16a8485240e163c49dc207048924be30086930cc2489a494c9290c26220a494c8990c02220c308889d243615443eb87c91082246610f8570920b0754148835e91ff09fc12548eb805a006c11548b5840e0922440c6090add218690c867e90af195c2df48498ab2183c2c6481fa51617e240cc639251a1a1240ac0e10d8d204e24182890be618ba363c91f0d8d202e10093128f133f647f085d91f491cd6301860b0c1231ea394c3d51a1d1c7e33d85570b711bee07a82a089e3047c27846ed8b0e08a610482288dd70734930468d8a0a426a29fc65b06e2146e2b180328a2f0d942178408878f16a41e344f5841e41d222dc05904510ed608f84f50ea10ec6079933686d3477419a435b822e43a2164c6110aca10642fb42c792b625d410f89868473081c126423580a602920aec089021606ec85c413981ea4cda097c083010202fc00f83c4821318342b740d98cca153c97c867e80231664997400f80d2019c00888490dda0f3c06380b900d6009400b80d90212003c09c8d231a3e32d41ad939103e204bc19b835702f623fc69393851a421a9c85785831a2e339209cc069079e032c05c8025002e0f5409c84a7025e3aa477683ab06b64e0209cc3cf019602e425683d5027201a40978ea908aa0d6c3534139879e032c05c84ad07aa01a406380b900d604bc75e8ea91dda37b49c2939103e24ce4759833702f642bc766400f801e052c033801100d2036416382351a61042606c80110dda0f3c06580b902120e041e984ad1bcd042606c936300d2019c00886ed001e0f3c06580c9017201ac02e80230212348c68f81391a5608d469884a71a2210b42218ce51a5e00f40c2846b06ce32cc37187090ed2102420584e10baa3a1c68e8105036a202c0ae827905f209bc692423589262242084d36300d2048c1ea82c706d1036600888490dda003c1e7810901b20f4c11a85450a8e01a435382c902963a9211ac3d3006e14f42a383cf046a052c0578069018e01ac0108ea51d3e3ab47558d110d1e4ce49c281bd1bc63a8474e8e9304a60c140b8817b102908d61e980370a7a151c03483cf00d601740a58ea51d3e3ab47558d11267211c46f18ea1010e035c12982750de21b9438f93851d3a07f404c812704450366084853d0a8e01a4033801110921bb400783cf1a3e34cc11a82391a860ec467780d919c90ec6238806900ce005c688925119fa34ac21684471a3a0d8c697810502fa1394204878902bd036603480670022042437685470a7a34cc11a84711a3e003c01e80d9030a019c034806b1a46017499c8d2704ea44a211cc3cf0d4a0b246804139819201a40338023011602246928d611a390426008813900d2019c47f86ed025e04249c28d20821301a40088067027234c442486ed11fe1a3c00793391a4e03a4232806b1a46017402181fd049e219440b885704ea0ecc1d78667266608e433f87230fea1ffc364879f0dae04240a981b909a904e61e786ed002204bc0348849001e048c01b83d51dda04e41b4d3551d5104e6347806900d63af40128017270a1524759825103fa35c476680e104ea04e42c183ab0b9610b422a85951bda08e4394809c82730384034806b1d7a094406380b90d4e0d4c0f78d0702f620546f6412f80d2379c1e983d51db9004600781470022003c42486ed024605141d8812f00ce131c25b8139110215041da83d11b4e133c1b4893907a2032c05c8067004a005c49484231b4610cc27286eb1a7e065c05343b58a82032c0638067004a00846dd8da5099e24e41b48929084636d427284371a8a1bac0cb817286d3207c1e78d050a921a9c22f83531a0d04e609783cf0196019c012848b0a8e151429e8d5b2672133c6a78939027221843538e871a7213946ab8423088e0da467443b1a0b604be1e780670d1e204c24581388023003c0a2800f0dda00441d8800f028e0f3c424812f196a1a3c00883810dda019c1ef87810ffa0ed42a08dbb099e38ca1daccb5270a019c6b2806b1aea031c05c8025002e0d6c9b1939103e21a9c99c833702f6160c6c690af0756115467d43b1879e048c06580b900d6019c02e81471a9a3564688933919d2353c01e92ad06d2129c21683a30df50da6033806b1a9a0174297853d26be06fc23884cf0a3504be00883cf001e04bc0a3813886b313e4215413980ce36f465a8d5c825f05140074011801e0514008410383fa23aa008c6ed07aa0f3c424801112761cd4482401180221bb41ea83cf1092003c03381030a9204bc09c8cff19ea11540f58d0682731a3c9c281390b06174a09cc68f08ca031c05c806b00ce1a9c1ac835303de341c0cc8ced19d633c41788ce7008607f40748275058a20641da412f8a82152437683d5001e019c26d8d0319fe4e14097804319d504be1e78025002e13041d588490dda11941ea806b00ce4e142c18d470d4e13dc1ac83531d0e341c6738cf919da33ac678808903760d9c0fe824f01d204ba081c3d50172019c00b8ce90152019c1ea8ce908960f3c482868f0916116a008c6ed07aa122c1e7800f02062124033803d01ba004409c84db06d224146ab84330762116e83985d28763019c0358d4d079e017401280170756160c2c38d4b07623a0c6a7436989b60f3c01280170a9215041b483ab08b6160c45a445b87aa019c6dc89190866133c49443698a82) (q (ReplayFast.packedGroup 6 0x1c7633087170e3a420434f8645057d22de45b9266998714246614cc18a1233027bcc4b309cd325610f8a1898e331c4281850118f131c664a850718e13dd633d85630cb53dce10f8a209ecf013c07780a49ebb3d7464a850513fd3d76280850913ed3d3e5a8850316c93d2603b81549d9719543288eca9d073cc432985c305163a0a7a3c0a3074a117a79bc0951af200cc1b7845f0336131a798c30f050e09a2795cb670a022dba792cf25133214145b24f258a0214244cb4d0b8cba342a774cbcb0a022f12609cee71826140c6114ee78a02141c6084ed18e82339a765c2410b853b260919356994b19743659081098e048c6528e209d730e047444eb38246229a758c50713f533163208cc49d4f193c33190f70cfe086c67d4ea58aaa39a243ec38110f93a8675089e50a0e27fa750c50b0a1231e2639cc730a0e14244ef4e9f824648f274ec50b12d531ce639850b13f13a6674c8b510a16266274cc5070a12264a749c4b71d230164746c055098d3a2e15786750cb537b62808dec8da71b4c33f4e898c0a4a649784c8b8cca199c6454e879942323c8018c9a9d0b087c5074dbb9b7619fa741c2450b853a0612e830e9cff0a949d74e71a102339a734c3b31cd219fa737c7b50fe939a63fe87d10b39399e2a78665202d398e152866d0c99398645b82c29caf07746bf4e558cae419a6f1cde32019394e33886b89ca3199433f40ad80a202b2727c2a5057939361bd93149c8f0c449314e3f8c0a181c5734e3d8ca213e271bc2a51c6d38ee0ed911e9c6f086c15e4e33897e05bc27c4e2588ee1092710c6610d01387e30692da9c2f0abc93b4e0186ea11fc2124ded854a12cc80e4de7a09e15c26f1c2a52289370e34985510c0a4bf2389c713032136ee3fb87a7200536d623b84ac9b6719cc2e14dada1de0afc1528b889b570fec26f4da78a221a5496d4da599f619fa6d1c1290065368609b92c69b2310ac23b845e9b1f07644e04d8b8c1203626c1c02f085535ee34a8c9a9af30e9491b4d77822204b26bac65d0cbe2de26b8c1db092614ea492c00f1249248600789209acb0e5c6b24d6d9f2e164a6b3c65d0cc223126b2c12d098d358e33386809a2b345419e4d618f4e49026abc6091965353e01687509a9b048c15f4d4b892618d26a3c49f01a534e60128d389a8b075419d4d3f8c0a484a69cc0cb085534ce1be842a9a5f1af497a4d2b891618d2692c6bf0d71348e33b85570b85084e10991929a431a5c33092c09a3f19dc2e148618cca21843de4d1d873221c268bc0fb0959344e3df853a9a2345143424d0fa42a330a685c7c10d961fdc84092389a0317142ab8d009a0f153c30492ca92a317144a84d058d1e3542681c5511231340633985b899ff39f43188e7699fb3ed479a85311f6d33ee2e087f699f349a419e4cf5867a43ec33f47b78f4a1eda679c023019209ba678c0cd03ed12be25786848c671efc3b3853b0c660cf2677c3b30b3933b62e185bb0b920f12675c3990b2133a602c845e87370e6c22f485f90be4032672cdb720193336914900c998b420415f48af801e22ba661c1db031933060ed853b24be063265ac20f050a09ba0fac1c103e90c0634b8300996743e43424cb181c645ba655c03721a532a632e922492b301648fb47538d2e1d4a4aac0f3010525361b2932c8ef706fc3bd46cf81c61b3a48cc60912311ca62458728925703e48f4403f807e0272494c14b26d5248e0de931a923703748c8490785024aa23fdc46f0ff51fce03287f28ddb0164376451788c6145a41dc03d19651fa608b93308f7b180c97347ab81ae1fa23cac60f248913c60e684f08f270a1c6b14719850a40622f4c5010a0e24aa2f0c427084a12dc1b784c68a6f166436344eb82da13ea0c8c0890116487a0c7c485240d04264348109031e1c643c887950e3a1784044808d0a1e17a4275894d032220ec65487bd0a1e24a421686610c02022404384910a6e1ebc0ea890719624bb40788cc483230224043812703211e3e24885328e331784044808d0a1e17a4275894d1252180465545e9925218043c787aa831f1e4c34a888d10d204243c98719011a022c2798ccd031e0c342f44907925218040b685210bd2485c449479390d219843008793031f21a4300818f125121f609184c68f1f1e440c74719811202340458cc30bda3302084c86910fa042448d89290c02063c2f4c7911245063e90b8954821304240c78929085a1a8430088930922485c3c787f90bd1063e2f089290c0220ec48381091126485c38c818e923748bc48d89558212224a48dc5e1125210b435086010a5e124490b878f0f221fe44aa85e999ca1ae42f4891a92ab19844a686950f5d246e04680870116179c3138fad24b2383243ec86910fa224c3008929242e1e4448d493f8cc21a5c3d749238cc218043d7869710e9246e33086010f5e1a5c18f887490fb21a4084c5e112521804046808709b2136c491860f123621f42478385087a1e3c3fc87c9021218fc65a491b811a021c48d8955127e123c333843d19d219fa491c08d010e248c4ac848f087a1a14674c7f90f1d339e09182c299cb198c3388cb58cfe2282497c1eb0a95178630089290cc20234045892f0bc24b9c2f186171136191c35092f50a1e1a4c30087af20421e444468caba42e32a62908892994f171434885bb0b72) (ReplayFast.packedGroup 6 0x307c6088c1b1852124433781370d26407477585db1d89307e34a88070f4a13a42768c0f080e307a7e2cd0f0cc22f1c15281dd06761d7c3a08e4f057e086c2c785c50d1e18bc05f81f7010624a64948d50978f2f345e38fb78f823e863af90929f370c4c197832d07b2194418f865509620cac21a86611f423b7463886611a1e326c40387a50d96420415282bf057a048c10d85910b1e137c35085c70d7218bc05f81f70356055c7cd4fa186560c7c1ec84351f422e5a5cdc1ab035e03b40fb4b979a1e19847738b930cd236443404b939dce2e5c5c98b9517363eb62488d389f433e847d5c1dd19993e866878bcd178e33f27cdcb0f15fa404c2748c6699371a543498c9a9dbb2f245e08bb517b214448104d918d2a1a4c6144d39880e35ea67ece210cce2a8a5e3c6950d262f1a672c8012445330e34287f91a2219143654bcd8a0e14045d643d9863e196432a832b086a184c63290f70b161aec1ec4a459b2211721ecc2f10626419c0b281570436184c33084df18f60fec84e8457053607dc20283d919fa1a4c5e68d1d148a0a9415e87450e921f4c34f85010f7a3262522ca45052a2e725e6c6850fee1d043d38e4f261a2e5c2748b94886b0c4c5e68435096e48bc0b68529098e13f409184051d4e1094018837d1e620a8c32982bf0e8a1f4c58286bb0d6e329c58187bd160110d621a8cc3098e048c1958d0f0cc22c0c3498aa7054a0afc3a4869f19ca2bd241cc55b0aae414431744358972330c214832b0caa12c42618bcd1a1e2c145818aa7086a0a9434986610d3e20e43a482bd0436163c2e28b00886b10d4672c50315c9330e5e68c650d762c125e6c313179a12dc917816d098e14a427e832b02463a9c21280311e620a8c46c8bb98cce19a45dc4bcf86fe00ca5e6cbcf06562f346878ce4979b3a9c5e64bcf979a12c41958ea71a1e2f3c349866103a61adc18f852d154e11842428cc3258e19a469c81b70d0219fc60987f70fea20043a087ef0e961d9c15e855505960ce411880e51a46226c0814ea78d5e31925e6cbcd1a1e3a9c1958ce5979e1a4c26381231f42330c6728ae89d4f0cac32a84b1179a343c33e8661179e1a4c5538cc30cd219fc34087f709be1d043f782bd0aaa086c2c785c71922140c63a4dab900e1e948094bcf8cc231dc6498bcf0d2a140c9494d398cd2333460986809987198432082a515d21a025e6c67d0626184c5e684c71af2137c208c41120e611741fd819b198510463098ea7082243dc851842a979b184c33e86550b162f346d59072979b196418986130caa43dc8338091043612ec25c840520ba34e419583d90856180c23b84831e8e00cc1038d230d0a1fdc3ea8d110c920a942ee861917993a7e2488507218939561d18e3386de10926d1c2b50aba196a6bdc5111ac2400a6a6c60315f534763018b0e9a1f180c7d54b0b8962192c58544359786320463484c709ba12ec2528c4d027e123c09b8eeb086a3b72662c6550aba156c6d184c69987162c72a8592998316fc2dd8c8b890e0f1263ec2250b1d31ee3098d1c98cb184c98e4c3f82462362585cd4d098d2ba65e18503175d281e8258224924319a4710471d8f821d7c19e453f8c2e18da1eccc8b096e48bc27c8b0307b21c7429f8b0f0d76343c18292a48a7f12dc91784f90e3a0dbc1c08fa51c660254202853f15d2190c31e867f0fee1f1c3c6856f087631ea29fc3811f4a0e941cb892100660ad429f8b0701b22c2a29fc6770a7d1c767d28157098e048c4c585090e3a1c5e2848cc287b3322c58184b709f238cc202871707020e8c1b7839d0752343c2129051056a157432d86630cee2c3c33f87f70ffa1e343c0843b187e319463e849307b11c5e18f922f096e13e40ab84c7024633147d58ca11a1e281c38b8c3518fe12446604a079f42281a687c6711ca60c2c9834cc5896e131c091831f245e13e40ab8e330c263e6c4c58717186a3304245849308be31840278d648e2f131c091871715992ba67d2866125d22ba2650c5090a0e278a645cc8b19421014687836f0856120c7298cc51605343e6458ca11f4a19842028b03198a19c4729848315f610ac34a850106f60df436584c70cb6420474f4cc59f4a326c2808cc48f431d043d047a98f521e8c83c4ca199420e8c1b78428994310146508d7b084e343c2418e53198a3eae3058ae89af7184c7cd8b0e998b35ec3308cc49f4f1e8c3d44ca199423e9c2138fa98906394e35d8e529f4f184c7cdc9510d7619c435c832d2421322e5818c8b1f353e963048b069f43131c355c1231a15104626380bf082211dc22f804f263e0294094819b20a21aac95c4f9b95f63e6634a85010cc2355c5834f378cce3882753c3a3098e184c69c86570aba0df4798842b0222033c23b8f3702e5322e5818c8b0852343c1bd837d06de131c0918ea70c02342e685863d0c8a2362753cea70b21322e30983a3191610ac1bd837d098e16440918ea7843633ea645c3a30c2611dc22f8411017e34e404a8c8b098e048c0278ea7263e0294094819b257200ca645c3a30c2611dc22f84831a72417404a86510caa164410d80512012081c19585c3191619fc3fb8741057a0a945564f95a02e1fdc324906a9f0719049bc4e87824633ee67d86849a1f141c2808c6e998b201c3d28e86998707640c647178a12330c6878cc50e2d))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb46c887eb180e30945cc84930a020a946bf8ca503aa052c0a28123036206ac229931102d204fc69847eb8fd614045634b11a6f220a23f5cd910cc22b345638ac1153a154424982a5158a19bc28884b326811f2636590810f920af432485708f4713741958fad16221e8c2808a908f771fac31c47a395222a2c542849303ba14ec3dd87a30fc22a3a7f5c7070f852c465988b371622124c2808b351fcb19bc09b851109664cf426a4fe38d2a1a4c64b4d1383ba344a7e2c0f30361395e2498e569f5b3b14338816d096e48bc96c84fd1af2143c20b8299086a3e6a7d4d269057d1c063a087009f4f155433686190466167a7cdc3131e620c3c25b82169ddf14a420984fa9dd712042964ee7890639342154d47892e351a76ec16d23bd3b1609d83131d893b3615284b322613b1635d86150d4d1ea625985110f5213a21ecc66707b13a9e36a8762994f155c6534e69852a20626dbc11b027d35ee14a8ac09ac33e9c8014d39880a422a67ed28d0c71337e34a869318dd32ee14a8a1698e322fc60dc053035d1f86259851120f10e861d0858a8f6b1ed43f04b9595920a5450c4b7d890210925b9c50f0a652dae146824496c30a946524b4d8aae163a58fc1dd067924a65508607155922fe0d581af01da02a245ec55724e91e3e948867e8e4f184c00f80a3074e2912381c2a50cd20b2a2bec08f012a02dc06292c287b3155430c8e68829b02440148f3082770c4c381814d072a0e8c60d842907520e741ec86bb0ce20c7c353857d09823a2c2628da30cb61c9c49482b702762daa393c8bf117a2e52381cc11029910462488493167d053620886bb18ca0c4c26e84a51a1e0cac33883d90f1e12dc96c922f02da14a429584c71b46143c27e872702460a642028e01065a1adc0698d0101aa09345be8b4d0a0e124429987b90f761e343ea8703087610f404b81ad03aa241c58f814d026e2d843de8b5e829b05347728eef1d7a3b34129847307a609dc29b4b1f963e1ef458e4b4d969a2cfc58a8b55092604dc5b94b7d894a2d6c5a88b1b168a2dc409b848f16e70ecc772478f88220cac35d84dd18ca0f645be878f063e2dac6b08cfc96d730645b584a51a1e32ec2488cdf1a722dac5b985111af614cc20387bb0f4631c26b0c3d908221aec63284dd06562df43c78c1916d6129468784bb063e04fc2618c2b02ae32ec2488d391ac2337e5ac8b61166a101c66f8e569ac335845b9cb73166d358627485111ac134e658f8b191a722c5a65dcb4d167e2c54599849316e704dc65d8e568f1f12945b28b5b16a22dcc58d8b45080e04dc2478eeb0f1e33f609f8c7d8252131a5bec42716f712047d4478f897212ec214813f1dd5104618983d9082212dc917816d0a5214ac263850f09fa0cac393812b09be3a9c21280310ab63cc415186b716ea31f41fd85c70f1e2df45908b5716c62dec30c8491026e3bba3c7cc35198a141c33f87ff0f7e1e3a662cb4d1b422c525bacb5b16ea368458d441188220cac1ec8cc5183233f419583d9186a36da638cb61163e31c425990789b6f30645b58d0f106933165b58d0f198933f65be8b6d16ae3eb45b14cc59e9e2dd45dc883496d71a543498b6a986b19a43338b168823137c2088c650d7e0cac26f82f10c260f64258865509763a9c2c5813f07f6115c2028c3519fa331459092e116c5331666286670cfe1fdc3fa87a70f3e400c26a8137163133f667e8b6d0a222d8a67eccc50a224c3459b4cc5a61a2cd2638cb6b0a222d8261ac3d9152530ae1898b9b038a06aa60fc65d196530662838501169d0f661ec8c19183712dc917816d0a52395427e4c1987b20ea41ca83a30626306435d86710d4e160c2be84c10cb613146d182b7112a24a48288b952086394c06493470c5d30661ec8c11873a137a5e3c0b7018207dc96b4b95862610d401981691e6124a61898895036206ac95d8169017200ca21ac2b5056e00ca1ecc313086a0f6425b922f02da14a4263850f09fa048c2028ea7084a38040188f3105460c7c35b89291a02326c15f87450e8e1f4c3df8b95172f141c3c74b95982a1ef460b49298656326c6878db7125230d460c86931727141c65249298cfe19a43338b94907307dc0d643d987b2143c4948671053220e46d19179098e04ac09480c5090212148288cc506fd20e641c83131252137425283d9065610d42588655097212ec214813f03a60c7c29680bf098607dc5cd81b102ae0c3498880a900a2163c3478d0f0cc22e4c0ee936d1aa124a64948839183d24a641c83d90a1e0cac21a84b10976074c18f852d028602fc4948b970cc230d46159021183124a668786611252048c64d82a5178d24a668783131822306c17881f7036202a402381dd1251304668786610c8a0a945e68cfd1db920e675383d9886a0f642638123025204ac6088c710ce2394c18f8da3065a20e432d82a31a1e326c7738d91194b19848444c9b857e1d047d04c7198220f6460fc32b086a343c2638123183e306e33082bf18361d24840863d10021b2c638900d1799307e33086450c960a945e68ca51db9306e33082bf11b242046388c9b0d9530461ec8c650d76137c208c613098e04ac189841087b30cac21a83130962195425c84bb063e0f64214813f065a0cbc7cd8e5309ba130c5cd8157061a129468786611f8a2e4e5c982a51dce) (ReplayFast.packedGroup 6 0x93c7dc47a1865e0cb45ba86810a821e8a14fc13b06260a7c15bc61522c10a7e195831302760adc492867d05e21314261812b09b2053458387a120523b5c14f81951e8605240408d9c853f0cbc189907d065a1acc14f86811fc23ee43188fdc8f430cb43d04b07801e21ea492c13b09b6136449283130d7a1a9c30a8b65160d2efe2a885dc97670afc54d4b658d5e19645ad86530d7a0c4c196832f061641f45d992d7035a034c2928b6497671af48728541177e2ecc35c46af8cb20c4c44a86ae977f13140d084589767120c7d24b078276136c5d98313029a1af4353861509b224945838b75865a0cbc18981b1177e02842929296960f04ec18984d909b60cac35e86a70c2a0cb45d985d3044e0bc430081d50a823dc45838c8716ea131c1c08b0f0aa20cec97b875e96eb04ec189814d09b2136c492832f203a1af435386010ca2130435c8b75161d321e86d87da977f0cbc35e832d0d02152a5dccd5f1d5e05247914bb38276136426284c309b6174c113832f0626053435e86a70c2a0cac1788925065a1a043d086b50a9607540ca81a1061e116412e8405161e34fc3ed876706763dc4583ce8516791e8609d8313029a0cbc340901d0d7a2c1c32d81950f42152c2408d3296ef19ec2dd4b758c2e3b9c2ef87a11d012d9635384530a952d6e290923e9637186467748398f0a1e623e6cecf0d1e3b823d1c6bd0d72152c31581e28f431af43408459032e02842a5852501a51a06250849901a504ee340813b15fe1a0409d87a30f4214043e68c968f4304ec34087a3190e04ec3d086810f46328c3338b770f9a3f8c3f58e208f9b04ec3d086810f46328c5bb8bbf20391e8e195813b0fd604ec34088390f461f343498af71552140449048db8cba358a44bc1d5012e06c23d1c7cd0d261a0409d8313096e05b480e923f25b20cac27e82a30ca614a4766812310720afc3a48801112e329428388db0f4640345d848dba01a236a44bd2d90d0204ec71f88970f4520e6340813b15291f3609d86810f422c22357c7cd098d1a063578b0316362dd441c85510d5e1a04157865f154e2bd482d8aee96371a043578b7510720abc1518b1b0cd22d942a886930cbe19fc3fb87ef09662d6a5bac8390d5e1a0415782a30cb20c4c0b6923f09fa14a45dc8ecd0246236434082af0f421abc1518b7490731e8458286af8d5e1a0441c8bb3177e33146f6c50115f5331634086af10722ecc5df82af02761fac6c8905c977f0abc1518659062605b491f84fd09023b3409188d90cce19a45df4bb38d5e1e84587483995321abe18f86af1bda181434082af107240542808f3690731abc6f68681055e406454846af9bda15443028681055e0ad432b82a30cb20c4c0b6923f09fa14a42028ecd024633147c18507057e1d143a487d31002177472886170d5e1a9c41c8e011d0640345d94839862619640b6923f09fa14ac96c86530f46113405c88389f071a04189865902da48fc29484fd1d9a331409186050d260a8c6524cc58d020abc6f682a3186a3e0c2838cc525b2194c43387a29f0737b43028693106937b63d0902b0aa218143498681055e197c5578af30cde3e0c6f68afc9f071e84451889f0ca60a8c32c8313245e05b427e85290f463b34575812317253b3626381af08961782588c60516211a063408ecd160536ae34985031b5515c67c185709d9b3e6476686810c0a1544577866722a6286282dc4b30d2639fa28dc5610a353e6634087a116093b363408a929a9b0e4c2634681a0b61a046a68ecd02763e6282ec9211559416e3408d4d1d9a1814280832b1e6f1a5479b8921154540b675384e88d032a641958d4d0d023b3280cca8f150a1444259900d0fea1e7c83c4681986a181428086950d010dae1b585709a9b0cac80c8ecd203a353480ad02d0d36405432f8afb154a1544827c2a51cfe236425881231d72131a816d0151b22388280cd01d15213b3619587a1203240ac28086952026197c5878551155e3b34579502b8f422a6a810c1dd026e3a8a80cc7a1203205b457e50198f42406457e501d82da406618984b7245e1ad458350158cce19a45db50138c0a2c3a7cdd10109290dae3e5836a8fb31f643424e7f8cd239fa3f1c65f1aad1f6680a88288d03197c34047a382da12dc7cd84fd1af21f8a3d0c7a302761f6457f44d5857e1e8426a4fad80ee096a3ecc7a316060c7c7d6832b0f461544349865f15262bd45648aa715de0a94259866f0fb219343f787610e7e1d3419d82bf028a0b327fcca6b0a0629e27fac0a303613fce31585ce9f4b02548934f3185da3fea762c21f142d1f66152866f0fb13a9e0ab81aa856f49c409f802d056e3cc272bc501256a400a5ccc4911afd177e2a885de960f4adc79847eb8c063e923f1c41708691e8e18f87a28f9b35e41c984348f47137476286bb263a0cac09d87a30fd62e6433086010f9a2c1c57b8ad90d26140472b47cd8c021f8c280869b154a2bec2a88ea707024bc43e68ff18ece424a753c2a50cc22bb433781371d4e1d047d4cb0b0fdd3a9e3a682cc96e73a9c31c47e38c0219847d48d9109261f043dc87e30c6a185c5b98e529f53198456a86951f6d364634a869315f52e6635d931d0ce20c4c0b68f9b0cb20a8c27e844d035a06bc0ea81231f520cea3f5c7a30cc2137435d8ec5263a1804195813b0626)) (q (ReplayFast.packedGroup 6 0xc9419581f709a6048c2628d0911ca20740ee81df057e0b0c67a8d5b1e5a3d447a582ab0a7309541b186c48a27224414c88c5114a1a0c19288011fe222b2269c06926be134c72d81491c81134e0a3814b1d5507e644880c7017201a40fb890926be077472d81471d55032630592e8804b0094269851301920a6429c867903f1193632886b5247d07e64718891018e02e403481f88a73134c06482991285032626980c90ce2250a0fcc1f705e24082064c67109a619e4012867712ae194417788e3112214444a7850f0192031c0368539066a48fc9cf81f91e7914e60358069099e4e9c75b45138ce22422269c02509a622b433e86630cf2232c17882a5187e2132269c663112219fc255cff11001077e40087670ffe1efc0ef853901d20cf2165c069115a4084452415d8be61092021d351107d009635a86631c622244422867f0fee1d540128651063e010c27c81570ea621ca021c6630cee19e433f87ff0f7e1fd43a587f70cba1acc28985330a6a039c25580430d2a1e9c3aa86630c9e234c46384b320060a9c8c987ef080a176c12e85ff11c1010e34a879f0e961e9c3aa87410cba017415282cb059a19344a088f30966400c27490ef21da464c269820306ce11ac021827902b919360a4806d00ce36bc2cc8dc0895723544a582a509560b2a289c5011115009642288911c62009433c850f0cc6193442e8833026e20ac28990ae9067234c41988c3854a42ba42ec6790cc60c7c42e82a7118642bc41948c38a2204dc46a464d8cc619e433f87f70eaa143c32688c311a6144446a48c38a1e1afc331867f0fee1d5418a864d026e24e42808d1b0cc61a5c467883490bb23b428888ee8c9b19e4328923f09f2055c3268753026e231a3a9c2a705fd1936469875311d917b6283860d11b500964228e310cc619dc33c802511a60a949b992c5059d009633c8677108a38c4012864d11bd009644885111c62143c42280250bda193615292c68bdb198c33c867f0fea1e7c26b83b30cba235446685130bda198c03485990b2e19343598cbe8bdb01ac0348cb70c9a155475f88e107f60fd48378ebd09222342289c6bf0cf2194432282a7118e0c4491f882b0a12233c46d40259122144c28885150a1e1324012806d00d201ac75d867911aa12ae119885c804b01b403480671a5a01ac75d86bf0cee194406580c9018e0174012802109ee13e48a9831f02e205ec255862f084a33cc2168449088a113467b8edb1dca37a401d80e3102112ae036806900ce34b40358ebb019602e400b85d5083617b42558ec101523b946f480e3006a43fa422ce310cc619dc4618679114a211433f87f50e960c7c88688a8908b08cc422515787a63fb2718c671113d20f644880c7017201a40108017107a04b40f881d9024e38c28a9c0c700424884353831502e145160a381451ab9450632b864f05d144c634b82a70c9944a63a08697054e2c2c32651279ade16646ca46c580721b148f55121a4fa01e2886c2ad0595440e1028590977f18145df45df8c0a177a497c6c3125d43ee30292f0a1ef184c87b403f81b600fa86dc61125d5435635d90da9aeb19846ba5091836a4242653c673194d08f62cc92b121aa08f267cccf921dd43a628186ca9b031af46c050dd8ac20f1286dc67122d5420e024807e99fb33f433f468d8d1a420c87750d383da426a85cc2a7215f049c46c50a3882613da84dc329064e034a84cc04d0101425e2fc87190b85422e047809508b94226048809509f90b6616c865aa0fb194432981209e9f03ac0544c1998323d3a83cc55b072a162a83ac31503d606c2833c67b0b7d417628388daa0b712dc25d8750985730ac0194cf1817a33c2828c1c10ea140ae0e281a8a053141c5154d0da6da35449b88d0c87b701dc1ed501d8746117a80cd0ed156140561ca84b9098d3f060488093061d3efe35181b09a9f353c1334f41812a3d02677c5590b1a33bc7d2c0590b15246e020891a9f33072c3a84f83805a482a7a0c36f00653cde1bd84229dc3131c3288659097640241038ecfa3c60ba2766c28b048d058e0b181ab038604826c6cd8d1f7e0f4c7e04e83897e05ac7418ec996fa13f2741c4f709f210940b590509d03059c27c4c2b825205a46154e3f8cf6331432d4b07960e357c9a58f5a9ac70ba46a2c11b0cb533be2ac85fd22121632662c2b11989325e0299120960f325c5834cc5856600ca253c47b094d328e146824695032a045cd4c9f9b363b540a48f40992f09541278d6e990f36747dc8b7584a63e42180c66106012d960a58d84960f3e049a58d8486e30ae41b841138226045432d4a81838e06aa492c2a7054a2e1a414ca810466327a3f3c2950fcd1e8e59e829514690c6e18d91a28f4348fc27586af897a1092196c4450d4d053618f814c856f300409b8b90829b04ec26c814d0546249418986bd0d4e185415b8b070d5e3b243fb8684856f04ec26c88af16c90a7e2a892ee829b04ec18982b706560a7c492832d027613645838313029a1a1456688010ece35145ba432d865a15443498925053e1fac32f868506d61fdc10f87c725e20e0426384b11cfe282a196c32b15320a7c09d892509b230d433f87f70f8e1fac9788381098e12e43288829115e19f41788313029a0cbc1968b750f421a040f4829b0ba6092c1e480831fba3e446ce87291452) (q (ReplayFast.packedGroup 6 0x354e2848d5284a33dc47c882511b39424e44f8cb6a10b42140ee81d912c5421652b81d712d5420e08e81709a2b03dc841453583ba345429a506d87aa0f446d4506b809a01fa6d5c0f50105181e3038daa9733141c5cc48f58d2e1a4c47a5061892214ea499c613126540ee047809111ed251e0938d0a92274b644a384d9122524ce1d1908a925b40ec4998501125940ee2818507128d408633e82f69f830c447e04dc38cbe370a7f8c09501264caa71dc5091c753e5618885769f0b031406092d909b614b238ec5090d2e076c38e40c3818603042bb833490af194c42b4f698fe6450c4914de98cee157c6f44f61806200bc15c4f518c26162a725c5571c9508161d1820521ed3a8e34986070a161f02289c5131d453d3e3338e889e9700bc25e88c789fa231c27b4bf18d3a36824dac9b517e214244d949b58a0a14044da4f2d8826147c27b4f0d812602548cd42ab8d2622ea092c2ab024a0afa77cd06106bd3bce3e3906b0c9215ca11dc1fd04a208ea64acc9515fd3b9632482bc9db718242b84ec1a1f239423b5c7750ed53afe22892049d7b08242f64ebb828600b41264eab8abe17e23c7c5550c321e3a73fc55f0c4217e272dc6972049392e14285c29c870dec277842a9c83048c4874d6385d2073c6b1813c9c631ff433f46eb89fa1bac27b4e1f8cb6170c6d7c2111b5d37c630b86349bd318842dc4dc1803a460a6d7c28b05be09126d0c21f0ae1359e2ab8d5b8c260e8c2c54d2d81e607c2653c6bb194e394a68dc6211ca513ae20d84ea99ef122424091fe99e719dc31085ba997f115495d4cb7996e4d6c6b44cb7996e094c1288f68996f3d8412a8f848e77017c39d42a985520afa39dc06100ca34b2111c0e104e607fc01c8255052e1cec1114ba180be038413980b497371a940d64a63a29a394a4fdc6670a2241b23c3c36508161e1c1c44047808e3d3a4a0cab9150e087c506493993f624e44a04a618c26164a08ac111022a13e24fdc1851281270e20b837e92af022c0448f0c8a6f11cc29b495381ae01e24a7c66d046644324a5c4790795250e7b88fb9049e3e424a0cdff02fa37ca49cc1831de524de72e8ddf02fe392a48ac18503063be2488caa9043e2a12484c02d20ed240e01a80989203044c09648fda096421247cc10b02bd23de18a81ac91e7085c13348ef83960c348f848ed841e16ac12348e789c205ca472c21720ed238e33e85d291c3052472148df8b4a196a46bc60915b1235633486671741234e05d80cf0951234623b8e32919b006c45648cb855a0bfa463c1cd02e107460e88140918b022c0448df0915f160422d48ad805e0eaa1b8c031005e0dc2454c1451ba51ce604582730e712296026903a913f03dc8f2488b80960892442c9fb03ba270a439c55721e50a161078285048921b65cd81c30355219e07981f690cb050409f80bb003601fa42ec47f06ea0f32426c00d0026203a422c3f520a900963078024907f106c27e483d8a4213e2419c28d049515c6419863f0ae120ce7ca867e9057144492748218cc239fa40ec6a112a1206e28492da86fb195427c84fd06fa2df240ac48108451d3e30892628de714143e046c58cba142c65945ed80b23d0229cc44724b1134e530861914c512ae2cc8fd4869f09d440a42cd84c604ea165c1c102e10a6602f86f283f3084412441df81ee019c0e9914a8197024c14280d2818f11ac1b383b680bb0d3c1a186a6808706fc8be40258ab217e200bc885004a005c02184dd115d010e09b82990a1e2244288866f001e0a94166874d0e9e1d543b084dd122212dc27c81570ea6239c18f909311f1005e012866f026e010c00b88c50d061fd43a5831f11520ab4166402381c201e200bc02500861afc09b82c500ba005c035806900ce0bcc4328d2904a23ada00bc137107a0c5435382c5018e01a400b802305e63abc2c2822a818f01a41798ed680bb00941528da0808704dc1628891018e02e403481f705e20b2c75182a503ba4b1c4844025801e224406380b900d601a403380250a1e0a6402181f700ba229440d82f11196238c46b934f03ba1a0c3338123098a3a8c6a88f2903be33d46d28f3b026214e202ec0c701960094296850f0532224402184b709be0cac02e88ad12122394333869703f20e5c1ce88fd0bda240a02ec1dd00ba2314914868280bb07746b3805d11ee1a5c15384ab098e048c64d44ab872e0e7449b89530a0e387a02ec4ab0d05010e4338043064a0c7c4634043818e032c012852d0a1e0a6426f889f0d06199c0fc87f7073a1d0402190ec804b003c01288910042008c02e851109a6349418f8325114a233446a82b9118e137400788cd11c612dc33381f909ee196c1cb930089a701744488511001e01a403384d30d8a14c40ee89151202232c19588e509ba242433384cb03f2052c0a283f11a611b1602e80b9018e07dc03686c5099e4d3c17b868f1ea51b1605c80c703ee01a475182f70a271a3c75644d3915a077419d88af0ec21fe434184dd1189132e3338d0883f33424091924a80bb0a646b3800f1122031c05c806d00d601a4033805d0a26134c4718821064a0cac48481f703f223dc0ee8123098a1a5c67c8eab1ab63cb47a88f4b21de094c07084cb0262134401d83630e7e080c89044d38a261a0c333886d0fee1d04448800f018e02e4036806b00ce) (ReplayFast.packedGroup 6 0x3860de8cad195e0d9c2728923081e10240af82fb0bb6175c28584cd0a39037e4848dcd00c6045c6e380890166040400d8027195a32bc05f846101be06cc6e780e101ca375c9788de122be12242418ddb1bba37640de84e504fa0d9c05a87790df242fc86b878b1246057c97680c7081e102417d85970b360d72072c0e11212373406f81b31b9e080423080bf00c6045c6e3808901660404242847f090e37746ec8de1037a13942ec86f90e1e1e2c17c87fb20d6338c1298dd323623742070c9091b9a037c0d98dcf022e371c08d80e11bae121423f84871bba13fc6ec8de1037a13942ec92eb14f903860708ddb1212373406f81b31b9e08042308063022e371c04480b3020232b465780e51bc212242418ddd1bb206f4272827d06ce02d43bc86f9101e42fc86b878b0b2e166c491815f018e103c20482fb06bb13242eb913a81cb080423081171b8e02cc00d80110b321cac6b5877f037a4bb46ee836709023762070c0df0366373c23080bf1212373408b8dc70166009c23c915f08f6375c6f08ddd0b3206f46b540df9212373408b811b250a4a546ed8de108f611dc27f835d01ca338c07080df1ba2470c6e440e59b8e4a146ed84771bb211ec6ee84e508f237848a18dc901ca374453d92ab0b7929ee6e692851bb611e46eb859914f50d768a98dd106ba374a0d9d20b1ba60b5c0d9520b88c202fc4848dcd00c6045c6e380890166006c05a86f70ef21be485f90b521ae1e2c9058de125de11fc23b8dd71bb61664976801300224bc68a98dd123460a82976c461017e0ee43f692eca5df045c6e38089016611844848dcd00c602d485f86f90f16482c6f0877921ae02fc080801b005a3764975826f05f2248c6ee848508f6375c6ed859906ce44ac1dc92ed99c60f3c03f52eb9bb2378423080890166018c37c878b0ef2435c2ea879525d613946ee848508f6375c6ed859906ce0ee4247840aa5d71184017801b081e10341b38365085a375c6ea83ab07c6377a905c461020200b424384890906375c6ee8dd909ca248c1b3920aa5d3103c1b392e8a5cf4b9c6ee847125d343cc6eb52e7a1e6375c973846b1bb14b9e31792e18bde4b36358865aa52b0084013925f01aa4a14069847d1bb54866239846f243145ae0178021004e497c230846908e610946ed8dd71a8e4632484d16b1211482e20782f92415470692f8140921300b412240b3816609c4016824522b202ca13ec3d52382338a059c271005e006c010802724be373413d82751bc23744966890700ce37246718909086a02cc317827d023649ea13ed0ff1bbd02ce6e6827b1bc2486c6e682791b9e09ec6f085f31bb21754484830d1b8e0be4966802104fa376c059810109ca248c388878b081e10341b3929525a3481c6eb49099b9a09e44848dcea59b373413d8de104f2373c138802d0c4e09a213ec27b1bc2497c23e827ca58b1acc2f8865aa3cb06fc0de91e4a58704f46e252bf80624ae693483c8a56f0fa48c652b585623b2c7ba52b1a4be04f2011c25300454ab62d4885ca0ab16546ef840120a9475614791d4a5570ffc07e8082a1d70a0c87552a9849e433c6e551c3a386374a94cc0f701054a1607180e7250947468e88ddea4d30fac6ef525fa4d2497a8d0c3d123414a5e2008ddea4d307146e4814924d2338a1bac4711bae11d42368de11bb20dd41e35125a24a3722949c21704dd4a462af85f30b7546a6137842b05f246a2945c0e501c24a166e4914319c549f62d88246a4f705246e252758cee16e2934c0bb266e377a92fc1cf1b89496690383c5249f0ddc263524588e611a42378dd71bb637641f39048a4830fec892523f858a091291ec0e30531390e277881f1c8548a607c9150a44f118c1b2840a8dfb0a34243862e8013002400586fca44b09545085223899e486e35b8ddc9a8b04646a252199bb221746eb52178292464a90ac4cf232540168ac90050b56377a909c3e91bbd482e2ea826e80cf019c07a80d2a40b0f5429e8dda84fb09d413c8dd104fa373a8fed28923ef119423184691bae37646f0914b10b947ae6e982db1b8947a608b813ca3cf1adc6f051e59b8a1fa46e351df87f24262476c27104e609d413b8dcf1b9a23b46f051c187a2375402683cf010140c613a846500ca03a405f8489090637746ec808d228637240dc85310f061e5c6ef91c107a240c46ea51c188ca12548189294a2870ec46ef42e3a2de01946e880e904aa00e403c86db217a0b8c6e6827503fa234411b8de1058a12242418ddd1bb24abc75dc1bf037a450c6e242e3a2de37440748255007201e436d8775238216548ec8de10912120c6ee8dd9018e133c6e282e31d7547663188dd0a38344ac6ec84832305468e1a28dd2a327050c6e2519187de377a8c3c3c5017e01fa0efc47103be37728c1c6311bc145f63188ddaa2f7038c03c516f87aa0f44671903d1ba945ae16d8dd2a2b30b546e9506b86ce0d946eb8dd507ca41aa6b5c08b1ad5433e8678ddea2a7093c1298ddf1b96338c31890cf1bb52346074827b04a60f5429b4827888623423efc24f0fbd077e23584651bb2376c04a81de8007000c0058826a29716a46ef5143a4e2371a0d9c1b302811d5e3ab8752a1ff169c9684bf787c60f1a49cc69317ed21ae49c886a97ef1a5434b8bf6a1f34e346c94787885e1e1a879c4870799)))) (q (q (ReplayFast.packedGroup 6 0x133c0598101099a0024864423f81c23744101850f058a374c1a28e5305e9080e0708dd100c637140df81b31bae133c0088dc70166040492f8283252a03948648203058a37241a580f9066a05a40f740e58022371c017802d011602346e780e51bb1080e0708dd100c637140a488a923aa338a070c01b01c2338c94b808083bf16648a9801281c34a2c0318dc5037e06cc6eb84cf0022371c059802f005a094c00985991bc2377c070808b011a373c6ec828901cb120c2f9826f02de10aa070c0631b8a02cc0df8dd30366375c2678101219205241628dc9068e4472009c77d109a0ef2008c011002502d6671905f1bbd00460088de100c63714010802724be0a0c94a80e5002237840318dc5037602240d98dd700c202cc2308483091211f437c8dd91bba376c3bf80b4802700446f080631b8a06ec04481b31bae01840598dd12516038437c877f0026120c244847d1bb237746ed80b586ce133c13e83b68027374494580631b8a06ec059808900c2038437c875b0de2438405a8dd3058a004c0088de10d6e37740ef8dcf0476373410081b31bae018c6e284cf002237840dd80b3005e497c356851d09c213946ec842b0baa179c13082f9066a0cfc35341df8366375c0318dc5002237846e886b71bba133c94581bb0166022403080e10df21d6c017851d09c213946ec85f3085503860088de10366375c238921a816b004c0d98dd700c63714010802724be0384230846503be02d406940e19ba24a2c0088de100c637140dd80890366375c05981012446432205ad289015d004e0708011847637340318dc5037602240d98dd70166166423980110026374405a85af19c5004e14080118366375c11d8dcd0b32018c6e281010042009c92f820300220354942928b01a6376c6e8847b08ee374c6ee8dd9068a45d47b440118366375c239823b1b9a16640318dc50376022403080b30dee1be485a877f047e13446e891530022004c09b83bc89a3018c6e2823b1b9a374c0d98dd708e606ec059808900c21be43bf86f70f661bc438582030b320404017925f068a0cd417c861f02c2175427086fb19c60a848e980bf1bb610ac8958dd8847f06cc6eb847300c637140dd80b30112018437c877f0dee42d411d8dcd0b32203411f9153002607f46e883b91b960f3c03b903319c5080e0d98dd708e608ec6e6859900c6055c6e281bb011201840598101195a32bc16282b3024212c426686f70df2432440690b50efe13448a9823f002607f410183b90e5a3eb2266c1b31bae018c6e281010042009c92f80d5250a034c6ed847b08ee37743bd8dd8847700b41459159048906ce11d80631b8a04cc2cd8dcd1ba606cc17dd1cf1ba106ce2668ce303660bec2ca80b3005e4a2c12985d7090e0f141e780030ddd175e6ef8de1005e18c495b8dda8b5f0a041438dd11b9e4a2c1298d6a8b370bec2d88dde899b4644017801b230d132605f83c4836706cc8fb8dda836700bc23081b288df4a0c6e7435d8042009c8a642fb805e4ae211dc02f25720bec2428ddd00c6371423081bf08f2376c94280b308fe376404680610dee42d405f801b0b2a0f0403f8ce31bbe16c46e6880b047612ec6e78dcb0dda131a17dc02f24d20f120dac1b500f1008e1298023036b001411b41b3a4260f12072c0d300ce03e4057ce3519c5018e03180af01c30a3c6f040af80c602bc1408dd0815f02bc6e68dd305b6470206fc5af11bd02be8a980ae816b4a2c2cc81031b9618c48678dda815f00bc057846908e6376c6eb92b71bbd02be945801b015e338c3188ddf2072376a057c0af022e371c04480b300c60344017925f016a375c2cc91bf101902d61e683c50b2a0f3c37740af80c6034405e81171b8e046c08c80b3005e008401380af037a06d46ee8dc9208a450c483828b1bc2338c6e88dcd04a60bec6eb853711a20f3c90284ad1bb5018e013802124be037c06980631b924a240728de124524762031c1b31bae0d746ec80e51bc22424017806308d248648b58ddb0abe4adc6794063822e371c0da846f06ba37640728de101c2009c010925f01be034c06a89091b9a018c04480b3020200bc01680b50dee42fc3d98d6b0c3e373c2ea91a888df06cc6eb835d081f37642ca885c836703946f080e1004e008492f80df01a603544848dcd022e371c059859908e606ca1aec0e51bc20384013802124be037c06980d51212373408b8dc7016611bc1ae8dd70b3206ce2078dc9036a06ca207c0d522864a248b7853719c50d7606f811b023200bc17dc3cd0cee196c2d18dde8367022440682c5225d039607080270042497c06f80d301aa24246e68063022e371c044811b023202cc080802f005a1acc35b865b1bba06f40728dd908da139405a86f9217e1e2c49182f9036609bc6e78d6b0b2a18ba0d9c5d50abe4ba2070c0df023604640178ddf01c2375c1f5880481c3009c010925f01be034c06a89091b9a018c08b8dc7011202cc080802f01c237842cc915308e63744033890701fa338c6e48ddb036a374c05a86f70d9e46c485f87b31bb20be40b084e10c3e175421540e181be377c0708dcf0232046c87f92c50c5d038601781170232046c06f80270042497c06989091b9a377c87f92e701aa018c6e3808901660404359865b0d6e37740de80b50df242fc3d8878b01c23764072c5ef06b1) (ReplayFast.packedGroup 6 0x376c03580691bae0ffc0108dcd04ea0b9467182532516024c6ea803b07ae0a64001808d081d024e03580691bae0ffc0108dcd04ea0b9467182532516017c1b680930ef202346ec80b10b2a000c1e79048816301a46eb808d1bb211fc8e8409380d2375c04983c50026376c0348dd707fe121c8c1409385ca338c1ff80211b9a094c0098ddb0dbe018c6ea806907c2375a031c03b07ae45ea009c013016201a46eb80cb012637646f080691bae11e492f806d016206cc9418dcf0bb200846e6820100d60ffc13a82e519c6094c0048d410e4643843c2826105f212a4216840d09c2056c03141b380d2375c23c806b00da0ffc0108dcd04ea0b9467182532516497c0d98d6b08dd06ce0348dd70162032e2ca894a816301a49098dd6812701a46eb9213209101ae0598dc508c201a46eb82e519c601ac6ee84671bb60f9c0a4912480d749146f080691bae063c6ea806b1bb60f9c8a5929e80d70b94671803b016201a46eb83ff00423734129846307ae45ec6ec86db03662172034c00924be01a4058806a80d3002492f81b5058a464c06582e519c60ffc0108dcd04a609d40348ddb01264a2c363925f037e06dc6ee8dc91ba648149ae4133858a002492f8133232506d606580691bb60b9467183ff251600846e6827504a6024c0098de10d8e0f4c6ea8ddf026a08f46ec847707e504d6004925f026a4b0a065c00924be01ae09e806a81271664049406b80d2376c035809380263782035c2e519c60ffc0108dcd1b8a01a46ed827504a64a2c29b847303be0f3c2678ddd0a7a40d2034c3ad07fe00846e6827505ca338c129928b24be23440da83d508ca37840358dcf01260a2406980691b8a032c40b805f0ef20a648c08725000a04dc11b406b804237341728ce307fe094c4688de1075a06d4147806b019637148e580911b8e06f490d40cb837e486a035c0211b9a0804045846505ca338c1ea83ff04ea094c945805f0012497c3bc91810e4a08dc09b92c280430a2c03583ff05ca338c92f82031bb6432c6ec80cb1bae008412a8dcb2182374a065c2031bb601ac92f847901a600ac6ef85b107d20d32010c2031bb601ac1ff82e519c6497c0fa8ddd08f6032c0698dcf002637842ec823b079e00846e592b31fe2218a11dc47b05ca338c256920510a907d61018ddb07fe002492f824d079e004c6f0823b04ee0d9c235808d25160b94671805f0012497c3bc90d703ea1fcc17d83bc83eb09dc945808d05ca338c02f86f90f16002492f826f1b9207d490b426f8a8e1864252842d08150936235808d0406376c1ff928b05ca338c0098de104ee093436682990b2a00e49598dca847708ec0df91928407377c1ff82030b56460a101c2031bae0ffc148925f23b2091c13792fa840716c410143ff87fe37421f9c3f311710ffe8d191a486eb0f548bd435d8422091a17dd1eb24290b966ef82fb1bc20b946eb83ef078e007c04042e585f637841728dd111da0b8c6ed9285228637240598dc5036e018423284011152426482f8dd51b960f441ae877921ae415413e435d8116214c6e7824f1b9a16ac95e42fb85ca3744171917c85cb4a5c6d542e387fe4a6213ec46507a245a20dacdd71b9a06d46e582e3230506d613a8065250a118405f800924be18c46f08483091237646ee808d06ce09f48f286f70f061de485a86db21ae377c1db9215058a06d48f78ce285c709d414884831bb212246ee827d011a4a1423080d124be40c4671803905c60a640dc8dc884df37842418dd90912377413e8367011a019494284610012497c1078dcf04e609343bc90d7076e485426791ea849b3aec11dc1bf23d5080e6ef92bf24f907d66e982db24f506ce12982752516017c2ca80030f0611a46ef85a91bc102d62ac8590804300e413b928b0a6e01e46e686db00d61cc492f827724e614dc6e780cb1b99004e00980f719c6377c0818dc90012497c0a492c2802711f46ef925f03ea02d46e882751bbe06cc6e981031b924a2c23e800924be0fec34784ad0ba214f42ca85a91bba375c01081b90026133c96141b388fa497c0d98dcd04a64aa467141f59b9a06ce14685ab25f5040e07d847d248103961b68bf6816b0a0c8f040b380124ac2031c7511b8d010e0dc92ae804311c46eb83e906e9004607e90ea801300bc0d98dd70022371c08e811f00121184239847108d637846ee8dd909e64b8421540098012377401092852516376c1ae8dd0804306cc6eb80631b8a08ec6e680091bba00446e38021004e010c0db8dc92286150435b8ce31bc202cc9008ddb11a23744951834b265102ce2a080bd01a2410c193816b03e9010e11d8dcd0366375c0218281050e0a3c6e88dcf1bc2022c100859922a64cca021c0b301ca010c6f040b3847637346e981b31bae00246ee820301660bec0818253016a372a059c23b1b9a00446e380b3005a35ac11fd26d1b9d080e2cc91e6808706cc6eb823b1b9a166430b80091bba00446e3802f0116023444d8dcf1bb21204279842b0bea347a004c02d00123734145923f0085038635f92f4808700246e6828b00c637140df81b31bae133c0088dc7023e04740598101005a010c37f877f01c24324045808d001a373c6ec83bd061a165465a824d0bea0b9432d40e1805a13342ca8246801308fc0708dd10366375c1018de10b320a040318dc5037e)) (q (ReplayFast.packedGroup 6 0x44e406346538ca6195c2dd4c5fa0262c2245bcb4b17d2317c532821f116e38ba798c48b1b0125ce50286090e1625ca775c60b100d3afe20d80049d7b176c2e14dd18caa12dc25c8dd108550e6642483990ba1208e30488229d771a5434b8b26929f46ec4a74e03892218e26fcc62123fd245648a8e0302fa37e2759c12713793ab609389ae9d4f0e6405a4e958906108a741c60315313986013812c9cbb18243854e578c4a47fa3b0c33b0ebe1d843a087f924712fe6090851a93772fe428489ba9c6b39748a28eac9bc3195c1ae4ddf854e2c4610f8b108743195c15983a09a773bc474a81491a75377635293112132376e44f845e9bb3195c2e14c318b220f8c2c649c5938a30c40eb89fc9baf26f40ee89ce9bab4c0427b4dd3823204fa6e8c621103d373e1c084c69b9b124c2478c688ef7157c3bd4dcb8e1e04ea6e4c4171e952e860458ba09a9f00b46a7414d8ad60532235c46b26b1371e21792268fe703f43f94dc588ca468237ec5b70df935ae07e914899e7070c87248af8abe33ca106c20d115d254e01a89528a7311dc29c461f8d7a187a053c1a1014d35561fe8d14881f065420748c58c1e46ca0e4c087118905e60e481789aa703c475f4cc38cc2330a672c65d19c933b63398cec9a9f006c7414d4185623dd267cc6c32609338e1b6924e996b19743308b6c82b713cc0ad4caf80aa425245cc477117132b618680bb017a353a651c2890be648725fbcf9d1fa12f3e09581290a352bb61cc845694f70a2c12549c583b207744e244af895e427a491c5331a72139a484c1db1aa5241e283906091db1b5417248df96f618ba11ec13704790f1e1f583c691a319cc680934527420a3449d48a98c623d12431c5c9216d214e7ac868f1e7d0b9630582e48433090410c484da51e19fa419c1231d4d205e2ab90f6901f0f442a7859c901b1714428480581b20e0472887f722521fd23fdcf451db205246cf47f388fa12b23d9c52b039613ea3c5d09b0efb14a43138d248ef7188438c85fe8e2319e47674701862605b445f464381f207da12cc2591516048c3bd8a9f21de1cfc3a582a5210e2b4a12ccab104b22842206c137081909663bd8259063e3cc212cc77d0e8a1f2c545877b153e09642e2871111ae087c48c93a30c862b743c58ac106221ecc38047c984ca08623d9c74f15a2141c26d8ad68f172a2c14a918a84b31df43a0875f0e7e1d2c3a287d10e5e2a2c3bd8a9f054a2b6c2e782330cda3e9c1678add0c1e391c5608295067a052412c477d95161dec7598a9e85830a9c160477b9516048c508877b0e821d7c19290f115811dee877832b15611d6e730929a8e63087c730891886bb0ba4145835c8e5b3ca475b81491add1cae2c185ce8e4b0a547dc4723824e2d82388c5c50b922b62387c611263902d630780b48e17087c380c6610f911bfe0598655107d1bee030805f02a51be610f8a148def06c40d4831320b51bbe1fd84a48ddb04ac2628bce8d9b12dc20d86eb098d02c62ac80b30c2602d486d820900a202c2363c5ab1065187e33b85250c561ae20e6c17102ee073427b45dba3b60f122ebc28b234d16be05e91ac8b371b0c910452397c607745ed446d88da4a1a28ec1ad009e06aa268c05500a206ba266c6cb0c8615ba237c58b2366156c5224173822205ca207c111038205ca053c0ed009e029a206c127029e1c0445343ff8a463a021f9c61126fd0fa6018826704da0a2416443bd861a13c21a6c04b01010bee91a858e85cb124431a426f8cc2409212bc67f220a095a134c3a5098d09863219016849b075c0938cf8847f075c985423d8d0a053c36b87fe847718246d042378cce2bb2101c02f003e04b20fecb0509222baa0fac09509024a820efc5111cad06d624e845e83673b4c73b81471b31056e0e68eea826b328c2fc4133862a0c440b840cb8c3218d205cc0330ace0994059c41b237902c605280bd01e241bc13440af806640246a640938c2204ea036c0f1014901ae05183a508b901a614792a6800f119c06e843309ca057c38890bf0f161ba42048007013500860e5902a8027111c928801f1c49002e07391cc80131054002c61123fd000e0598dc505ca338c71a8005000603e46e882731b9e09dc6f08275200a3732002c003000a47f40598dc505ca02ba002c0051b9a02cc6e282e519c605246e98dc905aa459a002c0b31b8a00146e581fd0026002436d90bd046e374c00180d505ca338c02f8149026637243c18347001500260028dcb05ca338c01c80130166371400180bf02923724944806306ea4b446ea4005802602cc6e2800301720b9467180090292372494480210db6018c6ea80050e561c9485a877f00d2022c0468dcf1d7a3762034c2e519c6000c0598dc50292372494480631baa035402f8779262e04d46ee818f1bae0f548bf8374800b004c00180b31b8a0b9467181491b924a2401086db00c6375402c80051ba60d1c11b82c5223a377a002c2e519c6018c6ea8003017202dc00481fb000a00cc1ba836d1bad00861728ce3016637146e981491b920d1c009800301aa017c85e800b0f0604cc0dd8237227a371c0fd823e8017022c044800b1b9e371c6aa8236802702cc6e2800305ca338c1298dd101f238d2001c0030026376c0348dd700da0ffc0598dc5037606fc6e38ddd012241148c140038026) (q (ReplayFast.packedGroup 6 0x3f7c8bb83350cee1acc068828b05020f2c7f08f91190e3ee47ea847509560d3a269c6bd0ba60bdc7ef86a7018218048af80b9112a134c33c83310d72451c30f848308fa22dc9188fd90a96307c0ea84e32616300a269c8950d7a0bdc2e986a7018245dc19a8c470cee1acc05e828b050218447f08083190e134a8b2d1671581451e8ab81e3228e034a060c0c1019a033c0e581c50a1a455c2298b9a988f1af489782f122ca34bc35c85cb0ca23f7c7f08ed7098e370485382491faa3e4426784ab188d22b62638541036206ac22a8053115a1d428b3d30b15bd459635e86b3051e14348bb515f98ba301c8adcc450d0620043b38c550671456607780aaa063075c206400f801e40c2815c00f20553cd60078f3497f3003c5fc4caf801e32ba16cc00f05b10e8600783a0979f003c5e7478b801e1e2a376c00f0dd90bee00782fa83eb003c0fa5157801e4bfa28dc00f0a3517b600785ec8023003c0084069801e01a2057c00f015d38fe0078e3ea2a7003c91a4a63801e298a84dc00f2135434e00790d29857003c6154f41801e3d02770c00f1dc10c6e007831a8d03003c3404cc5801e33126a3c00f1a8d10d60078434a29b003c9515143801e483a0f1c00f03c544ee007920081a7003c0695011801e4042019c00f006540260079008a24b185c697509783b64dd2701c2951c0542460eb833c9fdf14849214fe98e1e0532357c521107a1abc27d4f4ba092170a798d22b22911d0e0eb81270e8538ee05c8e3b13213c768f884fa9b87003c4978011002d143600780cf11a64bfa0afcb451b422972085c2ad11964b1c848833b021606040af87090a1934ae798863499cb10146e14cd5801e187c84d4cb98abe425a630c6671889315614a8a5e98970a545324c49801e1af4697861f0c2e0a3c69592fe975337a445790270ef52a063288f37208646e2477c55f0c4217fa36ccfef1fd2139478e44eb87524c3c2634373809e131a183d24309d6195405940b1801e183c98e8f0d0ab2458c18380b08167106c05988ef09f50c1e05983a704ca0c1c815416f8a42195432784f70bde452205cd13b0656450c625913b224a02e425b84c700a60dcc0b7463b8ce212dc729922d246217bc185865a86e70c4c92440b9801e449425b8c4b098e4b6489d869301720dcc80a84350c7631843388cd50af2196a31dc3730d264494625869b0c8a18f434c8ce50cfe1b6465c86791752421c62443738d264494625914322762a641b98c55024e2754189816d150248ba1b9c69309b63124630863b0d0502e60079125096e312c96c913b0172183c2ac9015086a196c33884df107a0c148b040b9a276449425b92d91896131c8a180b907260dbc1b987012462148426f8e8b02df2b047a581d712f902e600783ab107e05bc05c4da3a296196a66dc1db120d32e696c84b7227632e466a463b8d26316c89284b71896131c1c0869b0d3218ec3fb87f90f8e133266ac00f096e131c96c8351202a0ea46d184350066196c0b7837c9973003c3fb87c70ff2131c1c0913b0d361a4c34c863b099a316c80a83a90af210d432d4c4b84b2312a62ad1430d2619146058c5519362a62625c123224a12dc8a1913b0d361a648a6904909be148441e832b0fd20bc466a8cdb1972133c6258d0b1681453689292310a42137a8a5c00f22b545262909278a2870c7c89d513d8c424bd289dc697156112fe20d8611248613ec81184bf02e144e61898ab0a24b1a5456a511d8abe18842fc86a125e9441682881b0a2031484602501f8d2a407a875c30d02e93eb62678fac96ef09045bb48378cfe4a3441b4d459a8a04f258dc555163514de13d8536a1bf0e7405a487b8c1a432a00bc6c3062a437a007c00f002e21ea874c603183d3dbe5cb82e50a1e185c6924f239e463dbc2988f6ca1b335446cd85311b312bb63098aeca1a31a5441a44d5826e0a9426a50cf89c2108a74dc08d01123a6a772c665219d24663e387411dca2462867c6030c322132865c69521d1032e30180caa193141496450c18abe22463108d1e802f005c26c8890a17b0fcc32a9242802f14bc00b509f84ca0c3a60dc0571835341e32f8d06a01f12dc80750958a1220d2394c7291b7a455c7fb4a438cca19a4521506d8bee17f414488f28e531ca48368db0a107188465343518c260e8c1a847b59f4e1ed431b48378c1620da2adc55b214a0e542c8506b8aba081c2c6506188661eaa64acc9515250c060ac83009f6717647d950559eb205147475045a08a386c0748e10a08b036c06e8fb48993349419a43e586da0f94264476b887201041e8836304fa1dac1c44df7810e02346fb504389de120479b40438a62010a81ac295144140ce2318433092a440404e5031a012131a72dc60b1cb511ce032847321b13b667698ed91d8d40ae32d8f35897e3cd276cc6311db13cd625e8032915322a479a4bf98caa2fe2445c2071115380e3058e028f1f19943c75017819e108a74ec5071d3909e605d80bd0a420da2100c20104f2097a809cc01181a132c59850058a7a12920aec48302b93eb66e2920323e53e7604490d08087118c073804322c90c2e0e5830b210514de06b85369eeb02ec06784ac9097212c33f4f69987a142c4e84f4b95a62a7c545840d12f917ae32a85eb09f90b6666282d88ef3022c13987789e8b03f4256446b88d6) (ReplayFast.packedGroup 6 0x76428949578cbe182429188b711fa255c2848c4303ae04dc89a851292af273c3ae89ca8a4702e44748523223d253634287f70eaa232c98581570302273c28089cd096e20fc2638eb913a923f64d08509174523a64d7850917c5194e310865291bf048413480328edb1db42858509187522de05c87c10ebe0cec812829521091f3624892ce8edb273c28389c88ca70b241e28de88ad318441c3428b814e0a2c0ea856922ce2f6c75990128ad32cc49858b4a89ab16ac2d08d6286d307141b44387862e4582145c4db03e507be7ea8e1d1fbe3f7476b8fad1f99030605f80cf03dd029e060831f0516096405380c1062a1afc3538895070e06c40d580a308aa113400784c7005a11ce278870a870f030435f828b0ce2029c18a842d0d4e079c0f0834b08e6195425b84bb0982351440f8347089a114c98881b309aa418c35b8387044e25321c3c38711d2051c73e86311cd90e1e1c38d270c6234da26ac0c105160d1c7fd81e70ad21ea2235ce751cf2391473984e5099e11aa1c3ccab01c601e436e876d0f9a0e1c9bb83651dc511ce060832501820a2c18a889503ce029c35f86a7098e11540d788df02ae136c84d85290ca5029e060828b08e60c5405392d7025604a433886bf0d4e136c26184d511ee0c9c45b815b0d6e1854479914b0bfd22de729870b0bce185226ac47309860a2c26d80a70256048c0608671062a1afc353860101724c44935835f064e0c94347932111fa32dc5148a4914b629741538b92814f22dc28780c103d612941458473014e079c09184c51f0a0d1c84d832516f614a421b8c3718722e7c59f84b309a910de21b8927924e10cc2178e14924f3f1c21c8e18916f030414586bf03ce0c543538e530c2a189c3d444379c363f5c21b8fc888e70a2c060831508e612dc25d88b71f3206aa45bc0c105160c5423984bb096e207c32a88950d7e1a9c0f38327068e426c5bd88b70d6e249a4a6c94d11d2051c72f82551cd925367638eaf04aa34a2493c615015217fc00e826691d3367c3188d84916f3fec2b4cff31ca511ce3388315098e15a423981b08ad3131c4668315112a079c45b81af11be4144294909a85730dc415c856891bf19c4729909b16f6189c315870b20fe1c1245bc67108e7014c23983aa8f530c94061909a8517030414587a90252137c18a86bf0d4e07ac45688f71f3222c62908d81088a48c2456c82d0142114c497852521351ea618a86bf0d4e1ea426f481fa20a06ba3d4c31503d641d40d5845508a6131c278892e85170a2c26f470ba4623e62239c32506e10a2e06084730ca2198c145812315162b7c6848ab08a1b1d4447b428b83d60c5435f9075098e325c95d892f1b0202f405d80bf051511ce18a86bf0d4e1854239812902561c2c261882d22960c9c479865b0a1a0c947b0470b8a4245242f392308a1b20b48a5850d0a4a1adc40f450d83d624bc9288f9911ed11ce41683150d7e0c9c28685250a4211ca286c6b90a1a189c8a344738a4e0a2a13dc2f3002d0306560827b0d7603042398dcb263a180456c865f15ae22c4568465395a62b5456b87a9153d138e33080b91f6d11ce26d827b9582030413d813b08e611d446b84e315bd11d620d8edc88e7235c05c84750cbe11cc620865318ad11d646b80b918ba314461e865d0ca509ee35e827b1fd22b6213dc70b11ae11d456f866104f511d638588d708e921b61c0882196162082385c4b716b5030656080c115b221b45458ab1054e2b5c33886090cbe22c4568870b096e4b646bc88ad15ba2c4450848b18172194a456c83f083618440b5914b20d921fe72990d511be48c2385c6090172284456b8ad50a021c2a436c4db0181135633784d490ab2f946038c51174a31143aec1dd0eba23223ecc50113f5194e0ee8b9889c702e460f84cb95ae140456a44738172307c568850715ad0a862b887d9153109ee34287f915a2432c56a40219f7e00848bb40c18182137a0dbc7e910d9063e7b085da8183063c09180c111d2249c48788b08183457c06082a10c12063c094812b0246174c26185270a4a0cc406980d503c6148435b86b50ea204f4472895709960b7c1688653198a3d0c7c88ed71fc246741b081b704f612ac2398fd48997196c8a58d3325ca11d45588adf09962b4a23ac0b916962cfc5a18503183d0a86060818f0256048c29382f10bae0cd405e828100fe174c6438a491452243c532418f8182149c8af86b505ee063c30485d30a823d0c23a86550dee351498882a11dad11d673d847505c2051476b418f85ee0304293852522be175c8978335017a063c0418ed71cf6051c6ce418f8c121adc35a85cb09a6131c23a818f0cae347a269c6550cb23af223ac4c70cb60e042a6856f0f961ff41a7c68515bd0a2e3538895115a078c0d1d05b0355030635e80c10516068c2a58d150ba60bdc113829b1f7236749128f70851721fc35e834f0cf21ae419885d305ee39ec145915703c6227c7a1814b1b390d3e2e982f701820a6c7dc912f01863b5c62382b7206a377498582a182923672145c6bd08fa152c0ea916481831af48af86a70c0203042e982f709a64bcc145867906620d3c05b88fb10aa0a84392434f8d7a1ae417b8129027a3b5c9798d9d1fbe13147e6803b069e078c0a48f42869f02e430f848308fa22dc7ec8fdd183e138c4a6428b9b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15841df838d097a270a0b3c6bd0c3e19dc29087a10d5e059c8bb4ba3a05228c246ac0bb11a92e7e5158503145d2e6642f8de30246086c26386550b1d2e4e2908b918c3e1af4697862d22ad294609b84d6947719a451d4a4994a2142c5244b43968631ca5bfc50113b92d0e5a1899b0a122dba5a1c39716fe2d0c42f812713f12dfe5e5850913512d1e5d8850b1351126e24d84a321352d1623d847d09912d0e280850913e2266c4d4924b0246217a5a0c6670cd22eea599c39708bd2c8e32a8657039e0482589c6690cca2f4a588c3e706fd293e34b8693149d297e3328a5e95b3195463e915294df269c6f18e98934f269c284850b175d29b674e8a6b0a12259a4d3c9a30a0e269a4fecca113f925c6537850b12e125be4b7850b14d92ac62858eb094bf199c3348bbc9397193c4e54a5d8a1614145d64a5193e2140c4ef4a498a0a31aa4fdc61322c127463018adc921f2ce42838b328b03160448749cd8d2e1a4c55e49cb8caa14846ea91489393199c3328b5e937b49445cd49af8a4a034a4d0d0f3233e1ae24c8c0252336189c211497d80a201540d849658aae4d141b68cc085f704a409582fa929b0e544a649578d86408a42acf5106a20d7632786570caa46641ae427f84fe47821a4c8550b1d0cfe19f8348929b155c1d4887e927b0e8c252491d8a0a142c6364135a57a04d2489c1d71109243e260865a91fb0d3484c859291d3006c05446258d2e189246bd22d09021baa46ac1e1062a059c45bc51d015223da375c4b70dd522a633e84de910312dc32d460782b2181a43fd0091c7d2156445840290630cc40694807874a3d02402ced3029236622dec5bd0b76121486e47c588f2176a3a1c60b2195107628f84f71e5a24bc20e841f1c491c8e12090668e3b18b431580d28d8b04a4019463b8c162e62319c6950a02236a312c69317f50b0609182c08bbf331432d423f81de005a0afc15f047e2732289c51312f9148e3a587028303060466644e3a5921fda206c6230c4a034a19cc623264e11fc8ff426d9e9647fa10bc21704d90ade466800e855b153c332865d1009029e05382ad0a12138c56b410b83b21032053c0a70672235c291810b0bbe0adc32f80b9100e1a7c3a58749119222ac5a0410b863e042a15bc0b9056e2c8a2efc0b90e462d1a291c0a713a2264405c8e5d12c90ce619c80a70a46136c183c30712f9148e08580a711ae148c32f85df064a2c4c319831f16fd18ce09380b92581177e19289a08a47042c1928ba489c7136c19cc0a70672138c4748adf0cd2230c54544e38216029c19284e28a27141456a44e3962626845d5831f11aa42e45bf434f826e3b5a19dc7c50f9e177a19cc10b014e24744e88c5d067214242828f6918a2313c25b85211fde48c467c8c5b080a33544308c588673317446b80b918c220d2183c50915ad0ade7568b608313141441a415f8a0a142c61c410b814e042c0af8c07137a062426d8c01180a076428486090cbe02e496d8b990a1e14445ff8e531806185c183923119ca302a0c4cc0d0c1226f40c48c050a12251c5984189981a1a143fb87d50c1226f405c852f1802199c41a85050a16300c5ff84b7220248c49218405181621845df91251811057e0af82b709b60ab405c818915ad0ade156834f10021d9c19d42ad814e25f2145c2031c4908fe28189c8830f19dc28d865a82bf029c4e8815f11ae136c628850909c62d1a0afd15b18b9042e05380b902be042c26d8ffb030e301c4de8c01180a197c30481d91036143c2888e53180612dc31d922d10fe0c2c87f41878216029c0c3823f09b6148a0c4c1db0a12062211fc4db135d0626304865f223d061e05389d10216136c6288be5168e3e84093893c8217029c05c823f0216301c4de8c0d1802301430486672129042e11f80a70a26197c31982ad02161c7462b410b814e08fc289815f055a042c14586850fee029c15686330cbe02e43048d570de61db42848913189a310c25b8dc90cce2d1448781230312061c13484c71bfe3d0c67a8cc51aa6172c87f829111523cfa085c6330172182446a86c50cfe20d43fb88010a12141447e87550ece042a156c6330cbe02e44eb8831139e272c6ab86090d0a199c3b685010fee27343e384b71b920ab433c8991121e048c13484c7198a0e0432d854d11010ab63b689cf0cbe26844a681231a1238ea11fc28b10aa0ab433c80a70672197c05c823f12ae3032156c23f17b630345c882b7055a4b1a11fc743014e08fa42ac0a711d20ce662e8855180d057e053815f09b60ce44d780b9116e301459889fb14a122de4d785238a46197c30488b70a122d141268a5c8a47197c3048522935f26bc4de8dd7132225949bd8e2e86732f9460389d1168e297c126c2950499057e05380b90672144c474815f18ae2d2c53289fb8a1239720afc6090172307c284815e91d3275c4c8823b12c91c763048c4b0e3918ce32f80b917d223a46ab45138172317460389d118a21a140ed85090ffe20043198c1e8673144c33c80a7051602e419c8c07137a303432f89578c12355c34285050ffa300c36a8d812292122c6f84339814e08fc19c874383ae4c2c3a18b4a8673275c34288010ece0ce414a89648677075c19d423f935e08fc5f4485593a2311433381d718aa33d2289c28b014e0bd426d8855225e255c4de8c05056e) (ReplayFast.packedGroup 6 0x412494f87949a9b0a1436380249a2b34546b74d4b90ee029a69bd23d0532035c70d4d27a09221da68acf8907aa3e32144d0490b521e52133c28904cd34162fc85fb012a452a64bc94b192e4ada609cc131e7d176668282530bb134167cf8fb31f7533be7d88faf07a63612672d29f06fd335652f8834999b481c63145ad8b5a176a655c0bd019a07c2650cd430d02185264bc5ad23b531de6c383d11b1131ae07e91ec97ef3f746ce83d71f9921de5fb887727123662631cd9d1fba0f547ea4c5da33a4a7c7294c49990a07644f64c39826e2f4243bc87707a2364a609c3d71e752fb67f58f4897d7415c68b4bcd9a0a35725ccc3a90256492a56cc93307462b625a7ce6f0cfd2766631850513b127865a7820488e712ec239491d923a27825bfc5070a06142c4f74b4f8746184c80a8a4500a2029405f80f1085641ca436c86d0a162d3a5a1cb430a16140c4c14b4392fe141457149b19362142c28189b293632fac28289b09677199c11b85050a062762598cbed0a1626da574c3330cf20cac29091491e3a120c21286af159b00bc0b84a758cf24522533c5050a06277228dd2770a3638fa52ecbe9249529663338ea494ab22cc26649a394ba268c28189a49453217422b49c38d2643a24dfcbcd15d1264e33f84cd8fee1fe43e384cc92db048c4594963891e39a2491c6a52205243e28389ee917719f42e845d99b2e367c2ec8d7c90db264c2818996904312cc61c45538cee301432d44318a4234ba1eecf9714c10eb62888922847b12dc764922c82cf059c55683ad0cd219fc3fa874b0fee1d040b38a99047a287a1d6c16715990a7e10f8e4e82cf059c54e8a0b0d0a20043b390f084b70b0c0a5825a84af086c091820482cf059c12b86690cfe20043b390f10cd219fc64b87f6847b19a472786d3049e1c0a0b3c6690cfe20043b3825721e22824334867f047a0a7c15587fd0daa1fdc3a087f51c9e229c10d8123040a0eb4218850307ba059c50e44319386299a1eecb7f14e50a7e12b86690cfe20043b390f104ae28a411e829f11510eb643080cb0862284a14fc6690cfe1fdc349865d073a2e6463585c70aaa287212bc23d04ae2a24334867f0fea1fdc3a087fd053e180c3a586d5054a229c7278123043613641028ac1158a2b0c09b848f059e093c31c429f944e270c52a42578c0619f411e86690cfe1ff436a87d10f021fdc3a08693053e3e9c155855316722cec4878c7b102e2cc410d8d4b092601dc12b861707ba08c41d68d228aa7229c7278123043608146098c1124950a7e334867f0fee1d045138a571242229c72785070246086c1028a52847b08f414f886d14b219a433f87f70e82154c14a86d28aa725b44558a32847b21b414f86690cfe1fdc3e390fb0d2618143a0855310420e049d188010ece1ff436a87d10cfa0bd411e82951f4e424431b899d132a185c69784d9026e074445d423d8cd219fc3fc865d12ba28b436585050479154e334867f0fee1d042a948bb8ba63b5a2a9c67d05ea26fc45d8962853f21b462e829f0cfa0bd426c85d3225e3b5c09b8a7505361c9214fc605053e36842a98a8e853f21b4334867f0fee1f1c87d87f50e961d043498821145a232426c8a25053e1af47f44aff8a42312252cca590cfa0bd460e88bb89b204dc05385d31dae01dc4328d9c90db19f417a886d03e619a43498aff13823d0c2e98b4311752bfe334867f0fee1f1c349860518ee4e8a4a0c08326224bcc7e2486d98ba19a433f87f50e961fdc3e3813b15fe21b49d188c912813176334867f0fee1f1c62e4c9794121d04455895a92c7289c455896298fb04ac09491529463081487b812b025224cc8a94a299f5628c214fca2b053e28a211ec6690cfe20043b381d7067a19a433f87ff0dae04dc11e8153024609549258a2e98ef0b1c64a8c6f8a12307a635c741054a3ea2630c693183d317656593a318b73a145444affa61a2bfa62cc61905c9315e3de8431019530b668a8c0b87a636722d7c5af22852cd60eb8c0a937f2cd445589be90db21b45474553829a21b42a94b7f93861fd20b1c13f028204640b149db96fe276a410cde3070215b441049c19382075c6c78c2c901f186440780ca972720bc5c94c558cc23a8a628c66122611ea618f87a89207035c48142618c7a09821bdc48106f51e3e301878e96ef158c5bb4c4f839643aa626c6092729312e3498a98988f00bc6a74c45811237da621c2e11ba530f625c8d4c924714044914c3b8cc244a2376c4c30dd923463308ec0899b197c26648c380be448234cc5c511a111be309846e84c31a6413042758cd2230a011c2750045002e0dc800a86f70dec7214007837a001a61cc6611cc5216e34b885a986f183c6774b1b8cd62c6a4e1c2a51385154e34287f50e96232454343838706154c2b749c1938207744fc4c0b83ba2662436c6850fee1d043e386930aa221b487d4b4f8a0a2d3a603cfcd1faa0f447ee4bd38ca2134a4f1d04908ad235e5e989e28dd71bac21280cf24c2235a602c659061620f2601c62b213524b64968c1e9803028c02d4bfb8d02152a5f4c39709bd2f962568458978b02840d849a9935214145e24be392ee14245534bdb97a627d428189e297a714142858c6e93fb32844fe850b18ed2ef68208ef8975b07ac83a811111ed2e9634b86931719270e3a590868f43)) (q (ReplayFast.packedGroup 6 0x59c18a867d03d61364179801705020a740778bad035a0c7c7cc827b83d63604635827a903319a433f80b5073a19f44cc84a51092353447f88191525266642480b5073a17443078844932b1afc81148198ffa1e0405a838105ca206459f42e58ffa1b543fb878d05c9249e3058aa0908b187c31086771bf24524991483793862a621a0c341108a0e7405a89950cd219fc3fb8837134e19f449382f314f626644a149a78b8e2d324cac6850fee2a14556897718aa2a82493c2910cd219fc3fe86d50fee343c49389950c72124413a897e933310041798b06932b343c74c8c611531249e32e89271606261462a8ae4924f26645a88ea3153120de3a086691a1e29b450488a7106a048c34a8693106d206624983df103209541298f5e908b0d0449384a5108a3ecc24989950d36269c3348c6e932b19f44b8cc1f05e63362422c6850fee0d04252865d130a2a9c56b8ae50a163a8c423848f1606336467080b51a9a3b0442249279a1e212433e85d11a46343a47fc60b151920de9258a7c8ed709d450546c396b205644ca45378a8e3d0a1a0c4d90cfa15ac17986c3226645646358fbd0522206434287fd0daa18dc29b85570c2e312c6eb8eb306822d349039274868319f417986851f7a0a4440c91330fea1d2c8ac8553063e2ac421383410b06249c60f89b1134623244ec45378ba223fc70e8f9107963f54255876b1f9a42646ce825118c614da361cc4b1f7a375c33e82f31d661b0c7e288370aa62ac44b7cb43183d20de34287fd0daa1fdc3ea867d0ba233747b88fb91b3a095466a897112de315c41b8a5a98973ef46eb8c4b1d5a3a927e2d09901064bcc079892306bd1bae10186ea9d5b154c4368c1e9d4b375c54c8c351d4a0a447728a969d4b19f42e88dd718963ef41ec8521139648c47d68e55213203447568a089baf19f475988490c1e17442cd8ea495631a5431e86450d2642bc4fa490f8ff2432c3fb86931d46243c3e04a5999be375c3e048d798ae2ac241bc61914b22b821ecc67f0ff220d40af883711ae24741ec89d8906f19742858743106e27cc30c89f49f7b182c546897f04ea2a824d9c697136520562a584c1102a23ca7dbc8bb10913ece05c876d183d3ace0b38eb3109230566a68ec09123156460a889097ff0ad45ff4eb382ce10ee42480b50cfa3aca172c43b05ca303e2028c0e861309941848121006530562d490270f29303e30b879497ff21246a687c887b7305460783db17fd3eb62e8858e87b70ecc1ed4fa98c062ab27d3c60b156516ce87f85b31f431ca420180a69f3f3b8c40f80511bd13d167a28a209bb7463c6ed4f97a29618448454f698c4200926edc6a521fa376a7a8c3310d013d2e06784248403438c100426d8abe09b27a2c295159d3d0620a80d29d83156430786770c423b041364f1b94260b9450c433b86764e8a77cc98513061f644c0426384c6034a771c4d1117d3b76314862701a53a9633b860f0c4237e4760904919712e2e5c58abd191a2aea24dc82d093624ba62cd13d090245e25c6cea51ff123b680687fd156e23b45594b8b971a2e1c5c08c5917153b26202919a9d7b17446434553896e272c2a94d238c423af46a68d2297f3195c5fc4a3b8cce28ea760c0250f2a171c1429290890318842af84809d7b0a242e94eb98c12286a737c5c70511347e4ad8509143112061e084810ef6347a646d00d1cde3e9a1ccc39901692f5e24887d88cdf19bc5e0866b17ad19be336866f1919278692389e09d6b183c1248d4d20d53ace1ce85d098df31bc41a850712fd3ac67938eb5029235a2756c24b196d3a96280850714d13a7619492609a6734cc0124e858c162baa740c60b1425363619390649afb0a5467a4c779b1a35f463b4e7d931a14245824c2d8f4a3de2603cfd51f9a30b46034e79a1aa18ba03fc0b700fd36266c480a69ceb120c35c4de79bce00ca4eec493091e2772739d25b0bf939a64c8836f2335398e9aa936897fb1a5c3498bfc9cbb492c1fa84de873f0e7c9254d33a4de13e2143d077050e0cd401890168a5714ac740406d948a013c03680a508ae02fc699437580720dd240ac6b1102a17da6f3cf351bcd0fa68a583e90065391632e8e449c5f4b647174dd58c7e37526eec54d1bb934e60658d3910c1395e2a7859e9c8b1fe471a86ca9c870ccc2908a750662484478e47098e12058271dc7190bae447255cc60915711bfe46586ff200d38d634b8695156902ce290816f016534d633b8d3498670e0436646ff84ba055c37f49c79866271c0ee89fe9c5f452c44049c79866271a70ac3ff01a534d62af92810e3216ea222cd430a7a111427b4d198c122c22470c8e11a6a34626ffc9e9076628026fbd27103a248b26f8c55f1cae41942fe4db59b6a11726f4cde9103d26f62a389bc9bd302a405d87509b9305b425e842109f90fa61f48dc89bcf10841bf4ddd8c2246f413385f6986707640eb8c329baf1414634c50918d1375632f8de69827304c6a84bf38d2a1a5c5f94dd3837e3c6a6e4c419237936e62b285fe9b2736747a181491dad2b9e305860915cd243604a808f086e24325f2c08f012a02dc0628be48bb317649694d8fa2663d126c4c5cb18c5361e2728db891c338d40a588e09afb0f5c1ea8fbc94d7124c2478a6a86bb155c1ae4d57890e349269ad1451a69354e308845c9a9f) (q (ReplayFast.packedGroup 6 0x290c33f87fd0daa3c6a172c2f31b8509ee02382fd095609ec11fc04705fa1afc33e8327063e08fc17982e5175231642e942e5808e2b9c33e85cd051233745c68a4310690a2653d85cd05ca42844a1423f863e030c19482870e6a24bc29282f3047e0a2239ac0f124a2143400d8f9884f7011c17e827b095718544ca427b8d7e011c17e88d5062a19f413d8327063e030c179912f09561ad4294878b03ce0d7c03380ef035a13c40ad87350b9a364a39ac8e511dd0b962e682e489571afc897867d05e6011c89e8d250b9a29ec3288f911fc23b5c7ef84f710ba3f5425584cf15e1189671e8d2489c72d0442642fd864a0bf2213c8db151d0bf621380470e6a2b9c2718da114da282c33482fd0cfe18940918a548e6b011c18f8ae7109e1cd43b58553168628348268a0a909f011c573831f0e6a213c5068a1d1426256c34b850b11a1213e39a876b808e2b9c6d084268e6b011c57384e3863e19745428a87151a25d4806850b09c5191615282a7146d189641a8695142d109e1928047084e2d0454a8ae718e620d432290af130d109e1928047152a1dac39a831f0c4a109c453884f108e2902427c6250e6a225442748a78aa6292244ac8471222216a427cb31108e2e223b5c325008e2a5418f867d084e154c5d484d90ba5109e0238b130cfe1fdc3a084268ddb199c868436b8aa218141b546ab8fee1fd41c08c3a883b20b420e8e148bb30764269c6850ffe1efc483449b8b9a100a130c2611baa20d2213c98711562aa21edc76b14110b9653d82508513143418d86ea842f3d84726404785f6296c34287f70e821fe40238557051219f417282f70656085c10c8d0f05360f6c5a685910d4a126c49c8e450d560cc4199861f1686109c44a8091003200ac97989bd078a21dc4864427884e078c269905b114d134e33d8557098e22f409192f302261bb415182bf0b5249f454c85d9173d126e1ed82fb14b61a143fe86d5008e0a2433e832b1a1e4b641a08aff09bd0f6e17d8a5b05ca011c2ab82890cfa0bdc1958d0f05360ea41ca84d321320f6c048808f0982131445e849b0352075416f930b160e213a24dc8f512dd0a2652d88491e1a02d4310894d05124ad21edd2d9096e38fa1ecc29514190bee17d839d016a343c1ed83d90276011c24d868510321fe42c78679116e1a143fb87410276126c623924b1102048c1f582a305620afc3768a99080a21864308a96908b0e541d492d9198a211217dc67d0ba23edc1ed83d90276343c02386790d0a126c3fc82fb07520e546628845116f24e43554845988e454c44046ab8cba273460f43db89b21974172843b07b2011c19586ab0d0a343c722884507b619f498581d5116e02440478b9b1ad922de40c8fac908b1ff436a87f70faa1fe4687884515861d0c62b8c26914f1474804454b8d7a1ae48fd854a87b70e0434287fd0f021fe402383d908761aac1728d0f0cfa19742e8909905ee0f6c6ce84c52616052c73d46aba5b212dc53a85210d5613dc198848303c50f6e1ed90cb158d211660b90cb18511aae53a8d81066247ea06ec0dd20650f66474843b05ca19f434283d9108a1aac6088340908b0f6434288e908760b94023867d108a1aae35588a6908b0abc33c884511011aae3fe86d50fee1f5432e88d711da22dc1ce8a9913fa1aac92548ed8ffe1efc3fc890f2196324c6148cdb13e90f66474843b008e2ba41958939183e2cec26c83d891d310ec68748d7916e3ecc0f984a513fa271460f848f1995229e66f865d0d0a307c45387f6916f1a4c46b8c1e87b70f6c529484586fa1fa442248a794b2276a422c2f71029068e0d184c69033195463e84c6902b19546f046eb9f3223a4143450d83d60c5445b449b9a1e126a269c557129a085c10c449ba5b223d449643418dd6492a10cc2b10431085e33d84f504d6406c10b80d109a50bee7d6865505f6131a172c325008d0a1e0f58bad0a19011e02382870682270c09d8ba51252307c553850715410a1e1a08047109202d4143849b0702249c1728a850d0a1a5c33e865d0fee1d043e090ef137e048c72e46278a0e494a172c68517020b945c3449b816a3c3418988ed13310a1e05a83950ab23c343078341008e255c35e8845263a297c493867f0ffa1b5424d8e69050e1e5430b86290c4e18d40f1848b1029126e307916112ae148425b881881c31a5434b8b84808f011c07083410936229c3348d0f027624e45c68834939b29f4283850115c5229e1a0849b008e0384687813b0cd2293c33f88350fee1d044e6924b0246229c5d149cd8cfa30424ccc3a9072a00cc262816918e1011e334867f0fee1d041a0899902ce27340f583150cfa229c09190750356011c93882f31a1927363348999139a038454c8b9f055527361a0899902ce19f413d49998cfa2662476c55917fd206641e8d330332185c69540e181c2270c1a0849b0cd219fc3fc865d1a1e04ec4e68a7d10322b8c28088349033141c41a40e18682126c4e188190cd219fc3ff87bf0ffa1b540b3813b15622acc55b8b8b11da2e5c30b850f01c12ac633484b70cfa34240918c11098d270e1a0849b138529f657a90cb15c9126e05a839d0cfa212460a85d084f709ec290849a903320645464a5b873a269a40cc6691032296c54c8167191a19fc3ff87bf0ffa1b545498f6f0cee2a5a52dc3411387) (ReplayFast.packedGroup 6 0xbcc1af829d014241ec0d8815720b6048c094812b099a061c15180e9043e244454388c9151d03a651d82ff11b22892065c3270cfa15ac06582270511032e0c0850d062a1a143fb87c7132a1afc7f483290c02458c21683370c6a4e5493380cb024606ac82d8dce819701142a78a5f0ffa1b543e885fb0c323b943c7880f0196167413980e926ee0a5c39e87708c6b1fd43a587f70c6a2c745af88c9165918d63aa874107b62aea2fdca991a122af22fbc5f71ba63a5a2fbc1bb037a3b522bac5290c564bd2206c2c92502099401942cd881a184494085f7059a3d022b4c82d125e33e424c909a8a1b15ac13044cd8d0a0dac3fb8a990f8e17042ba81230702492c40f43dba1de20cc3a943038dd61432130c2270185062670485991c4d0606130818902ce18fc0c083db04ea0a9433486110cbe19fc3fb87fd0f8e1b5430484cd13061a5441a86ab0d7a458c4c084b30fde153c4c483031cfd1336308841b04c637e41c08c4d13110f6e1ed818104ea18fa1edc1810c7e19a40c481670baa098433f8de30fee1fd43aa874b0c1213341ed88350bf615a44da910d200e0ab43ef86d28ad306240b3856904c117ee0c4897a899b19a433f87f70eaa184420d8df90dfe26e46198d8a830318fc33481890cfe09840b3818112ea133430485fb0a0a2a422fdc6690cfe1fdc32f87c10b971a5454844cd8ffa1b543fb87c70c2202cc20d8df90c12098c1c08c4d099a14245b842638836184483790db2116122c07886350c2e42f43d985fb0a52098a0c0c1890c7e059c13089750cd219fc3fb87550c12172c75d88350a0a2c9c59b81811195172e334867f0fee1d5405985cb0a121bfc59445cb8c1230cc2e5463f950a25dc304863f154a14145528695183d18fe0c4816704c202cc5f185d88c0b188469a456fa0de436c24f917283130c7c2b781890c0a1a4c31f866917c6307a31fc1890d9a15bc30286930c7e2adc84a89788d9b30d40c486050ade1a4c4ba90951525166e3338669154515be18f859b03121544349865f0ade19a4827456f83121a4c3028c1f12ee2a8c2828f4f154a0e042b7459b863e062461a8e890c0a0e04349883512ea1414548856f896e492c74e883c87b71a544d941898ad606242b783db0fd61e2c4c58b030246142460f85cb116636421edc2610d7e184491086090b36106c1ed8df90f96297c718459b9c6a1aac60f456f8312098454c86110d7e48843048261186a19fc3fb87c707b63c9437643db896e106c36688c7070200b46ee856e831315ac0c483db0fd6368450f43db84c218442cd80b31c6a1f8c5f883db12b506261308a990c22166c0598c351d7625d4548860903111f265808aa715de229c57a478b90be2ab2376c65f1c6a1f02355c6ab0a0214144c246ab95ea14244c144d38c22166a130c56b04c208ec10d8eda84c3134c74c823b04361f2413044d38476086c35587c909a60982355c6090476086c733884f04c1134e2a9886c8477011c11d81db09a631cc35544d38476011c3768a49116e134a376c0470476076c355cb5313be1aac4a344d3808e08ec0ed89df16a609d45d841db808e030c11d8acb130e076c30580470476134c639885489a7134c11d80470dda22dc52446ed808e08ec269860b0dda1e2c33388350d2a2bdc45bc679069d1e2e4a38b5c8ddb27a433388350d2e0cac4db4525856a1e2a269c5250dda182c09384d28ddb011c11d8a948a4b08ec023898689a708ec023885f168e342a213c6bd066619e476e86b90a4a20c211dc42704761bb4355897f15ca14242e58d0b0702048c92584d28ddb109c54646ab808e2b9a2ecc5cb12da342a11dc4270476182433c834f09a72b8433388b6884f109c283850b047619e44c2834f1685109e30685cb0702011c1c280a7084e342c09184d92496176435586ed03b7076c26946ed95de1bb457a46ab81862b145648bd7158d17664c284911df1109e06180470c1a172c1c280a709b217645488695084d17664ba8381249617640918b350d0a32a40c987ff08721efc29d8a928c7f19fc74485510d5518f62af8e3e869f272c14fcc05110108ee1a7863d047619a433f87f70e820a7c546423b84762c521a7c63d0c1a368431f8e9910da154c26c834e8c7f183431e85cb070a09846d08047014e234442384d90c7d234602389108c7b284c30680470c7a15c4468850b058d234631e860d11aa172c6858381070a048c46b8a0b108e1a5405c88d12496136453c48d792be492c423869512d123560618a0e8c7b030c023863d0a16257231ec60d144e172c1c2867d1446029c42384d90c792346334867f10021d9c846463f818619f42ec863d83e60bc459a8cc88bb32ce42ec898e8b9719744c9863f0c7a4b2a1a7c5030a16183406180470cfa029c2e5838501b226ac4f98521245a27ac1789271069d22de5a190d115c5229e2a78820912b248441a8665155521564fc894716dd1f2630487c8909f2d54285899c8f93182c5a9478b8ace1f223b5cb7f13b508662b182188e6b1404533437b8caa0dea26ac3a310a912ae3058e9e874330f446f42fd8cf61352172c337122509e635e827885630ac41d0427b959a3892061c325018508fe24192308187011c17e84ab047e011c17e84ab008e0bf446a827b0c2e19f43108629063e030c35b82e50e6a0a2617982888e6b)))) (q (q (ReplayFast.packedGroup 6 0x1e601a89ab13323e3406a86db0f2e01e424a863116ea10e47c980e51f0d03766b7803513323e344d580dc8003021c4cc8f8d1f1e119c4d589b5001600041f780dd1f150fbe02f8d6f20920fbc7c849b5935626647c680d5017e26ce3cb8495087226d24d5cf9113560f3c46b89ab017e3e4c4d989b5a40e3e1a4d9c9991f1a0f5c6b780f50c623e024d5c3cf13323e3468a8f8907a242647c349a186de057421283ab1efe17542c392731eb52676396814b222a39924c5c0bb1ade262c794499981ee35bc07d8f29132702ec4c5c14b13131cb48568e6493031314732497fa0d62daa4bdc65f24b925e635d8dca88eb11d409d40b181620c5a4bbc02f119a492c211480985ee14da3d6c5110a02202496d87ad03aa40b24b7c25d1d9213b24b6c6612591110e22184db0949048632a8657024105de6f481768a770764284853a92bf00748e2494783ce034a49dc12b201124b67b98b0892532c247b98a9a92430c5480543a7874e02d43934213842643ba3e5c6730f950a362ab85c50ce6330449d80d1051a0f14680468d824e07643464913994e029a3e4c7c9159520c630f8333106101fe00c807e92230b44178490f8d42117a486cc9503ba221662d8aca85cb221417281d9185d23d65468da1142509ae09d826a91df2f3c26348ed8196059a355c6ab142123a6773913e91bf365c6cd84e51a7910f664c8bc9046629fa04bc0970879236e3098cea831f063c1e2483988c620e428b48d9817a02ec19a48d78b524a7a06dc0db0ef1235610d8803a1ee011a231c463085e200a468d1db1341231e2a082cb09f122de14a897a91672854458c295158922b6310826c914f020c04080bd266922567268e2490cf446432148619c9a108a42fd3291a2d215672c8d59028e3aa2427c5f7079120ce02f80651b291fce3f98a62903f467494f86b88d471a8c7df81af0382219a286c12b0a190bee17d880f8746298237ac20505f5016e02d800e8a6f194429b448989121bd2238cf8908e23e3a3efc4c31a191f2e2e286908f930a5450d47b79cf2394a3d9c9dd139d1e2e82a8eec8d9b19e42bc86cc8ed7278c63b473d90ba252c85384568e7711ac6c047398c1e255a392c6950a2212aa381c67f0ffa1b5469c44ef89de14b237fc0510e651bde25b8e93140d1bb62bc8818826b081c09a445b8dee131a116c22d08b63a32375c66114651b361d484c1072a177a274c4e90f6e20aa355c21f15151a6e3108cb886430c84858463f9532087c50f46359d8a2a4230dd0a91d9d17ee6da84a48b4b16948a045f78406338a0dbd0ad036d170e093898c8b73080c61e44299c9a10a22b4c6a10d4a0d7a28fc12b1836131a209c51f08263c721cfc12b073d154633a85378caa19646b14527a49604ac094914b1bcd0fce25c83f2893f2dfc24f450d874a3002266c17d09d1127e3b5873518d111fe988914f01ee117a235c3331ea10fce1c982c9083233921c6c61108320e3422b43db8e821d541ed439b814633a2156c0a30735001615680cb030215ac33e82f502ce136405385d3000a227c6ce8537029244bc76b40058c223d1c0408c6317ee41241c990a719160012197cd2708ad0b3620c8032855b032c0b38181055a4b641f942ad819619f4304856b044e0bc415685d308d50ab606581670c2206041cb908b06d619f42b582ad08fe17342af832f059911fe065867d0c1215ac11382f108d733747b88c1f192a140423542ad81961a143048167055a157c71d86210cee0a72235c29b1d8a2b1c3928a2e87e7184425b8475083635e441f924302d6452c1f986b120d90ab63fa87f70dda0ab4548850115250ab634d87c90a022be41568ab486d7127c84e429d8b860fac2dd42898a52428a0f7cd830ea1041e0958ff481d340246d140cb8a1a060435f89951fd2032c0f588ad0ad222c429382868197060406581e70a1a1afc7f4857721360c548b191ab068e0c9c0f089950cfa05040f78677180615d45a282971a4a24e4242859b01d22fa422c40e98cee1a143fa874b030210b433e80a30342065c22a8bf9098e003c2e185b90962137c0fd823107620f3c39d80e9020e2a643818aac83df060428683150d7e458c7f480cb0d0a1fdc3ea87c703c205040f385772136118411791ab068e0c9c4ca8601066e19f452f84df079e0e5c6a382890ca21ad435984c7024604a40ca81a10bf613340e485f7208a116476c90fb008a101423f8061177e34fc0f7861b08020a746818860853b1ce47da923d1b090a260c080cb03c2143419386bf1fd215dc33e84df1a8e0e5c0f3909b052e11640658181032e0a2214bc1f51ce90a260c0850d0d7e3fa418a91630196079c2bb909b1dde24e452f86850ffe1b5c3fa81e102820d1c0ea89950c0210b433e80a30342115422684c7001e12c426f81fb079e0a5c35b8487053a0a2437d8106853b11ac71c42978302032c33e850d0342265422a84df079e028c35f8fe90aee003c0fd84c70962113418a91631272079c84d832703c22d1452f86850fea050411791ab068e18042168d25090a03a41448789020e100439d428992722a643e48ded1129041e34287f70faa1f1c32f855106d643ec92687ef008a041c838836506c63f3a074ccff1cd9032e2868181062a1afc8b18fe9132a0ca406586850fea1d2c3fb8755064e15dc300867d0ad6) (ReplayFast.packedGroup 6 0x2c03781d502963994396810f0e2204fa005c06f03aa1cb40e780608003000401f8e06800300347c780011e5226647c6853108ce26ac06a8057092a1e64372809f007a39940008f2900a602ec0bd817f0015015e4cc8f8d0872015c7c3403d93323e340068f8f00023ca429884671356035401e818500c63e1c02b8f9b0135015e02989991f1a02fc216843326463e2a000c0571cca03cc6b78001028e01e475b405780a600347c78001081e3bfc0de805700ca082c1124065817602f405f91431c0e021c0798d6f006a03e47c089991f1a00347c784671356035458389531a6e1b7413b82730dca3e4c7bf9061013a03947c5405781f202ec05e80bf2286381c0798d6f135626647c6805500ae2c1c7c38953220e47ca029c00d09c248b4000805302f60c2a029c00101aa00fc70380531e5203cc6b7806500f23adc04c88f9018e3bfa04cc035217e1ba404c40c781e635bc000830b032a051c73240798232475a032c00d1f1e00040de81bf1dfe3adc170927080a700fc70389991f1a00347c78467000226ac06a81d50a62310c75b80631f0e051473280530e59018e21c8f9b123501863968119027900fe0008c4301da03ac396400d807e0032029c3f725e50036006898a8087010c75b400d817a02fc4cc8f8d016e4534006404d9ade010e0a38980801705cc77f40018002002c01fc9991f1a03d4006cf810d6e014a005c0431c0e26647c6800b1f1200044d580bf017a02dc6b7800d1e5245340268f91007e018c0308f8680c7086c05b80bf017a3ca48a68f8113323e3401a89ab06c61eac37390d70ede371413e83890c6219ac72b9265253500fe7c08f5b00c6441c01f406187ea161c053404d800202dc05f80bd001a3ca48a68f81085a010c70389991f1a00042198f8b208618c47c99301259900360ea800c8087000407580ed001b3ca44ce8d6e8017000405f8f9107d616b48ce4001817e00040058f891f220fac46b83cb17a6414a005c9991f1a3e3c24880bb017a02fc4cc8f8d0a623ca48a18e0701e635bc01a805f01f23e0423389ab01aa1eac37390d70dbe26cc4a980630526204428a8dc507763e1c2ca858707ea173a000cf8f00023e240068e0700163ca4079804301ba3e2a021c0f31ade010c4cc8f8d08ce26ac06a804d092a1e6437287aa809b03e47c080f31ade021c03289991f1a119c4d580d5017e02ec216843901ca3e1c7bf836f04e610942ea804d21c2445c3789317037a3adc8f48efe809b09cc1b7806504be49cc0fd8f5b0bda013406d81bd037e3bfc08b8eb6809b1b7c4ac89b28017010c043806513323e3423389ab01aa02fc0dc807900161bc43cb806121c212546b7842d086610e407a8f8b1f0e3e040268f9107f2268203cc04313323e3423389ab00c235bc07a8f8104e63dfc03c879b0f32435c3c286e502863e2c1b38433018e11b420484cf1dfe138475b830d02f1050e4cc8f8d017a17cc072803f243a3d6a072c42d087205741b78f8680f326ac4cc8f8d01aa125421684331f2201e47c5406180de07544c940439f260f944cc86311f1900360008f891f1e26647c680ef1f02003402180538c623e4a021cf8b06ce03b479480ef1f0203ac6b7806513323e347c789ab0c2e010c0298f868087119c01d8463085e32c43cd8799008609543b7878504e60e2419d8dc680a73e2c0768f29037203bc7c080eb1ade26647c689ab017e02f40298f7f04e61b3c2ca862f1f22466c1fa80a680a7014c7c580ef01d635bc4cc8f8d017a0184031921d0452161c61b40639ade2c1c1ba8f5a80c30d9c4cc8f8d08ce26ac05f80bb017a1b6c3ba912b076e1654267862f1d6e1acc2f88d44801b03b479481b901de3e0403289991f1a119c4d580d5001a1b6c37086df0eea1e743bc8063092a18c47bf8361085a05747c9400d81da3ca40dc80ef1f0201944cc8f8d08ce26ac06a8061092a18c42168f911f2601e47bf82730ef2003486b806280f3057440985a71c9900360778f8100ca035405f800d06c61bc47c390e100a60fd44d04063935626647c680ef1f0218c47c9846701aa1254216930101da3ca40dc80eb1ade02fc05d83b70fda133c2ca8eb710263dfc5d087b10a32138479b84230cb600bc33c814280c303b4075806513323e3423380d50f2e01e40778f81017e09dc1398f931efe17cc03084250d663932030c0ef1f0209cc7bf82771f2603ac6b789991f1a112c6518f87160e018a000cf8f000203947c5806107cb3e0407c80f5131503964cc8f8d08ce02ec1f7879b0f321b7c3b787850dca03947c080ef01f203d47038f29086620ec4c440e5935626647c6827704e63e4c7bf87831c0e145c7c380e513660f946b745178a2e246c27084e502f6313c77f49b396ea254a3c1c0eb1ade3e447c989ab13323e340728f87007610bc03183651b8e0e2412a833a87df26ac4cc8f8d01aa1254219842f1c0e3e1c0778f8104ee0fba000c9991f1a3e3c0008e0701d603bc0768d6f1f021e0c31880611f263e447c580e508c63e1a3c1cd6f00be26647c6846701aa1e5c03ccf9d136a1cb2030c9991f1a18c47c992ad1f2100064cc8f8d1f1e119c4d580d5017e021c0008eb700c206fc3c189b2800326647c68f8f08ce035405f80bd016e000479480f3245235bc7c0805f00f23e744dac7e91dfd0fbe7c980e51f21)) (q (ReplayFast.packedGroup 6 0x7b40f283270c3e034a06dd0f51b6e131a06cd0f51b6e058a06bcd5b074624cc40c40d589920c0c328841c80cf1afc3108327227a19dc03340c79d4e011a04fc4a12139026e33387d91b760266245840520e501ee0278111033604b203cc233000101be49089e121ee015448040678aae183c7b48cb919ee1c64479906518622f4a032c05909ba0eaa031c665169e167a030cd9f04a63eea02bd1271b3d014e0e28d2c809b186414a87b4808b0f8c853403980a601143048039009a089c14d82f71eca0a542b88a88809b15c45044039910a00e414a8a15008a018431a80530d0a1ff43c0804d192a221401c8295044e015c11d8a13096e13641ff85d30d560bdc1c2848f1f9a3f741ef84c5119a151c09e936c80af0114029800500c218d4333804d192a221401c82951412210c30484b709b2015c2638f2d0ba61aac17b812325e6301c6848bf712960f1470b8a0c80c3014c33386850ff21fd40268c95110a00e414a8a09108601143048d750d2a12cc86587e311ea141416384d90ba61aac17b80571f9a15b46288a0d029a3fa418986110a8a25041974057800a0e0426083a5072603647448a1d0c7a18fa026c88500720a54022860900a635d450a804d0c6618d2026c6830ffa1b543fb87f50cce14bc14a8a090c12013450985070bb10136304805701b23a240268a1d0c4218fa02bca09070215b402b8d1f187611d450640578c12015c96482631419013606c8e89143a3afc31f40398072011437c8a8e807301341e78053008a18243338cfd109a11a433f87f71aea0a6c17b8fb919a2173420083f507d616546c28faf1f6220cc01c856d06c60ee43bb877f0dc245ec10f821d10d21b2409884b51d8e1fbc3f4810d1e21013614d85d30099015e155863e808b1f2414d80450b9a013617b8fb8808b1f24026829b0b2a0bdc7dc85d307ea0fac1fd83cf1f5e3ec47da804506c609f41c58776809b1f24113829b0099014e14d82271e8a24a4026c2f71ec9010e0f1803f851e452201bc995096e00da01ec645057d00de49086bf006e00f483d81e7014202f40218227007e0c9418a81b10246055c5048645057e1cfc3a590e705fe28dc8438a4c80870c94020c24b0cee4c8201fc611007a02f483d80a103ce42242958289124200fc07e806708b2105c27980411ca61edc1a28ffb10c60f1c6a54041864a0a44308860112421afc1a282510b9a4bd430b9271177224a447684e2807f00f418a81e7014214ac49086bf06be0c9401f894109ba0bca01fc0bd211232dc07f8d47231100f68448289213500de5ad8dca806b38fc990400da36e15a2005c543094d001e270842a8003001c7c6803f00163ca400080071f1a151c0068f7503e100360058f29000e3e342a380371c0e00346b7803501ae00040bd8041095a1294068846108f211dc23e842d1f123e2c04d83670dc61da420585d504d64b4a01bc0071f1a002c7948037007a028c02190471add010e0038f8d007a114c0058f29006e068473281471d6e0174679403d807a001c7c684a50083001c7c6803f87f63e4201ec00b1e52001c2a38f8c806f001c7c6800b1e52000401b854703e100de87e8d6f00163ca40e1803f1d6d001e01b800700163ca4020803d0e42010c6b7403d800e43f401e8f8900163ca40e18eb7038e3e3c267848b1a2a13645694043a1861ccc732801b028e04f475b4041800e43f40058f29000200dc0f881c31d6e001c6b7803f828e00fa01bc00700163ca400081a11cca01046b781471d6e070c01b81f70086050429b84c6808701740008cbe806f001c0058f29034a00042a486a7006e32fc7c34037800e002c79481971dfe068473280411ade15047c781bd0a9214bc0a38eb7038600dc01e848b1a2a04140448f89008601347c584e5107101360058f29000e069435380410342065c2268ee323562c1a021c36301c6119414c8cb1118609c4217891f22863e2c241861d1f25010687e8006807b001c87e800700163ca401e803fa186399201ecd6f007a3e1c0058f29028e3adc0e1807923ae00bc01f83eb1f2100fe0a0853707ae0f2445e80a6807b001c0058f29218639940a38eb7038601e41f081410a6e429c8298f90800f00fc0038eb7007a01347c3403f807a3e1c00088a4800f00fc703800b1e5200040e1910f028204f43f48e65004e040477f81830086014c26f85410a923e3c0038f8b00824772029c4db1255010e01e8f8707ea3e42020c2830906454201fc001007a3e1c452848b00163ca40208eb7038600fc1e78d151f220db403c83c9028214dc829403f807e05ec7038001007a3e1c4528d6f006a3e040218f5b160e4554883917a808700fc0bd8e07000200f47c388a51ade3e0489689b30dba1b944814041800200f47c388a5009900fe000803d1f0e22946b78f9100860fd40058f290002070c0f884db0282475c2e985d1005a009c4a6403d800200f41e783d7010635ba01ec03d001646ac794403d801a35bc703803f0ede00346b78e07007a00fe21c86e70f5500f67c08d6f0872010436f89b326ee3e241f5863111ae3e4a006cf9100024cda005c001001635bc0068eb7028a431c732400d8fd2002c6b78001001a46d48c78f871dfe39940be91111f1e00f41e783fd07da3e3423880e70a62018c87e8e06807b0004041400d801635bc000807a8017) (q (ReplayFast.packedGroup 6 0x271c0c089c0861340f40d942cd812a0b32182c5f91d2a17f217fc2bd15250bc65498b3503b2263a170c5b908550b062e18a9a855732540ec82c6853f0f8c8cb4299817a444a14bc69510410a4e46483db0e990a4618a86c122b90a3e249853a851b16142e7428b889e1292144c5f707890a0e32f86ea84fb43bc55b427b8b7201b213cc6970c7509de2d491971ca509ce0e290e484e335ec508426b960e21dc508426384662eba127cf271e5e093c79c425f80ee29e212ad0ed156d05f655480cb155d05a60b4870f229618440be40cd834e45ca060c0cd032e0302129c4cd105509465bd8424847f420471b404d8c06013211cd0810ff248cc15e41a5834a21ca0e0c5591ab500260048652819b070406642299f820c6a10ec6c712fd07ee3338dba83eb193c40a41bd819e06f2005c0fb001507a62b1872283c7297c33740098c4600220edc4350611073e6b384d4837f224445741bd81a22d120dcc1270e2d0696852828c83131244313417f90522f4208ac84b156d03fe0a38eec80cf0c7c03340fd872221c207bc1590ead03962ac860f003e0ea44c880b520ca39cc068842281ab07d43bd848881673a1c925407d85ae2382024d0f705ee0d72021c68f1ced00fe177800080431af4290807d0092008401f922d2462492c9528305062d00fe0108553007d0086024803f0a421af489e8b93004219640bf4021809200fc33b882f0c3e010c7e18b9300fa148406a80b308d6111c01040b381aa00fc5c985210d7a44f433b889480931484918803f0092155c29084db086218b435e913d0c3e19dc03e882f098a02cc5c98d551ad60394235833306561abc44a8e0120224c2448882df10ae1a9c2c28803160e3d146778a6481cb00fc07b80b3807e01242ab8677053d01262908115007e10c405984c501aa03f4602812d009212dc07285b281fb0354059803f01ef2e4c25b80e5807e10c431685210d7a44f433b807d105e20f40e591770d022d6c14540b38a421af401f913d086218b4199882f065602cc340861f0d5e4c2465040b38a4236048fa922c807f136c0598d8101fe03f403e882f01ca0ccc33c873b007e272c06980f7096e220417389111a1903960598d8101fa148407284d9017648c445c924a81cb01f417880b31b0203fc07e882f01ca034c07b8df71a19039607280fd01663604290803f0c5219440bfc4f7104e131a072c52100fa394c01c852114ea01f48a48651107a49bc27b80b31b0203fc07e802501c905e60c48e2c82df186458740ff8a4211dc23e8f3081fb12dc07f816f01fa30140bc86710cb505e60bc80ff0a4213dc2f380fd00fa05bc08a812d09d600e20bcc52100fa03fc7298a752292194441e926f004a00e207fc0fd016636040bc849901fe194441e844503960c14930417981fa02cc6c08179229211f407f41799b021484328828b09ed03fe01f862f229103f60598d8100fa148407e86510c9a13dc41e8477033a111426c86b304f212a207ec0b30a4200fc8a484b709ee20f40ce854b0bce4582059c82f0a421af405980fd03d2065441e84fb0ca200fc14b804281fb148407f865109ee217432780b301fa136c866807d0a8e0bc426284d9023221dc6c4880315a62eac5a589d72062303207fc0b300fa00fc8a480c1098a0d3c082862e81fb148405983330656498491640b3816629d433c882f01fa05e402140fd81660cac60286791c8605bc44040b38166136c03e8038816701f48178521016648c2066c1970b5d02ce29080b30d7a01f48a48651107a49bc01280cd01cb395492540cd81a203040b68368816720bc24180cd03c618bc21083cd01ca03ec07984db016601f417880fd008e08e426c85d1190e318c50840fd80fa0bc426c824b1d7a2882072c82f00d1033624180bd007e194441e8629019a178403e8edf13f501f6417807d21a601f4290831f1b02039407e91490c4a194419487a909ee05c49308cf9094600b407f926d004a25da07ec0fd01ca148467c86b3069d03f603e87a881cb360403e8521064a1ea407e801701ca394c17940e581aa01f429087a919f2272c192831f0d66265444085e702fd0356290923080fb1484192831f01a202fc067807d1b0211dc24c847d01aa3c7203ec6bd0aea033c05f80d10a420c9418f81eb08263c745bd82970ca2231c1a3834b005a006c12484d900fa3e0c11d80e483073d4c7a683d31ab905fe7b0842482f314a411f409989ba2bf40bc84dd01322bcc2808da68133137454d817903ba14040ec81d50d2a137426c817f189212cc288872513ca02644b9417f89ba05fc1898183063e140434a8c210d9639c43d6418389b204ec26e821b21be24a20bfc5010d2a1374365908102fe060c10d82f3125a0e740d292d701b220642c784011a1a048c8778b61171d069635283150b22242c40c41838a021a5436590811c9e060c18a8b9c8307140434a86cb2102393c5e08b8f05821eb20bfc4dd064a2b3a0bec6ad0bf105e626e84d9160905ce6b087e082c7136426e83970ade297204cc695203e02648624143885a076a08bc39d022d04c62428d56823312dc27c924b1d2635da08bc5c71189043604f8426820b436c25b924b00f620fa07fc27b23e103e632886590976186a07ac32505e503b67d2858c81cf310459f8be10cce212a072cb071441038e4948f7081bb) (ReplayFast.packedGroup 6 0x1444066cbc100f229da060d0ed170601e452640a591b6011a046c1d9198e206a045c1eb062a194432c84290116147418f8472811712ec0f58315098606ac18f81768113124430580b50702032460792ce810f32ac89d408599f601ae43688368027127426d84c3074614f430984a10932350c066801301ae046423740138c260e8c22e80550ba242948e38055126604a40ce9109195e0d642d380248007004c00187f700d5000e00180ea80d719fc3338886800721a43aa8191000621d2002c6790cb5000e3d3874100060014035821b05860af4091864b24960224046888302d62232035c0050006004c3fc87a70e821974023823b161601ac0cb888310f62232035c31301820214925816d1b9204ac0948435213e00ca002c00300261fe43c6865d011a021c1c08005008e2264441860d219610fc44685070042224a002c3810e82030410d820d00b20b0c15e8e4f02460a8c77988990c1e0e544378005015202b4189870118e232b418240058b0e0e741ca808d010e05747158e1d20921c7c0bc82dd0b01000e00180050746089a002c7410006086c1618123057a192c9258005098e12ec32a80c10c220214189931d044e035c03180510736041c07d8d4307f617ea031c6ad0819000e060861102121d0419b8003003a006c1d28b0b00c6106c0028313263a0cbc09580a30a1a350c35140058f4e0224046800480c71d041d28b0b018218443d38089011a01ac6a9804f2496001644688250a0a13b2001c0850e82067c0608611000600c401784b9059210642b2839306fe03a422b85b507ce1cf2001c0850f8e030404381b70c92018c1328005040a003c1c0808b00060aec2b9889881170214060806304ca003c044808d061a112c72482bb1df5001604280c100c6099401982a5011202340948111021e022c8618721000a3bd48ca8e9a800b030400985f51006044c33c8004811702140608265006604440848337002619f40448087188a37cc2f985f505ea37ec43f811311360b741b34063854a192400980c1010a06e404580a5039204448a580331006018c002408b81820214044808d01163c1c8de8111229502960608085082a112c05a800500c600cc0948111014a42ac05e80d2800b001400941b9854a19240098085040a06e40f7844b001e018c002c00511b907be046808b1ec60aec73541b9810e022c70282bb0005018e00980c1010a00b4292856704321034118889b0c2e018a0dbc10900261d0419b867d057e048c1028038833f196415182bf024630f41348434832f02240468935129205ae28184ec81830304009889d249a1f5c3fc86848183030444d801301161e3c44e40c181d61fdc3aa801302120cdc0b380c1065605aa060c5570026042419b81670cf219f4044808701160cac1988197117a4a4c17389111c163c0c060807b21fa34320cbc01302120cdc0b3833106660cac2ab801302120cdc33e80890116200c82d90bb05ee3c0a084c01302121a120aec08d010e022c715815d1c1d05ae460819111e1042643c81090026032c3fb819711321f54045808d0c06178c2a6801311aa1d040b5886e832f227400980cb113221bc2ac88030fee1d0410d816b9c9e21a20adc0670875042643c88690fee1d540c8831910e903ae3428013837221e443480130112021c0eb812703161c6c3b293751081004e4128013114101a630488231a0e3294258887c802706e426d801300d21aec4bc8109128a17a40754109802625e435d81090a0203aa084c9310a0603ae084931c80d3004c0b6813b1b920c4c04286710d761a9c2f584b706762202009c0850112022c0cb8b7b02b6004c72990d501d63c2c0b588d900d23bc40e48089011614e47848531112505ae19980d281d717cc11740d3810a034c044808b03923c0c8a180eb05ae34ea009c0890116056c0cb816b0392067c0098f090d6e3c3c0e98b7b0ce2021429681b706fa028406982810c623c020dbc37b0112022c32d81b705a23c0a0dbc08b01123c3c7b085d71dfa33b444d885d0b323c120cfc19702b605ac35b837b0116022478781d303922dec33880850a5a20fc210819f0bf2196c352851f0152331446c419f8112022c2af85671136217478285991d9a3bf20b5cb7b0ce2074c27788e482b7065c338815b045e17cc72983bd11c9056e0ad8197033e1aec043808b0d4e06740cc80031bfa0514705835b1bc9056e0cb819f02b62dec3388085010e022c72990d50396179c19a83b503de05ac70582d11c9a09446bc851b0c5d067e5bd86bb033e066c353844d0bc2179c0ad8e52832f19c4046808b042a0da40cf819b032e072c82d81b711ca3b0c73581451e650da604680891e2e0224046868f1e3d085635d8671010e02340458e0d045e311483b88e5042a0ef47148d1b1c3223441ad8e23053637ac2678e13116221621b3cdef0b3221746fa41b98372136c450417991360d9c043808b1c1e204c0bc4367811a021c71541b99126228443481b90212141c284882506ce1f6c3ac8191110625e443a43678d4a220c490874f1132493444e41b98d7e408c41280891c8e21d438981b886c7032c1b0c56b068b19f401c433b8a3e10d2197c61108ae117c05182cc831339b476381471b09006600c8e6080e724140c4407180e601c4508427d84fa2a4a18dce6310a9060617a81f31e86))))) (q (q (q (ReplayFast.packedGroup 6 0x248460c40cb806e364201ec6770ca200ec01b86bf0dea131c1d185892046127a01dc03d00760c5435f80fd119e00dc19280cb1fc619f426f8b41079e19fc41a80c30fea3ba479585010e960a948438c8281fb00ec18a86bf22c6098201ec03b105a00dc1308329064e0c7c3408287125e02844d7403b8076136434287f70e821fe418f8037079e030c32e803d048203f455c868d058e43b201ecc9504a900ee01e88a9064a032c58980a7006e197433f87fd0ff21f4401d817d140227c44f48b1b0e86280c26989de82fb22a401d803d064a032c589867f0fee0c4401b865d0d7e098426988cf1fc61f042828af6807719f401b8325019600f4589867f02fa1fd43cf87f7014e00ec4f889e91bfe12cc528403b8e8200ec45580fc80771d04455803a82c703f4120403d864a0c7c01b80cb02c618847f187eb007a19f4423817c807b00dc06587eb135219a433f87f70e8200f401d4163819619dc47180370d7e4bd418f85bd1682058c11887eb054226a433f87f70fea148c01d42a197e62d043f5883482c718145d4403d9b5a049c4c3403b8cba2d9c4cd90c9165500de01b831f007a098401d850f004219f434287f70e82058c3f58a5d024609f425782c705860a844cd41638042058c26f4037807a098401b8021098a0b7201dc31f0d7e00ec16f80bb097e00f413042df85be179484d42df883e48ac3be403b807a1afc01d82df05c3185481142df80761afc811803b096e13dc2248036807700f401d84b7063e0ca427c926100420b7633e8a5c859323fc8768fa6857735342e8867711590ac63058cc285033a0c6f18fa8807b008433e86bf0502011c40183a31242457410288170c26203c2ae83110246137c20083fb08be1a147b3917300f61fdc05e922d0e82091c287827d064a0cfc2578b07007a2572140c31f0cfa0ac4140924a856312dc15d852b12420c5433e82b1098a231474986bf215a281c8528679047a0bcc8fa8bbd1b250aee74991c685633a4c35f85850b0e408c8e3924a85030084608427f950601e45ec425584aa2a4a13acb21046628d20acc1d902b213a2100c201101501ce039863a84d30bec376880284870a943348de30436011c61f820484831a548d7423f8c820af44e442159412282c4ad8a15021628620f4c055140d06fe076910881fb182454a40238656008a052cd0f198500d66a18876804702942ab867b0d0a1fdc3a08803043600d415e82c30546048c44080fd0046278207ec6850fee1d0410d90ed1f4e03f201ac02303d224cc01a40238046155c401867b0c1e37c4824869a806b008c05286850fee1d042ab8803043619ec33e81e90746429437b8f83037e1c9c0198ce704820e8c309867b0dee429452280a10aae356c26388e920e6325c765847d095a255c01a41e98046029434287f70e82155c401821b21da19ec33e821503d20cdc68882c30c820f641a6829b05ee2d9467a4215910221140df41e98d0a1fdc3a080a50aae200c10d90ed1f4e1fe40f48ce71f063e7a0f4c65d062a2f748658bde837f19641518889098d03f64d88cc2814b0294011c3252042008a052c32501fa1a143fe86d5014a2a4c5468a891c062822052c0fd0cf602947418a8d151228244b18a8a81fb19ec4998613074603f405283330042187c19889fb10621a04904809f05c103f62ab88030cf62a4c547809b0dee2a42052c61f0abe00847b480a513f61e4c87b40a58c421e540df82df10c100ee113823a806b4b541d189e105ee1c9c77040158c264072001c0030029008e52d85c7006a008c01d855720ce09fc7fd8fb9064a3d1201dc5570b8e00d4833888b073a100a01ac1170b8e008c01a8c7b1c023f641f38fdd0b6e155c1f083ed0b163f34350842f0f9629c46438325053500d601185c70aae19ec2dd871f16ee090c01a83e7007500d61df85570b8e16ec63d860f1e1a1e5407680351e6a409a01dc5c71fba155c2dd8c7b1c020f842e38fd918f6155c2c58fcd09ea1a8421787890f9631fa011c0a50046185c2ab85c718f6419c01d839d0692343c2458d728077171c2ab81e918f619ec3078f0d067203b407e82b12056108c61b40238b8e029430b855718f60f041df85b707ce00047ee83cf0ad60b141f083ed0b1623147e68d9d0c02109401d8fd906ca10bc34283890ffa1dc43b986d5216a1b840118636814b155c05285c718f60f3c2b5867b1fc216ec38f888b07820efc1f38d9d1fba11a41f088c51f9a13d4212803b0f121e1c7ec420d804a174a0f7cfcd18163f520eec60b0cc2141c3e641c98a0a439c3d2815912de487a044c5070d9608fc04441b9a2ba173a0dbc68f10ed00460088a62832f2a440cb8a16833f0f3c6e684a51dd906760b5815c832f136c10f856b018601dc1e7819d032e3fec1138f6d05c6357a0cbc68f032d0676061849315e9065e1138f7d253235a2070c60b20b9030e0bc8afd01862b1c0b580e08323086c12d40e1846e1b4a061ca9102f22b540c88cb515fa0c9418f84d9018624840cb40c38186086c0ce8de30e9226fc49380e10d3d06768768de31709065e55282751305064657e8af70c1218d42b8417989ba2b520bbc1271a4105ae65d8ac682bb124c0ee8b1f0f761d9434e8d128213011c1d38ad91005041e2e688db0ba103ae549892505fd03a633c867105e5034e586843d02fe) (ReplayFast.packedGroup 6 0x79e0268ada834b022c2e28d670c162b4205cc08b00f2245c0268c530cea0774053895110e602c61d48395198a160203cc08b014e19c40ee807912a21a6465390830b8a1bf44b2407995a602c404586bb009a07746048ba718a601e43ae931d17cd02c60588ad303ba265403c40b18116029c0ee81a480f301345a48ba718a6042c4e9404d80f22b04026875f21e22842026c1e70162284414a8079009a02e43a0829b03da1f044e880a70ab22a2c87b832b043640620f6c08b199e1a3c66941e794220a5402680b915a22a2c305826e81632a7c03c8595142229ec11982ed000101e604580a703ba2654192912f00f21a3c058880f02bf47241a840b1814e077404588fd00162384262895f0fba164a03cc595064a29ec5088079153d01360ee808b009a498c18a80b0809b022c026867502be079c265415f814e022c01086f715ae0964102850715a102c60f38306809b2a7c50881dd011619c405386bb0d4e09c4560804d129e2b7489c815f0162144a0afc08b0ce21db41a7815e83bb0774053860f15b90776053861315a22a2c04581ed0172136c0ee8ad683db029c04586170c32329c56d41e789b6022a073c4111525022e56f81e703da029c56f81e709be1974045806500421a1408480c315a6008c3fc821b0e860cac0f280e681172b7c0f384df0d3a197403280210d0a057c06180230fee1ff430983a30116274c36a8d3913a907b632e80b913a232ca0f3c0a70ab2079c5458adf0d0a1fdc3a087f90cba19e4401821b057a0a8c440802315aa1d0c2e881ec83cf2b7c2ac88030436079c54f41ed9ab62b420f3cde3151507962e880d6837f22ac9a4828e836f00dc1a241b594122a2484b897482fb2a5c5428233141105de30785590cfa10ec2e881be82eb4124725415b856a427a089c02315f103fe34287f70e82011c10d82c9198503ee32e87c119863aea06ecb17164a1b0c46540cd9bc6249c66140898f3e1d2c1528297026e0b3c2cb84d680cb00dc0b3403b8c160222005c31f09ba25541a38ffb019a002c032919d007615040e2867101ba0c9407d828d00b903ee53d834b160d03765088a6b10ee13142bc8d45036500ee0668065007613748ce800b014e255406e81b70e5103763388dc1119a130419282b8819b13747298065064a15dc1a38ffb0762033484d848721aa092c081929d06861afc2e786a70b0a1cac13540d594d62842066ce5321aa019401d80bf0c5d019633886bf019a394c192862b253a0d1c3d48ffb10c61f2c0f680f303ce03ec2d585a9014e21dc1b880650109033619380cd064a0914014913b01aa329c1a38ffb10c616c41d889131b8221da06ac327019a0c941228031008213c401d8541038a18ac11e852c819b0c942a08347019a1afc3e581c500760b840f840cd8d7e0d1c3e588630d6e19c401d80bf03ce063c6d985610a82416411e8341119a0b2a01dc6bf007619dc193855f227a0c94310831f068e035405f80cd10c603740c78db281bb1dec821804081ab19dc35f8621063e3fc489e855f064e035484d40cd80761afc3108347063e3fc41a5913d064e44ec06e850f064a075401b811303ce3a840668a9316ae2cbc248860b0d2e335c84740cd9d42033407f8c66819b0754305873702b63b640668c3882b72fbc0bb89ec82271afc310831f1fe244f484d848109bd033633080cd04f22e3a066c661019a18ea07fcbb518f2042c4f240cd826e124465e403b8076033407f8113006e038e11380e28227033401d85cc81ff033407a40fd81fe36f2076ccb70429033601d834725be3fea042cb07042900f6066800102fe09d44c6810b155d00ee307805c806f00dc01d8085124200f40768613102e200c37a83a304f503b601e803b010a2484065cf832236278201ec325063e00ec01e815a81171a54379403d8076022c2ac8067010a00f4825801d0c26248433e86bf22c6356c1d185d112020fec6db8ddb05e6343437f845e8117021401d80671e1a156433e808b1ab6402402885d107f60052045c03b0ab200f4906865a810b00f401d80370d7e011c18f8325010a183c2ac8e731502085c82590771321021618f83250aee032c01d8047007a00dc076831503d625f4045904b010903b601d8d0f006e0c7c49c8325008e086c076859b106903b64368de31345032e01b831f0076011c6c690a5132224e4065849f1a1e307a065c0370076011c18f8f83062a00f47cc84d11dc6130c5034085932a40242c4857f098e044c96e403d810a03f401d80cb008e00f401b8315063e25f4194930324a21ad449740858076032c02390a50076032c01e86790cee00dc33e84d9063e05f44c883290ba205d40a08651008e136410d864f010a048c83e84c70b1223f4076417d8076032c6c6804681fb00ec0658047007a07ac07e85890ca24724263412d8406405207ec03d0cf207940a0803b0196011c0f581ed0cee193c7c1916d09b203b633e82f30ba203b476b8d9d025a051c73d40cb807600f433b864f1242032c1d186130cfa162c2c886ff036a1742065c6790d7e00f401d915d1f2a1afc19383290d6a2fea01ec03b0cee00f401b843b214a0c7c6c689911f06032c328867d09be3a446b240cb80761afc01e860f204500f633c86630c9e00ec01e80cb106a2354140403d8c9e00ec01b803d1006048c10d8cfb1e4a)) (q (ReplayFast.packedGroup 6 0xa8c14e86170c5a1c746a380a108b210145d980650e8a1cfc3e9874b00da2efc584406d80ca323c8438bd880a300d4002806517fa003c63d8c5f072e492c09184d91536014473e8d2080a32e3c4dd8b60801f003c01ac3970209003e00783fb006a00542e64035872e492c03d922d001e00141cb924b09b2173425b92d9006a20640d390f722ba1aa40f4403580ca2c34179850f12be0924000817f04fe1a4c68e90c3011a2632007c4b7072e492c00790fd00a2100c42e803480a312dc1cb924b088e00d603d84fc801f13640028df725b20e5c179800f0c26005402780d7006a04640438d92801f0014179806501c50016007832509ba0bdc002404f872e0fec5304005800a0fec0e7404996c627b43468bee800b013c1cb800509ba492c007861311b6012419f835c809f001433c86f6800b013c26e8005072e003c4998c7b0c262bb421580d100a24acc03684c70a6e0cfc17b406d9f06130c33c8cae80a3184c499839711b6081440c806c809f003c309855a801f13741928038800b13741928075072e184422b84191666422c00784c7009e18f40028d050bf2043c17b81f4800b10641cb8611211602a42f78004801f130c3088b33072e422c0668051001e081c40440cd8caa236c01c4075819a041c1cb84c70ca2137430884570bea17cc59990fd0632442c38c88db053a01d424d4107872e131c26e861121162ccc083800f007201441024107841e2022066c3970c22115c2fa908b1666106487e804f0986137431e80750806442c08340a98cb20dcc6624075872e0f9c514404ba15a04f425d84c6806b0ff4599401381520d3401b81b7006a033409680a90cfa0bd4009801b0752015409f80750a8e3432009c0cd036e01943078035070e06dc054801300ca156430780cd022619f417a804b1e1a156430781250b0e082480481430282076c8b04143809a033c4698ccc824b003c92582090609044e01a91c90151033600980350152086c53784a50152086c33e80cd11fe039c4b840cb88f20a22009c035015206dc33e80cb074623142e883a3118a0bcc0268e6f09be21dc009854701b6343203ac1b70cfa01340b382ef00ea231201ac1b700ca00d439c88a8806b19f401a84de80eb030c43b4035836e019403a80a9006a0e541d48225036e02a430785590412012e0108304806b06dc032860f0ab201d4054867d118a00d400e802d0062082410585d1041a0c142d38e2e806b06dc03288c5018619f417a860f0ab23c3403a80a9009a149c089865109724024182804b02ee392c01a831304cd044e0548e91044901d60db867d03ca06dc03280d71cde06dc03a90c0818739bc6a740a9836e011c40b88bb101d01e6748917080eb183c10e807880e7050c0a880a9018601342468153022610b409284a5001601d418a807301b2250418d84c5029236643478dbc82930524609868f1eb1054e08980a9085a030c09284a500ea0c5403980d9009a3b4c347819e82a3049457a414f90ee0132054cae3022601d4148814e80e7030c026811300ea050c18a86c110a20c64175832300e616540a7915d02a2129481189410b06161443b83c910ba0f2c018801f01a202fc899824701522c1c21b8a6882a30c54360915d002e0544143407380ea044c0a1885105d61b041918319062a053c8ae85c518da2da45fa860b0cc21a5c0398c91002e0c84143415181de0c0a0a1c143158d053e089819715ed050e0928113066e05e40ce8af4824b136c089c153007204940a9816b15fa054c0b38afb1dca044a092cafd0286049403a810904362a946f18a908287054c01c412595fa1a1440087670ffa1cbc3fb874102a605ac01c8ac71522285c9ba8143024a285c12d8a9082872bf434288010ece054c56393750ffa1cbc3fb87410322011a092c21b03b9030e1e780c2817300c41328990813b123c02640758186057457e815103ce049c03a809d03ae1d8204ec237017230946d2821b0476205c40183a30c26309c2ac8703185101d611b815103ce049c05c86851a121fdc3ff87c70e2a1d042e086d7024a0aa410d8221028601d40eb8ac680eb1bec0aa814f00ea058400183830d3a064c0c6809d03761c2437141618dce1c343d5818b037605820f3c15d16da054405c8b3703ae08dc05c8b371afa28ba0a8c96903da05744fb82370cfe1fdc4cb81510046079c4f841ed82ba0f3c05c89f3109e279c1d985d105ee3f520a8c99702a207b20aec4db02b907b605c8344837f3904102415d83da06fc11881bf018625a414a815c8463030c2498cbb121106fe05c8c23037e2adc4f78a93049a29e20dfcaf5130608c406181bf152108c61958aa483db02e456341e7843e24620eec023073102e619280b8834b048c1a840b98172054e01b8afc82a3090c4d240b989b613740268151017213740268153163226940ec8127147a2fb41474153826e137402681a5132e28bc0ec807702a61c1c3e1828e834b042c4c1415189ba01345ac8bb71902279c45581d9024e1d1c36b8f4914e502e654989ef1786049c45581370e8e1b5c12f8150814f0a6c7a282ef1c21022e2e88d5a80f30a14755404d8116136c02680a700f202e41928c08814f02e403c81dd0116029c40688730b8a155c4a888fb00b241e42608e3e817302e404580a714220a5458f87630daa079c65381a50a7d) (q (ReplayFast.packedGroup 6 0x2960098af28133004c54d406b80262882023c013029a3194584403d80262c3a01bc0131a3900d625b807280470abc32d4013807a19f401b80130cf2008c01c860f0ab2200c06d90a522121bdc1824023806e19f401c801300d600d401e80db17320392009c03700d600d401e867d0026011c011839f01ca00e2011c0470cfa00dc1778013004600f401c860f0ab2031c1ce8eb504364294884800102fa02cc182406b814a01ac01e8035006e19f401c860f0ab2031c04c90a5019a02e49368304814b0cac009406b8656011a01ac023007a19f401b80390ab2022c0528243006a1a74493832b01fd00d6011803d0cfa00dc01c843b043600d405282390fca1564045806b198502960118a970cfa008c01b8039007a156404588ff087600d432e8e510ffa20043fc86d50ece01ac0da86cb152600842e5408b800a022a035cb43096e3a4488480250c2e18dc45b82950a162b0a032c2951539008e03280230cfa098401c4065800a008c01e867d0ba60022011c0230026045c01e4047800a004a01ec1b70182011c054821b007a019433c86f700e60294035806500461a143fb8741047e01cc3fe87d109b20134069850313b22f6c58d891c81a701cc34a8d0f1c41029654987350149030606d8064815319f4054823a808f01940608109008e205c96c8268818319e401b867d00460bdc07c809b9d22281a01ec0370cfa00e403286850ff219e432e80db008e343c37b809a806b00d401e832b00c900d60db803d006a19742ac80c1006e004c34282af0cf2034c3fc88811d02026a060c1b7018e1564307803d006a197408b80051d0204d40608685055e19e43fc8881013503060db80370cfa0bbc5058001048605f204cc16d019900f60db8099006a00f406b804d0d0a1fdc3ff87410f7e03044b08509006e35c452340d7813200f401a8005073a011c342821b0fee1ffc67d80b30e821e9c3df807321da25841298a4c807b026401a803d008e086c34287f70e8243b45258507056100f633e80050079026604c80d7000a004c06dc03701a5035e5158a250d2e00d40708a2c8133026451940a98c2600141d183dc806b02a40db8037006a034e00286130cfa0e8c6b6847f009a008c39e85d105ee07ba01ac0d70d0a1fe432e80351526034c5154035806a08ec10d86850fee1d0409382c281af00d434287f90cba25ac06b80d312cd035e01a895d036e02a433e8613000a0e8c6b68023043617440d28cfa806b19f401a80370071034e3a1800e806b286401a80d3008e086c74080210d0a1fdc3a087f90cba01cc07d90cb173e43b452540d3865602a2066c31309a241a201ac0a90cfa001401a40c1a1da086c0df8046815300dc1a28a0b04862822051d24b00e50286477865a813709040394099806e0d82047c4f700e502369168072811318440864087809a4014394407b805a0ada03acfcb1f8e1394789406d8e321544472404f852a013a031c6610fcd014650e8619143d013e5b990f0809301342e7881f0e5100f6009803580460792014c00503c9003e0108072800b13740278049000a31ec0f1867f0fee1d543a0861309b200a401a800f00e60e5c01b8065007a0bd405a8eb508ae086c20280eb03f603740608af0809f06dc024c05118f62c3400281e3001e01cc01a802909b2018c02489ff17a2321445584b301121cfa024c051001e01cc01a802909b2018c7ae800500921444036840515da122c1fd804f0a660d4410d8ed10f7101b60b981df03b226b2031ca93133e2cbc0ac8b62805313641cb8029098e195403190f701ae001406d82f3080231ec45a80010436078c01a800f00e6248414d81891e8a22cc0be809b0229018e1cb8029098e12c401a800f00e60014028803706c601945a086110cfe1fdc3fa87ff0f4e1d2c3df8063075a30747d58bba80c72adc64188c9179501466ba8074805300d40368611132a001417a80630052048c007807300a20d8c03d8c7b04d23ad410d800119f605f203dc65d168219fc3fb87f90e8209f46d6816280a3003c03d8d7500a101ee261806d072e18441b5899500c604ac00282f501b6003c63d80d7016a3ad481f83fb0412412c0008b33004a034c0d086b1193d01b6002800f00ca01ec49082ef05363d1468e8ccf00d901ee002800f010d018e0958129072e003c002806300f62ccc22e83fb059a11bc043cd7500ca317c036407b801e001430086130c2235d4036c0650131018e01a812b0252023c1f4800f000a019468e80990cc22a6a01ac03509b201b41cb80932116372c2638655097601ec031813a80f70e5c263865901260dac18982ad01463fd424b81af02ca08a40fb406d872e00d426c80932116003c094812b00da24ec019813b08320e348a58b1080db04ac1cb809321160c4c018806d148a09940b4815a80db0c4c0cd815b027500f60328037007900d600284d9006a019401b839701b60bd40f9806d0e4234344af80390fba02d2036c00500ca184401b8397166600f61fd88c5030100d6036807b000a00d463d8eb505e600f4586407b801e001418f82f5138e07cc6638d1d013101d6007805080db003c32f856b00a3346404c403596f22f5464e8c8902162812007c00f006a31ec18f8038806b00d40078c7b000a019433b87a1072e492c09184b725b201441cf81290a562f3c01981870422) (ReplayFast.packedGroup 6 0x1ebc36a8039012600c40538099004202a45b080c101b6061419e40318e4202ac97180ad017a269c1258b06801b0c7c07f400b8b8a172433986c109b61a3c099800b1eea363c113800d06be0c540188181064a00d406f80848063136c2e4800b0dde363c360868f0ce617140998227001a0d7c18a83111eea00c426284c10886114406f91f1160e21ac4ad403189b6002c37785c91b1e1b0434786730b8a04cc006835f062a16e418885691eea00c405e80bf01e2117402d84c91a3608bc2d080071ba2196c185808c80b71a3c26d85c900161bbc6c786730d8217140998227001a15a41af8311062a00c4078845d017e16e42be8f750b2a0b14036821900b6048c261930901be0d640008b070baa08045068213141100c67ba804b0bf645cc686400da06e040c692400b801a00c40054073898606540c6808e8063172434785c5026600c40a79049001a11648618c3d02b100c6006803109b601cc0e281f080e71724339807302a6235c69240ef9abe3abc0a38e5e80e70c5426285c90b8a136c3478133001a1b048118073035e1fa411381b300f6065c6af407b82da3252039c4550015003634786c1001a1314039831500f501ce00684c5006217242e281330d1e19cc11a80ef0b4601cc90340ef844e04943f4886b058e03d2006c0310b921714099868f0d8219cc0a788d70b62168c006407b81de06c202ec1d31ff900360a7800d204609b402e828900e7033c034cd451a1901760a7904908ae130c1019221232e057c0da8072806317242e281330d1e1b0405b80bd017e0174262814f11ae41241e2828900620c54811806901de11640d6861524da36e202ec31f017617242e281330d1e19cc0db84c100ba010c03d813d0365037e6d780de80f7366405b84db066e006c03d88eb03423db447282ab058e3e8c79f81b3024e24ac1118fb480bb172433984db0d1e171409981b7098202ec05b8171003601ec47581a102820174092811d226e037c58382e90429050605d83250281068605f80bd016e0c540348bc482e302fc0db80bb017a02dc09e805d02e201a4092405d817e461426080b700ba02340b386b71c3e195c2af85630742178202ec0bf230a02ec7fe81a106de001c867861100ba04920dbc0bf24b2053a0dac18d035301d40b788de82671a3c26d86c1253243f44aa92f30106477c09c834d010215a405d80bf06be006c8118133098e21ac01a8985058e3ff479141a79bb23b3a0d2c18d0343237c0b9819f9fa63c542728fce830f061c6ce407380e6059a0baceed098a3a3c07e8145207a3d620b1cf21200213947ff415f822207347a5926082bb05b44b5415b9eae3d542728ef6822f3f246cc81771fa103ee0b68d7e804b003c281861701f6005c012810b1a5e019c287803d080e0a9c15f873f185a029207dc00f0a06198407f8e5b0181009630b8619007a009412e842d020a003c39c80db0a060c02066c6790bbd025e69087530246055c2728097035101ce5be80728127027431c404f812a059a023c51d03d623dc928892e807f1a84308804680770c7c01d8313007e038c4fd8038807f00fc085806b063e030414a860b05360cac04c803905de3344027815f0a0609ba027c2950626033402782b524fe250c58385c70da240e404e8fb4809f182c18782851286013c2e3809c807f00fc19580a8807f1654035831f058a08cc53d803e807704ec05c80fb0052024c01d40fb81f6024c01440fb818e140408b8319015203ec7f280a480770c4c0af80350a3e0c4c0af803b02b61b1445f4117818e00a404980e30a0e04ec07d80990cc218040cf8695218a1444052406983c2251a01dc15d02c6059a014c32b0626458409d8995005239fc33b8df90c4200ec08b81748077004c202813b033e1a54063850112f61e9480180a480530c4c8b0813b132a067c34a832b0216026406380a90a020a94336802900d2004a014c0c70cc200a401d80e2833f0c4c5e3815f006a059c0ad851f02c630aa0c6c18d1fad067608888e68337005c009810b02121d6c04c419782e63daa089c0771abd03d67b58d5f02e63db206ec0e1024e0372077c35f0d4e03bc006401781ea048c08990752166005a0c9cdbf1b0e352207ac4db01e9044e26d811283233b4c0a28f3e831b3f6c2728f1883170e3c1c984a483130e7449e418782e63f720c1c1c71ff9060623d8ffc82ff00d4047417d842e433a026c3af009905e61e8804c82ef0f4c026417387aa01320b7c3d7009901de03b804c82db124c026416b876601320b4c4e10ea101ce27c807282cf13f4039416589fe01ca0b1c42100e50586294807282bf05b4039415d897a01ca0acc5c904ed05562b283f282a70db414f415189b625e20a6c6950f5905263b5804c820f19dc34d4021820e0084039850501b5050e309815f0b2503ce87e808325e603cc09fc0bb08b504d63478f3c825b060c0264125898a477c68641219416282450a829314190466338821704a10456090914a8027004c58440a78026029a089c01305810436009816e8217004c5864109802624a2083c0131cf904160098e8481ff004c7a240fb802607f2075c0130f4503960098b6281c7004c57540e180262d5a06ec01313c9036e009898c81af004c59e40d380262c82063c013160903060098ace8173004c45140b380262afa054c013155d)))) (q (q (ReplayFast.packedGroup 6 0x24da008c0050ce206f2005c005002e137400590990d1e1a2417584c50982004426d8327225e010400e8019213203b200ec059140d00661ab88e080170064002800b216d006600280170032004426e84db03122fac2e782271e860aac7b84019800a005c26084dd21320074343800b008a173c2bc83950752196c00c8cc5012202540108f8503490066002801709ba426400e800b0b9e161c34384c50982136c0fc803d160e006450c403d800a137400b9099003a1a1c00585cf0af21cac262912306aa01a200ec005002e137485b90a700750066002816d1fba010c00c873703a22194429814b21b1006600280430612064200bc00509ba005c00c8133000a007400b801920be13749798922803b001400b801902721a3c00884db0d82014c1af4019800a137400c801700161a3c00884db18ba0c940a7912f17d6343200cc005002e002c343868f0022137426d820312be00641e4831f003a0c9476685cf029e43d401c87dd016a2c1c19381bd0c5e01443fd40398fe6001200ec00509ba005c005801104060f2434784db17d6053a00bc00510a2004426e84db002e4bcc040889f010636ac4aa812f069a028c00e80bd048a131c32a858f0d2a00e41418eb900620aac01e8c948073093c15580319eee3df40bc8f7a802f001400b86891ff5005e00284db09ba0044428888f002e0c441a98039019612940a1812d044e0aac018403980da01ac0679049090a05fc8f8805a802f0c7c00b4031806235a200bc00510a2005c0de80050022005c06784dd0072131c930806b2092121402d817e8073001400880cf09ba1b0425c8035201e00e48cb8fa122ba021a01cc00516f6016a00bc00510a21374036800509ba004414484db24c61b047ba84a517d6184c196812d044e0aac01c8181006a028c0b38111002d00e600284dd09b600447ba828923e205fc0c986d902ee3dea008c00509ba136c18a8039007e2144023868912820044067831d1eea01b60c7806b809e019e0318fec809f013c6d481791b61018e7fb81771b79004600280632076011c344803f10a200e418a806700d6004418f81a3064e089c261932121260482035c00500ce137418a804712821a2401f885100723e84098831f031d019e00289952076011c344803f10a200e418a84db0d82457430788190b1e04ec08c897d140e130c23981aa80c70d1c023405b83261b640b78162809f05bc0b98fe6808f00147fd803f800a0c5426e84db0d82002c01f81b9094900fe00284dd062a2504360868f001600e40a79049079646741e4817f19c600fc899835e804b009403a403f800a13740a79049032a06a4039403d8a0203ea01cc005062a498c002803d0072214426e831512820364262834711c100f600284dd007242dc853831509b62504145803b830e3f5201cc005001613743954037800a19cc2e287cb12ca2072018cf7b02ee3dda014c19503e5009646f8177033d003626d8005800a0032010c091009d004e040800f80ee3612002c00509be003c0098601020a00dc01480050382030c2e882bb0656041a009c00d00721a540098029000a184c1d180250042026492a86d50062205c07f829b08fe18e42458148806300c40144039807202cc28080210052003404c8a31043643b43a2873f0fa21d2c014800d12660e8c3098005014a031c04f88c9015220c4044810b007a1554335816b021a167201cc6950166026400682a70052329412b885a805300e4009c029001a00ec01f831f002500fe33b855700dd004e035803b007a004c04c8ddf016500ee00680050052002403385d2805300a400680318c26022c00283a30caa193c04d8d6c80531734084822700d6026408580130a9e00340028731024630f41e48f7b02d60292012c03f0051003600680a4802f07340b3400d81320094018800d002e14bc34b82f90cc200ec09184910e4a12ac31d80a30a1e052c0a284df07ee0fc404691f91a6100ee00680250042041469040318042003408280e101ba3482012c0e300761d3402380170a0e00c418a800d0d2e041402d86611a42048c01283810a0e124448388970881016e018800d064a232406940478f7200ee08280170a0e00344b680988063005c006810501c6141c01d8031002e038c02386610e4a0292023c031002e038c0728511172d00c600b80e3006a00c4202808f0a1e011c3dc8b96808f00d40188405011e143c00b80e30a0e0034082896d01ae03ac29a4031802e038c283800d020a00c401dc7b90f8625b43b380d701d62c7a018c4910a0e1a5c01880c90702028c091923b1a42035a018c6612476035a012c14d0145005e0188017018e003401e8697020a003c04c86610172038c20385031dd624fc3d290e70f9e1e443de810b014a12cc7bc86070a1e036c5c884d90916234c8728096802f00ec01880c7007a005c007800d020a0264071802521de101c28187450e7e03dc3e987a501b6177418a81eb0c8e139c276850f02ae011a01dc00d00621854063800f002e255c04c80f701b500c60188099018e003400b90ef0e7e00ec0cd8739001e003406d81c90966029201dc017001e0be433b86210c3e157c192821304ba05f42ff40318132031c01c800f001a1a5c08280c101c6140c012806300d5003605980e3063e00ec006832b00d60a6c1778cd1020a0084667869f0ece) (ReplayFast.packedGroup 6 0x17446691e302e90046000805d010a23144248f0d0161003e16a8000800b01a40004003800201740354001807e00f40008005001e1b34001400b812e11f40594003801e00140068001010a1304262804100f203746a0800b03961fa402b8023012605a40088027004a00cc057818b0006343407780e701aa02e410f80c30025009e04d817f100e38ca008c1cb02d202640b0870a8017001426080dd001a004406780990c56059c04b8181001500460068005008213142609207002200bc0c5836f02ce00dc7fe9111038a3432008c0050002130400780dd1a8200342628011004a00cc0668b231ffa059c063800b80c2002a012c001000a13040428079001a0104262801b074a4444252800300f603ba008c005240e000400780dd001a0104260803d011a025c04d8359034a168425283a50199003e002800d012200ac04a80b7018a12b4260809f00820f1401b4005800a02440158095018a027c03f817f078a0092002c001065600340448029000a053c00784a500220374045915c802300340148005029e0004199803d0022196401a82fd0302025a002c03d005a001425c8010801f00a40008331001a003c0a781d5094a009c02380dc804f00a40008333004e04f43ef80108053003402a80448023022405580010666009c09e803d001a021406f8011003e00140d3871d246e03aa008c001010a0ccc013813d00ae196c151803d01be350404480ab001a00cc040822b0052034c2528039187a2c1c09180111412326c0294029807a00340a7803b2092028c0b3802900a1009e0008027003600bc25d80cd00ae46642634057807a00040fa85a50001014603684c5029e168c001800105ce05b4008404792660004042881914624acc85280f91ac635e46624037834a0592000d12f0001003e0a780c10039000601f8000801701341138c9500163d92000c00d000200dc06d80e1001a003c5498037147e017c64a800b231500de000803700aa011c04480aa808f00340078227192a044a008c227192a2ee2007c00d007e0044023829502da000c6c7889f001d011e006803f02da000c14c8f7501b600dc02380511b9601c2023c89f001a03046c94011801a004401f807302da000c6c78077113e01946c24011806e00fc0238011026e01dc6948055a31e03ca008c03f000201d400680db02da0384001889f018234342618079014a2ee2000c03f001a0044252800300ae29ec0004011801a00dc02a8059010e00f406e8a7b013a0044001409d809a002c5838d850b0e05bc7d74087952628fc02f80dd0016462c10d8a3080b300dc0648058802303240084059801a05b40018011802202d42564057813a036c0b6826318e9015602a90fd231e00dc02b83b1027e4cda02bc00d21fa00dc02a80ad231e016432884c680ab00fc9794037801a011401b800d00de00fc02b80bd017e092c1e580e3098a03a40a7801d1b1e029c5838c8700aa15ec043890080af00dc006806f1a1a01bc01f8203098a03441e4814f003a363c256847d00ae029a01bc00d00de00fc0728037008a343410184c50fe203a487c9133160e029c00e80d71aa103ae022806f017e3434074c04500de00fc10184c50fe20f140a7801d1b1e2c1c053404580de00fc98892f30106463c040889f003202ec05f801b003e000c473886b00c61164022890f22c6001a072c03f114e003407180d1807e257c2628245017a034414484ad029d038e006806f1a1903862ab806d1ab503762e7803c81af46340b7800280af015c06b406182da000a02bc00100c2015c2cc934281b703542528002811f41248ce808e8127047c382406382da1eca021c003007e01a402192f301d2018c02e84c50986019c168805ba09249dc2ed865b232e0314067817f179e067402d40638006010c01f805d00c646741e4925725e600bc1bc836d06ee01a41e5809302fe033c0b4805a80c7000c979805d00c613147f6400b80162e52032c00b00c90366005890c81af002c172400582b20012069c00b04e5032e00582f08193054400240c788860012061c00b0f910306005885e8173002c43340b580162362059c7b7000902b600586a281571f2c00240a980162702053c00b210902960058884813f3e14002409b9a36001204ccb7b0009025e729800481273a2c002408b80160c5a044c6bb0009021e3438004810b19d400240758ce60012039c00b147101c6005833480df002c0f9406d8b8a0012034c00b05d9017e0058a5680bb1a3c00240598d220012029c00b141d01463458004809b002c14d4043800a010c747404780162b12022c6a508bd00a600580288083477c01ecffb000900ee00286bb0ce6235c0ac86b907860172016cc5d0009000e01e803f000606cc0169049098a045a016c00509b6002c0208f3f000600f40d981f32652130c03981950306059a001c00b000a010479f81c3007a366401f807100ee017c09e8737005a009c00d802f0202046c15986750cb6136c0f9932919e2190c0bd8c2b078a450c7da8fd10076386c376822d11e63db47d19155142a07fc373804d0005010601f803d1b32052c4028e77098a043c0a7911120921fa40c6808c807f1374002403d800a137401e92f30102020c73b801b017604f40c8403d92aa10047ee401d800a04b43478135179a05dc79d4019a1324bcc0514017922a)) (q (ReplayFast.packedGroup 4 0x1740428003005a00741e285db05a64294005c04d196d0026000800d000e017487e8955113e04bc00c808325e636ac040834d00aa02ec00d88e7027a005c16a824f019600c43c5821f00c600540544007800201740068009007e004400590fd12aa227c04192f30102015405d80bf0036007c05388e71ffa001c00b815d02b5002e0008013007e02140058003005a007416885da803b18ac2428096801700040098011001200fc02e800d010a034c2528f7517ca060400582d105aa1f1400e85bf014e19540504013a31e1314011800105ae0092008c01100260084012c001007e01740068a1902da05d2010c013098a00fc00c80228027000401a808505a2196c0088021007e006402e800d0146004c027806701a60074053812b1032281c06c8eb08027028c01a8019010a023c3e2805a80230b5c0004009800201740068089007e004c30891630012376c2be81550022130426283a5019a000402e82d700fa04540cc806e8047000402e80d300f900460008013007e017400481550022184439e800d0afa02248b18ddb010a01240698f75003a012c05388e1098604ac0948f9705b1004e0008013007e003406a84a50086004402e8089010a008c02480fd05b622ba011c001007e01744aa8055014e3d62009c001007e003406a84a50022) (q (ReplayFast.packedGroup 1 0x1e41688580800700fc000800700ba003400184a51b1e00241a882d5044e424a004c001001a363c003805d010a130c00781e92125000e0008009000e) (ReplayFast.packedGroup 0 0x28001000600248c7800700ba000416a800a8013000400180850982)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33951 : (runProg 6 (evenMask 217) (s33951,get4 s33951 0) p33951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h95 h106 h107 h108 h110 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R Z7846 u52 52),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1864 108),(R Z5589 u107 107),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2772,Z6939,Z2772,Z2772⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4210 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5176 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2018 71),(R Z5789 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7147,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨(R Z1472 u30 30),(R (R Z5293 u22 22) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z6731,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,Z7332,Z3433,Z3433⟩⟩,⟨⟨Z656,(R (R (R Z4928 u22 22) u86 86) u107 107),Z656,Z656⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨Z2596,Z6822,Z2596,Z2596⟩,⟨Z3656,(R Z7578 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R (R (R Z5071 u22 22) u84 84) u86 86),Z884,Z884⟩,⟨Z1914,(R Z5623 u107 107),Z1914,Z1914⟩,⟨(R u127 Z2862 127),Z7011,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z288,(R (R Z4247 u22 22) u86 86),Z288,Z288⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5211 u22 22) u86 86),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,Z5848,Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z7191,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,Z4498,Z436,Z436⟩,⟨(R u95 Z1584 95),(R Z5325 u90 90),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u127 Z2430 127),Z6750,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3498,(R Z7390 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z689,Z4954,Z689,Z689⟩,⟨Z1754,(R Z5445 u107 107),Z1754,Z1754⟩,⟨Z2640,Z6856,Z2640,Z2640⟩,⟨Z3718,(R Z7645 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4123 u22 22) u84 84) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5096 u84 84),Z958,Z958⟩,⟨Z1950,Z5661,Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4291 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R (R Z5235 u22 22) u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6247,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u126 Z3303 126),Z7231,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4602 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u95 Z1634 95),(R (R Z5354 u90 90) u107 107),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u108 Z2487 108),Z6772,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3564,(R Z7450 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),Z4985,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,(R Z5479 u107 107),Z1797,Z1797⟩,⟨Z2664,Z6882,Z2664,Z2664⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5133 u84 84),Z1049,Z1049⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7088,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4354,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1379 95),(R (R (R Z5259 u22 22) u86 86) u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2295,(R Z6683 u52 52),Z2295,Z2295⟩,⟨Z3359,(R Z7270 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4907 u84 84),Z625,Z625⟩,⟨Z1659,(R (R Z5386 u90 90) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6798,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7499 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z787,Z5007,Z787,Z787⟩,⟨(R u108 Z1846 108),Z5521,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2743,Z6900,Z2743,Z2743⟩,⟨Z3826,(R (R Z7768 u28 28) u52 52),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5593,Z1893,Z1893⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6969 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4220 u22 22) u86 86) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5195 u22 22) u86 86) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5805 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3107 108),(R Z7156 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z396 1),Z4462,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1481,(R (R Z5301 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u62 Z2364 62),Z6735,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z7338,Z3441,Z3441⟩⟩,⟨⟨Z670,(R (R Z4932 u22 22) u86 86),Z670,Z670⟩,⟨Z1735,Z5425,Z1735,Z1735⟩,⟨Z2605,Z6832,Z2605,Z2605⟩,⟨Z3666,(R Z7590 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5076 u84 84) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1922,Z5628,Z1922,Z1922⟩,⟨(R u127 Z2866 127),Z7024,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4258 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u57 Z1244 57),(R (R Z5216 u22 22) u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R Z6021 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3243 127),Z7197,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4518 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5333 u90 90),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2441 127),(R Z6754 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),Z4960,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1758 106),Z5450,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2645,(R Z6861 u52 52),Z2645,Z2645⟩,⟨Z3737,(R Z7671 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4130 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5103 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R Z5676 u107 107),Z1956,Z1956⟩,⟨(R u57 Z2946 57),Z7062,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4316,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R (R Z5240 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2200,(R Z6311 u28 28),Z2200,Z2200⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z551 12),Z4627,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u95 Z1639 95),(R Z5358 u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u108 Z2499 108),(R Z6777 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3570,Z7463,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),Z4991,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z5486,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,Z6886,Z2700,Z2700⟩,⟨Z3778,(R Z7743 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4191 u22 22) u86 86) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u86 86),(R Z5140 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1987 7),Z5725,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7102,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4376,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R (R Z5264 u22 22) u86 86),Z1391,Z1391⟩,⟨Z2318,Z6716,Z2318,Z2318⟩,⟨Z3376,(R Z7276 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z631,(R Z4913 u84 84),Z631,Z631⟩,⟨(R u1 Z1674 1),(R Z5392 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2556,(R Z6804 u52 52),Z2556,Z2556⟩,⟨Z3620,(R Z7520 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z799,(R Z5023 u107 107),Z799,Z799⟩,⟨Z1850,Z5530,Z1850,Z1850⟩,⟨Z2749,Z6910,Z2749,Z2749⟩,⟨Z3830,(R Z7806 u52 52),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5061 u22 22) u84 84) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5600,Z1898,Z1898⟩,⟨(R u126 Z2806 126),(R Z6982 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4226 u22 22) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R (R Z5200 u22 22) u86 86) u90 90),Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z5818,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u122 122),(R Z7170 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4482,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z5314 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z6741,Z2402,Z2402⟩,⟨Z3449,(R Z7343 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z677 u30 30),(R Z4940 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1741,Z5431,Z1741,Z1741⟩,⟨(R Z2611 u122 122),(R Z6837 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3675,(R (R Z7595 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5081 u84 84) u90 90),Z917,Z917⟩,⟨Z1926,Z5634,Z1926,Z1926⟩,⟨(R u56 Z2888 56),Z7038,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4268 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5223 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6039,Z2083,Z2083⟩,⟨(R u127 Z3254 127),Z7208,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z497 12),Z4527,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5340 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,⟨Z3517,Z7427,Z3517,Z3517⟩⟩,⟨⟨(R Z704 u110 110),Z4968,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1771,Z5458,Z1771,Z1771⟩,⟨Z2649,(R Z6867 u52 52),Z2649,Z2649⟩,⟨Z3754,(R Z7690 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z5115 u84 84),Z973,Z973⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7071,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4326,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1368 95),(R (R Z5247 u22 22) u86 86),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2209,(R Z6495 u28 28),Z2209,Z2209⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4654,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1643,(R Z5366 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R Z6783 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7471,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),Z6890,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,(R Z7749 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4196 u22 22) u86 86),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1129,(R Z5146 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7123,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5280 u22 22) u86 86) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2334,Z6720,Z2334,Z2334⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩,⟨⟨Z646,(R Z4917 u84 84),Z646,Z646⟩,⟨(R u65 Z1694 65),(R Z5398 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u52 52),Z6810,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3639,(R (R Z7529 u28 28) u52 52),Z3639,Z3639⟩⟩,⟨⟨(R Z806 u76 76),Z5030,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u108 Z1855 108),Z5559,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2758,Z6920,Z2758,Z2758⟩,⟨Z3837,Z7818,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3907 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z5066 u22 22) u84 84) u86 86),Z859,Z859⟩,⟨Z1903,Z5606,Z1903,Z1903⟩,⟨(R u56 Z2826 56),(R Z6995 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4231 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z5204 u22 22) u86 86) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2058,Z5830,Z2058,Z2058⟩,⟨(R u62 Z3181 62),Z7180,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1580 95),(R Z5319 u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2425 u63 63),(R Z6746 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3455,(R Z7357 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z681,(R Z4945 u90 90),Z681,Z681⟩,⟨Z1750,Z5437,Z1750,Z1750⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,⟨Z3690,Z7613,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4096,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z5089 u84 84),Z940,Z940⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7043 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4282 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R (R Z5229 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6195 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7219,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z519,(R Z4590 u107 107),Z519,Z519⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5345 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6764,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3545,(R Z7442 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z4974,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5474 u107 107),Z1788,Z1788⟩,⟨Z2660,(R Z6872 u52 52),Z2660,Z2660⟩,⟨Z3759,(R (R Z7695 u28 28) u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4155 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5121 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1972 u110 110),Z5693,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2963 121),Z7077,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1374 95),(R (R Z5252 u22 22) u86 86),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6551 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3339,(R Z7256 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4715,Z609,Z609⟩,⟨Z1650,(R (R Z5382 u90 90) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2538 121),Z6788,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7481 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z771 12),(R Z5003 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5504,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,⟨Z3806,(R (R Z7757 u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4203 u22 22) u86 86),Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z5165 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7134 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4422,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R (R Z5287 u22 22) u86 86),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z6725,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z7305 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R Z4923 u22 22) u86 86),Z651,Z651⟩,⟨(R u65 Z1701 65),(R Z5406 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z6816 u52 52),Z2589,Z2589⟩,⟨Z3645,Z7547,Z3645,Z3645⟩⟩,⟨⟨(R Z810 u76 76),Z5036,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,Z5570,Z1860,Z1860⟩,⟨(R Z2767 u125 125),(R Z6930 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3860,Z7826,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z5043,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1867,Z5590,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6944 u52 52),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4211 u22 22) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z5188 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5796 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7152,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4446,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1475 95),(R (R Z5294 u22 22) u86 86),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u62 Z2356 62),Z6732,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3434,(R Z7333 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z657,(R (R Z4929 u22 22) u86 86),Z657,Z657⟩,⟨Z1715,(R Z5422 u107 107),Z1715,Z1715⟩,⟨Z2598,(R Z6827 u52 52),Z2598,Z2598⟩,⟨Z3661,Z7581,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u22 22),(R (R Z5073 u84 84) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨Z2863,Z7016,Z2863,Z2863⟩⟩,⟨⟨Z291,(R (R Z4248 u22 22) u86 86),Z291,Z291⟩,⟨Z1235,(R (R (R Z5213 u22 22) u86 86) u107 107),Z1235,Z1235⟩,⟨Z2074,Z5858,Z2074,Z2074⟩,⟨(R u126 Z3203 126),(R Z7192 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,Z4499,Z440,Z440⟩,⟨(R u95 Z1585 95),(R Z5328 u90 90),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2431,Z6751,Z2431,Z2431⟩,⟨Z3500,(R Z7401 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z690,Z4955,Z690,Z690⟩,⟨(R u106 Z1755 106),Z5447,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2642,Z6857,Z2642,Z2642⟩,⟨Z3719,(R Z7647 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4124 u22 22) u84 84) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z5097 u84 84),Z961,Z961⟩,⟨Z1951,(R Z5673 u107 107),Z1951,Z1951⟩,⟨(R u57 Z2942 57),(R Z7051 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4294 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5236 u22 22) u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6271,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u126 Z3306 126),Z7232,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4614 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u95 Z1635 95),(R Z5355 u90 90),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2489,Z6773,Z2489,Z2489⟩,⟨Z3566,(R (R Z7451 u28 28) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),Z4986,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,Z5481,Z1803,Z1803⟩,⟨Z2665,(R Z6883 u52 52),Z2665,Z2665⟩,⟨Z3764,(R Z7725 u52 52),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5134 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1981 7),(R Z5717 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z7090,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),Z4362,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1384 95),(R (R Z5260 u22 22) u86 86),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2297,Z6713,Z2297,Z2297⟩,⟨Z3372,Z7272,Z3372,Z3372⟩⟩,⟨⟨Z626,(R Z4908 u84 84),Z626,Z626⟩,⟨(R u1 Z1663 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,Z7506,Z3617,Z3617⟩⟩,⟨⟨Z788,Z5008,Z788,Z788⟩,⟨Z1847,Z5525,Z1847,Z1847⟩,⟨Z2744,Z6902,Z2744,Z2744⟩,⟨Z3827,Z7798,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5058 u22 22) u84 84) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z5594,Z1894,Z1894⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6972 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4222 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5196 u22 22) u86 86) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2030,(R Z5807 u107 107),Z2030,Z2030⟩,⟨(R u108 Z3114 108),Z7158,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1485 95),(R (R Z5303 u22 22) u86 86),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 Z2368 62),Z6737,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z7340,Z3443,Z3443⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4933 u22 22) u86 86),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1736 u42 42),Z5426,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2607 u122 122),Z6833,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3670,(R Z7591 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4062,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R u127 Z2868 127),(R Z7025 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4260 u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u57 Z1245 57),(R (R Z5217 u22 22) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),(R Z6023 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u95 Z3244 95) 127),Z7199,(R u127 (R u95 Z3244 95) 127),(R u127 (R u95 Z3244 95) 127)⟩⟩,⟨⟨(R u106 Z484 106),Z4523,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5334 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2443 127),Z6756,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3506,Z7416,Z3506,Z3506⟩⟩,⟨⟨(R Z701 u110 110),Z4961,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨Z2646,Z6863,Z2646,Z2646⟩,⟨Z3738,Z7672,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4132 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5104 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z5678 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7066 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4318,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5241 u22 22) u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2204,Z6331,Z2204,Z2204⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z557 12),Z4630,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u95 Z1640 95),(R Z5361 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2504 u110 110),Z6779,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4993 u107 107),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1816 u107 107),Z5488,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2713 u120 120),Z6887,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3780,(R Z7745 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4192 u22 22) u86 86) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u86 86),(R Z5141 u84 84),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1990 7),Z5726,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4378,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R (R Z5266 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2319,Z6717,Z2319,Z2319⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩,⟨⟨Z632,(R Z4914 u84 84),Z632,Z632⟩,⟨(R u1 Z1675 1),(R Z5393 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z6806,Z2560,Z2560⟩,⟨Z3632,(R Z7524 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z800,(R Z5024 u107 107),Z800,Z800⟩,⟨(R u108 Z1852 108),Z5534,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2751,Z6911,Z2751,Z2751⟩,⟨Z3832,Z7809,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5062 u22 22) u84 84) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6986,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4227 u22 22) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1189 56),(R (R (R Z5201 u22 22) u86 86) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2047 56),Z5819,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7173,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4484,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R Z5315 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2406,Z6742,Z2406,Z2406⟩,⟨Z3451,(R Z7354 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z678 u30 30),(R Z4941 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u106 Z1743 106),Z5432,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2612 u122 122),(R Z6840 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3677,(R Z7596 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5082 u84 84) u90 90),Z926,Z926⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨(R u56 Z2894 56),Z7039,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4270 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5224 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6149,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7210,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u12 Z499 12),Z4528,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5341 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6761,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3519,Z7428,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4971,Z705,Z705⟩,⟨Z1773,Z5459,Z1773,Z1773⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨Z3756,(R Z7691 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4143 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5116 u84 84),Z976,Z976⟩,⟨Z1966,Z5688,Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R Z7072 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4334 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R (R (R Z5249 u22 22) u86 86) u107 107),Z1369,Z1369⟩,⟨(R Z2210 u44 44),(R Z6525 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R Z7252 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4686,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1644,(R Z5367 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2515 57),Z6785,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7472 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4997,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6891 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3801,(R Z7751 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4198 u22 22) u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1132 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z7130 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4402,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5283 u22 22) u86 86) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R Z6721 u28 28),Z2336,Z2336⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z4919 u84 84),Z647,Z647⟩,⟨(R u65 Z1695 65),(R Z5399 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u52 52),Z6811,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3641,Z7539,Z3641,Z3641⟩⟩,⟨⟨(R Z807 u76 76),Z5031,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1856,Z5560,Z1856,Z1856⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩,⟨Z3854,Z7820,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z5067 u22 22) u84 84) u86 86),Z864,Z864⟩,⟨Z1905,(R Z5617 u107 107),Z1905,Z1905⟩,⟨(R u56 Z2829 56),(R Z6996 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z269,(R (R Z4235 u22 22) u86 86),Z269,Z269⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5206 u22 22) u86 86) u90 90),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2061,Z5833,Z2061,Z2061⟩,⟨(R u62 Z3182 62),Z7182,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4491,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1581 95),(R Z5320 u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2426 u63 63),Z6747,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z7359 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z4946 u90 90),Z683,Z683⟩,⟨Z1751,Z5439,Z1751,Z1751⟩,⟨Z2633,(R Z6845 u28 28),Z2633,Z2633⟩,⟨Z3691,(R Z7616 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5093 u84 84) u107 107),Z941,Z941⟩,⟨Z1945,Z5656,Z1945,Z1945⟩,⟨(R u57 Z2934 57),Z7045,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4284 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,(R (R Z5230 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6213,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7220,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4594 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5347 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6767,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3546,(R Z7445 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5475 u107 107),Z1790,Z1790⟩,⟨Z2661,Z6875,Z2661,Z2661⟩,⟨Z3760,(R Z7696 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4156 u84 84) u107 107),Z87,Z87⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5127 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1974 u110 110),Z5694,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7079,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4346,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5253 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6559 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R (R Z4904 u22 22) u84 84) u86 86),Z615,Z615⟩,⟨Z1651,(R (R Z5383 u90 90) u107 107),Z1651,Z1651⟩,⟨(R u121 Z2541 121),Z6790,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z774,Z5004,Z774,Z774⟩,⟨(R (R Z1842 u44 44) u52 52),Z5509,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2738,Z6896,Z2738,Z2738⟩,⟨Z3809,(R Z7760 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4206 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5167 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5739,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R (R Z7135 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4424,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,(R (R Z5288 u22 22) u86 86),Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u125 125),Z6726,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z4924 u22 22) u86 86),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6818,Z2590,Z2590⟩,⟨Z3647,(R Z7550 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z811,Z5037,Z811,Z811⟩,⟨(R u108 Z1861 108),Z5573,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2769 u125 125),Z6931,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3861,(R Z7830 u52 52),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z5045,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6947,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R (R (R Z4218 u22 22) u86 86) u107 107),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R (R Z5193 u22 22) u86 86) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5800 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7153,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1476 95),(R (R Z5296 u22 22) u86 86),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u62 Z2358 62),Z6733,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3437,Z7336,Z3437,Z3437⟩⟩,⟨⟨Z663,(R (R Z4930 u22 22) u86 86),Z663,Z663⟩,⟨Z1724,Z5423,Z1724,Z1724⟩,⟨Z2599,(R Z6829 u28 28),Z2599,Z2599⟩,⟨Z3663,(R Z7586 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4055 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5074 u84 84) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1920,Z5626,Z1920,Z1920⟩,⟨Z2864,Z7017,Z2864,Z2864⟩⟩,⟨⟨(R Z294 u86 86),(R Z4254 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 Z1239 57),(R (R Z5214 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z5957,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),Z7194,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z446,Z4506,Z446,Z446⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5331 u90 90) u107 107),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2435 127),Z6752,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3501,Z7404,Z3501,Z3501⟩⟩,⟨⟨Z692,Z4958,Z692,Z692⟩,⟨(R u106 Z1756 106),Z5448,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2643,Z6858,Z2643,Z2643⟩,⟨Z3733,(R (R Z7650 u28 28) u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4126 u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z5100 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,(R Z5674 u107 107),Z1953,Z1953⟩,⟨(R u57 Z2944 57),(R Z7058 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4306 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R (R Z5238 u22 22) u86 86) u107 107),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6275,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3317,Z7233,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z547 12),Z4623,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u95 Z1637 95),(R Z5356 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u108 Z2497 108),Z6774,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3568,(R Z7452 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4987,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1813 u107 107),Z5482,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2694,Z6884,Z2694,Z2694⟩,⟨Z3775,(R Z7741 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5136 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R Z5721 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4370,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1385 95),(R (R Z5261 u22 22) u86 86),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2310,Z6714,Z2310,Z2310⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨Z628,(R Z4909 u84 84),Z628,Z628⟩,⟨(R u1 Z1666 1),(R Z5390 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6801,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,(R Z7512 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z794,Z5010,Z794,Z794⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨Z2746,Z6905,Z2746,Z2746⟩,⟨Z3828,Z7800,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5059 u22 22) u84 84) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z5596,Z1895,Z1895⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4223 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5197 u22 22) u86 86) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z5809 u107 107),Z2041,Z2041⟩,⟨(R u108 Z3116 108),Z7164,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z404 1),Z4472,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u95 Z1487 95),(R (R Z5305 u22 22) u86 86),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2370 u42 42),(R Z6738 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3445,(R Z7341 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4935 u22 22) u86 86),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1739,Z5427,Z1739,Z1739⟩,⟨(R Z2608 u122 122),Z6834,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3672,(R Z7592 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R u127 Z2869 127),(R Z7036 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4262 u90 90),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z5218 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z6029,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u95 Z3246 95) 127),(R Z7200 u52 52),(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4524,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5335 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2449 u107 107),Z6757,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3508,Z7420,Z3508,Z3508⟩⟩,⟨⟨(R Z702 u110 110),Z4964,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨Z2647,Z6864,Z2647,Z2647⟩,⟨Z3739,Z7673,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4138 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R (R Z5106 u84 84) u107 107),Z969,Z969⟩,⟨Z1960,Z5680,Z1960,Z1960⟩,⟨(R u57 Z2948 57),Z7068,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4322,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5243 u22 22) u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2206,Z6471,Z2206,Z2206⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩,⟨⟨(R (R u12 Z568 12) u44 44),Z4635,(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,⟨(R u95 Z1641 95),(R (R Z5364 u90 90) u107 107),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2507,Z6780,Z2507,Z2507⟩,⟨Z3574,(R Z7466 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),Z5489,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6888,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,(R (R Z7746 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4194 u22 22) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u86 86),(R Z5143 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7118 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4386 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5277 u22 22) u86 86) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z6718,Z2320,Z2320⟩,⟨Z3380,(R Z7285 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z635,(R Z4915 u84 84),Z635,Z635⟩,⟨(R u65 Z1689 65),(R Z5395 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,Z6807,Z2570,Z2570⟩,⟨Z3633,(R Z7526 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z804,(R Z5027 u107 107),Z804,Z804⟩,⟨(R u108 Z1853 108),Z5536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2755,Z6912,Z2755,Z2755⟩,⟨Z3833,(R Z7810 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z5603,Z1900,Z1900⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6993 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4228 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5202 u22 22) u86 86) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7176,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z5316 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,Z6743,Z2408,Z2408⟩,⟨Z3452,(R Z7355 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z679,(R (R Z4943 u90 90) u107 107),Z679,Z679⟩,⟨(R u106 Z1746 106),(R Z5434 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩,⟨Z3679,Z7605,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4088 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z5086 u84 84) u90 90),Z932,Z932⟩,⟨Z1929,Z5648,Z1929,Z1929⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7040,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4278 u90 90) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R Z5227 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6151,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7213 u52 52),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u12 Z500 12),Z4531,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u95 Z1600 95),(R (R Z5343 u90 90) u107 107),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6762 u52 52),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3522,(R Z7434 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),Z4972,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,Z5462,Z1779,Z1779⟩,⟨Z2656,Z6869,Z2656,Z2656⟩,⟨Z3757,(R Z7692 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5118 u84 84) u107 107),Z982,Z982⟩,⟨Z1969,Z5689,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z7074,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4338,Z334,Z334⟩,⟨(R u95 Z1372 95),(R (R Z5250 u22 22) u86 86),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2212 u44 44),(R Z6543 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4687,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1646,(R Z5368 u90 90),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z6786,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩,⟨⟨Z758,Z4998,Z758,Z758⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨Z2719,Z6893,Z2719,Z2719⟩,⟨Z3803,(R (R Z7752 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4199 u22 22) u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1135 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R Z7131 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5285 u22 22) u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,⟨Z3386,Z7301,Z3386,Z3386⟩⟩,⟨⟨Z649,(R (R (R Z4921 u22 22) u86 86) u90 90),Z649,Z649⟩,⟨(R u65 Z1698 65),(R Z5401 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u52 52),Z6813,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3642,Z7541,Z3642,Z3642⟩⟩,⟨⟨Z808,Z5032,Z808,Z808⟩,⟨(R u108 Z1858 108),Z5561,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2764,Z6925,Z2764,Z2764⟩,⟨Z3858,Z7824,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,(R (R (R Z5068 u22 22) u84 84) u86 86),Z868,Z868⟩,⟨Z1908,(R Z5619 u107 107),Z1908,Z1908⟩,⟨(R u56 Z2832 56),(R (R Z6999 u28 28) u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4239 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5209 u22 22) u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2067,Z5841,Z2067,Z2067⟩,⟨(R u62 Z3191 62),Z7188,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4492,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1582 95),(R Z5322 u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2427 u63 63),Z6748,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,(R Z7375 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z684,(R Z4947 u90 90),Z684,Z684⟩,⟨(R u106 Z1752 106),Z5441,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2634 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,(R Z7625 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z5094 u84 84),Z942,Z942⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨(R u57 Z2938 57),Z7046,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4286 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5231 u22 22) u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z6215,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7222,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4596 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R Z6769 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z4979,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5476 u107 107),Z1791,Z1791⟩,⟨Z2662,(R Z6876 u52 52),Z2662,Z2662⟩,⟨Z3761,Z7705,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R Z4158 u84 84),Z88,Z88⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z5696,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7080 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4347,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5254 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6563 u28 28) u52 52),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨Z620,(R (R Z4905 u84 84) u90 90),Z620,Z620⟩,⟨Z1652,(R (R Z5384 u90 90) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6791 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z777 12),Z5005,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5510,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2740,Z6898,Z2740,Z2740⟩,⟨Z3823,(R (R Z7761 u28 28) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4207 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5168 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5743,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7136 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z370 71),Z4426,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5290 u22 22) u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6728,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R Z4925 u22 22) u86 86),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5413 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,(R Z6819 u28 28),Z2592,Z2592⟩,⟨Z3649,(R Z7559 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),Z5038,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1862 108),Z5582,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2770 u125 125),Z6934,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3862,Z7834,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5052,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5592,Z1879,Z1879⟩,⟨(R u62 Z2780 62),(R Z6961 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4219 u22 22) u86 86) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2022 71),(R Z5803 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3105 108),Z7155,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z395 1),Z4455,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1478,(R (R Z5299 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u62 Z2362 62),Z6734,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,Z7337,Z3439,Z3439⟩⟩,⟨⟨Z665,(R (R Z4931 u22 22) u86 86),Z665,Z665⟩,⟨(R Z1734 u42 42),Z5424,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,Z6831,Z2602,Z2602⟩,⟨Z3665,(R Z7589 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4056 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5075 u84 84) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1921,Z5627,Z1921,Z1921⟩,⟨(R u127 Z2865 127),(R Z7020 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z295,(R Z4256 u90 90),Z295,Z295⟩,⟨(R u57 Z1242 57),(R (R Z5215 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5959,Z2078,Z2078⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7195,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4508,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5332 u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2437 127),Z6753,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3503,(R Z7409 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z695,Z4959,Z695,Z695⟩,⟨Z1757,Z5449,Z1757,Z1757⟩,⟨Z2644,Z6860,Z2644,Z2644⟩,⟨Z3735,Z7668,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4128 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5102 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z5675 u107 107),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4314,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R (R Z5239 u22 22) u86 86),Z1355,Z1355⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6309 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3318,(R Z7238 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z548 12),Z4624,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u95 Z1638 95),(R Z5357 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u108 Z2498 108),Z6776,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3569,Z7461,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z740 71),Z4989,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z5484,Z1814,Z1814⟩,⟨Z2695,Z6885,Z2695,Z2695⟩,⟨Z3776,(R Z7742 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4190 u22 22) u86 86) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u86 86),(R (R Z5139 u84 84) u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1986 7),(R Z5723 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7100,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4374,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1386 95),(R (R Z5262 u22 22) u86 86),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2316,Z6715,Z2316,Z2316⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨Z629,(R Z4910 u84 84),Z629,Z629⟩,⟨(R u1 Z1672 1),(R Z5391 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z6803,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7515,Z3619,Z3619⟩⟩,⟨⟨Z798,(R Z5021 u107 107),Z798,Z798⟩,⟨(R u108 Z1849 108),Z5527,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2748,Z6909,Z2748,Z2748⟩,⟨Z3829,(R Z7801 u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5060 u22 22) u84 84) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5599 u107 107),Z1897,Z1897⟩,⟨(R u126 Z2803 126),(R Z6980 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4224 u22 22) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u56 Z2042 56),(R Z5812 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u108 Z3117 108),(R Z7165 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4478 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R (R Z5308 u22 22) u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,⟨Z3446,Z7342,Z3446,Z3446⟩⟩,⟨⟨(R Z676 u30 30),(R Z4939 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 Z1740 106),Z5429,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2610 u122 122),Z6836,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3674,(R Z7594 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5080 u84 84) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1925,Z5633,Z1925,Z1925⟩,⟨(R Z2874 u120 120),Z7037,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4266 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),(R (R Z5220 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u120 120),Z6031,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z7205 u28 28),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u12 Z496 12),Z4526,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5338 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2454,Z6758,Z2454,Z2454⟩,⟨Z3512,(R Z7421 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u110 110),Z4967,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1767,Z5457,Z1767,Z1767⟩,⟨Z2648,Z6866,Z2648,Z2648⟩,⟨Z3742,(R Z7689 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4140 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5111 u84 84),Z971,Z971⟩,⟨Z1962,Z5681,Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z7069,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4324,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5245 u22 22) u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6493 u28 28),Z2207,Z2207⟩,⟨Z3326,(R Z7249 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4642,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u95 Z1642 95),(R Z5365 u90 90),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u57 Z2509 57),Z6782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z7469,Z3575,Z3575⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4995,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1818,Z5490,Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),Z6889,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3784,(R Z7748 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4195 u22 22) u86 86),Z141,Z141⟩,⟨Z1075,(R Z5144 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z5728,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7121,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4390,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5278 u22 22) u86 86) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,Z6719,Z2332,Z2332⟩,⟨Z3382,Z7286,Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4916 u84 84),Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z5397 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u52 52),(R Z6808 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3635,(R Z7528 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z805 u76 76),Z5029,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1854,(R Z5557 u107 107),Z1854,Z1854⟩,⟨Z2757,Z6919,Z2757,Z2757⟩,⟨Z3835,(R Z7815 u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5065 u22 22) u84 84) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5604,Z1902,Z1902⟩,⟨Z2825,(R Z6994 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4230 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1203 u22 22),(R (R (R Z5203 u22 22) u86 86) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2057,Z5824,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2423,Z6745,Z2423,Z2423⟩,⟨Z3454,(R Z7356 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z4944 u90 90),Z680,Z680⟩,⟨(R u106 Z1749 106),Z5435,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2629,(R Z6842 u28 28),Z2629,Z2629⟩,⟨Z3689,Z7607,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R Z5088 u84 84),Z938,Z938⟩,⟨Z1931,(R Z5654 u107 107),Z1931,Z1931⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7042,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4280 u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R Z5228 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6183,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7217 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4546,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1606,(R Z5344 u90 90),Z1606,Z1606⟩,⟨(R Z2478 u64 64),Z6763,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5473 u107 107),Z1787,Z1787⟩,⟨Z2658,Z6871,Z2658,Z2658⟩,⟨Z3758,(R Z7694 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4154 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5120 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1971 u110 110),Z5691,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2962 121),Z7075,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 Z1373 95),(R (R Z5251 u22 22) u86 86),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2213 u44 44),(R Z6549 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R (R Z7255 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨Z1649,(R Z5371 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6787,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7480,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z770 12),Z5000,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨Z2729,Z6894,Z2729,Z2729⟩,⟨Z3805,(R Z7754 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4200 u22 22) u86 86),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7132 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4414,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5286 u22 22) u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6724,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7302,Z3388,Z3388⟩⟩,⟨⟨Z650,(R (R Z4922 u22 22) u86 86),Z650,Z650⟩,⟨(R u65 Z1700 65),(R Z5404 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2587,Z6815,Z2587,Z2587⟩,⟨Z3644,(R Z7544 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z809 u76 76),Z5034,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1859 108),Z5562,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2766 u125 125),Z6926,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3859,(R Z7825 u52 52),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R (R Z5069 u22 22) u84 84) u86 86),Z879,Z879⟩,⟨Z1911,(R Z5621 u107 107),Z1911,Z1911⟩,⟨(R Z2851 u63 63),Z7009,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4246 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5210 u22 22) u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2069,Z5845,Z2069,Z2069⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7189,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5323 u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,⟨Z3489,(R Z7386 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z686,(R Z4950 u90 90),Z686,Z686⟩,⟨(R u106 Z1753 106),Z5443,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2635 u52 52),(R Z6847 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,(R Z7633 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4122 u22 22) u84 84) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨Z1949,Z5659,Z1949,Z1949⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4288 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5233 u22 22) u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z6231,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7225 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4599 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u95 Z1633 95),(R Z5352 u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u108 Z2486 108),Z6771,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3563,(R Z7448 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4982 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R Z5477 u107 107),Z1794,Z1794⟩,⟨Z2663,(R Z6881 u52 52),Z2663,Z2663⟩,⟨Z3762,Z7707,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u22 22),(R Z5132 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1976 u110 110),Z5700,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1378 95),(R (R Z5256 u22 22) u86 86),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6653,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4906 u84 84),Z621,Z621⟩,⟨Z1658,(R (R Z5385 u90 90) u107 107),Z1658,Z1658⟩,⟨(R u121 Z2544 121),(R Z6796 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,Z7496,Z3615,Z3615⟩⟩,⟨⟨Z778,Z5006,Z778,Z778⟩,⟨(R (R Z1844 u44 44) u52 52),Z5513,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2741,(R Z6899 u52 52),Z2741,Z2741⟩,⟨Z3824,(R (R Z7766 u28 28) u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4208 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5748,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7145,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z386,(R Z4434 u107 107),Z386,Z386⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5292 u22 22) u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2347 u125 125),(R Z6729 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z654,(R (R Z4926 u22 22) u86 86),Z654,Z654⟩,⟨Z1706,Z5419,Z1706,Z1706⟩,⟨Z2593,Z6821,Z2593,Z2593⟩,⟨Z3651,(R Z7568 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,Z5587,Z1863,Z1863⟩,⟨(R Z2771 u125 125),(R Z6936 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3863,(R Z7835 u52 52),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33951 ok33951)
