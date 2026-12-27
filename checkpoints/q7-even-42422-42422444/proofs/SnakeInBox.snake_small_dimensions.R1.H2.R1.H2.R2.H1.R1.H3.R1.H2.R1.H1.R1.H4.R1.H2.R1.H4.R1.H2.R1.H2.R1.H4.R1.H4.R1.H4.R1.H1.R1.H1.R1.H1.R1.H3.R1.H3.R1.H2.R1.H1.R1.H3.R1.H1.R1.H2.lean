import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618856502) (lf 7453232287984164061210) (lf 90117)) (node (lf 94569074278532) (lf 9150666019036560490540) (lf 94569074278532) (lf 94569074278532)) (node (lf 16175079569) (lf 8486529204579442917448) (lf 16175079569) (lf 16175079569)) (node (lf 16577781943) (lf 138001058676774) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155211) (lf 1026937272333533268) (lf 999917876880851032) (lf 1155211)) (node (lf 7449600047) (lf 119855223881780) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457864) (lf 8486511200076538052698) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211553) (lf 1103500669115629636) (lf 3211553) (lf 3211553))) (node (node (lf 14295408787) (lf 85765799706652) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 1035927976967716918) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 1103463281961631756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408225) (lf 7969687068957837836296) (lf 3408225) (lf 3408225))) (node (node (lf 990878240020267148) (lf 981879282806980652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528773) (lf 8456585274) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 134704670638102) (lf 16175177901) (lf 16175177901)) (node (lf 94567328596012) (lf 6272559594774731063308) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1204359) (lf 123154362794042) (lf 8191327236412815376420) (lf 1204359)) (node (lf 3288653861) (lf 125351036928052) (lf 3288653861) (lf 3288653861)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 1130507971483648042) (lf 1941725) (lf 1941725))) (node (node (lf 6346382602072256233604) (lf 1035947770123173978) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 131948912394292) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1117015861346893920) (lf 16711885013) (lf 16711885013)) (node (lf 3506485) (lf 1130525565817438282) (lf 3506485) (lf 3506485))) (node (node (lf 14564139157) (lf 900805692213379100) (lf 14564139157) (lf 14564139157)) (node (lf 106115624206496) (lf 1080969471201902650) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 1103486371706159116) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 6272640657369000624136) (lf 3309935) (lf 3309935))) (node (node (lf 12819095707) (lf 1008900880973905964) (lf 12819095707) (lf 12819095707)) (node (lf 50032947060803) (lf 8265096213702441074752) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085478) (lf 134700509741082) (lf 16108085478) (lf 16108085478)) (node (lf 9060171828) (lf 7010483400919983849484) (lf 9060171828) (lf 9060171828)))) (node (node (node (lf 2483134469) (lf 9060728890) (lf 1071957877524906022) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1116998268757737524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 9150593983432754987092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 138000521019440) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1080989264223535204) (lf 1302663) (lf 1302663)) (node (lf 1107989974287311014) (lf 1116992771199549494) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956382669815962) (lf 1103463281693196296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293511) (lf 7969624018563054534664) (lf 3293511) (lf 3293511))) (node (node (lf 85231410240267290920763402) (lf 8486367050803601473564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 1035944469373550650) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1130494775867523092) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 7010555456314998652936) (lf 3359103) (lf 3359103))) (node (node (lf 12953329821) (lf 7527172396562072010796) (lf 12953329821) (lf 12953329821)) (node (lf 1495237412451287052) (lf 8412724209487914467392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 137999447277600) (lf 2007267) (lf 2007267)) (node (lf 119856096297012) (lf 828753600833699860) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 73735) (lf 1026930675263766600) (lf 7969876242132420296752) (lf 73735)) (node (lf 130304007577741) (lf 1035944469373550644) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568621101266) (lf 8412724221582542372950) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260687) (lf 138003206307928) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 1117024658043895920) (lf 11879587985) (lf 11879587985)) (node (lf 532525) (lf 8486457137089800208438) (lf 532525) (lf 532525)) (node (lf 69825364451415) (lf 134702523547656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359063) (lf 792708304429301768) (lf 3359063) (lf 3359063))) (node (node (lf 2214830107) (lf 9150566931048665137180) (lf 2214830107) (lf 2214830107)) (node (lf 8412670172896167502018) (lf 119855223881786) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121098341) (lf 137999446966294) (lf 8121098341) (lf 8121098341)) (node (lf 900805696709787676) (lf 7453367386077380771848) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 8265096218100487585864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253)) (node (lf 136348770959412) (lf 999890383049900054) (lf 136348770959412) (lf 136348770959412))))) (node (node (node (node (lf 155659) (lf 109960223064122) (lf 8191327230915257237530) (lf 155659)) (node (lf 1026915284114751620) (lf 963870381587218484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131956429389968) (lf 1035937872572366920) (lf 131956429389968) (lf 131956429389968)) (node (lf 206716307161176) (lf 1130511269750145062) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 999903577189695550) (lf 1155085)) (node (lf 7583703085) (lf 1080987063388209204) (lf 7583703085) (lf 7583703085)) (node (lf 136903762043093) (lf 8855473103149164445786) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 1103512763743715396) (lf 3260711) (lf 3260711))) (node (node (lf 14295408773) (lf 963856087936040988) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550622) (lf 1080963973644107830) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321433) (lf 1130488178260787212) (lf 15101321433) (lf 15101321433)) (node (lf 3391845) (lf 7010483398720960593928) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 94565113954348) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 7822320312737077985344) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 138004682096662) (lf 1957999) (lf 1957999)) (node (lf 963864887586111532) (lf 7231790286609372577804) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 1335435) (lf 125353654517818) (lf 8191120071929467584550) (lf 1335435)) (node (lf 401447) (lf 136347495383092) (lf 401447) (lf 401447)) (node (lf 1744981) (lf 1117004866230616140) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 1103492970789290026) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 139271) (lf 1117012563415990362) (lf 139271) (lf 139271)) (node (lf 1387137825643986964) (lf 131949851967540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885001) (lf 9150666049822886068324) (lf 16711885001) (lf 16711885001)) (node (lf 3424567) (lf 1103512765085892696) (lf 3424567) (lf 3424567))) (node (node (lf 14564139145) (lf 981870486714007580) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 1026930672914726970) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 137998105100300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391859) (lf 7231871349203642138632) (lf 3391859) (lf 3391859))) (node (node (lf 1318945) (lf 1080958476085575724) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 954868682575216704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194349) (lf 1130525562596212762) (lf 16175194349) (lf 16175194349)) (node (lf 105557411659787) (lf 828753600296828940) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 4630814725) (lf 981890281211904064) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 94569476931722) (lf 1008916274136809524) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 9150611997831264501844) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 1103503966308384816) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 126452897759334) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 7896071254737473241142) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1103466580228128776) (lf 14832853149) (lf 14832853149)) (node (lf 3244363) (lf 6124985639985762959368) (lf 3244363) (lf 3244363))) (node (node (lf 87421711769747) (lf 8043681221830785957916) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 116556688949306) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857387704486) (lf 138001058529300) (lf 130857387704486) (lf 130857387704486)) (node (lf 3506559) (lf 7969786148149640167432) (lf 3506559) (lf 3506559))) (node (node (lf 123708011454621) (lf 8486403088396713525292) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906480331) (lf 1008911878103760960) (lf 15906480331) (lf 15906480331)) (node (lf 2023651) (lf 1103503965234642976) (lf 2023651) (lf 2023651)) (node (lf 125353386082356) (lf 972858889278636052) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 1122439) (lf 1117002667811340360) (lf 104465953243198) (lf 1122439)) (node (lf 1062946280693907596) (lf 116556688949300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 138004682702958) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 136348771008632) (lf 1543675923) (lf 1543675923)) (node (lf 368669) (lf 8855401025763917086774) (lf 368669) (lf 368669)) (node (lf 123710025195735) (lf 1103489669972656136) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277145) (lf 909801896485765128) (lf 3277145) (lf 3277145))) (node (node (lf 1946329101) (lf 1026906485403975708) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172895966150788) (lf 123153758814266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991333) (lf 137999849668630) (lf 991333) (lf 991333)) (node (lf 981870490002604060) (lf 909801896486158344) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 15235080355) (lf 8486484153190006341676) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 8043744296414825070664) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 137999715713060) (lf 8121147479) (lf 8121147479)) (node (lf 954863185621057590) (lf 972881979022753814) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 548899) (lf 116553870163979) (lf 828753601907441700) (lf 548899)) (node (lf 30239724199971) (lf 100064014286900) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 109959619362888) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 1130514568285077542) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000833945388945089052676) (lf 1008923973604081750) (lf 1071967769371164742) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 125351439925300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762043081) (lf 1080983765792981082) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260715) (lf 138003205521478) (lf 3260715) (lf 3260715))) (node (node (lf 10256777031044682629126) (lf 1035913683047710748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 918839882200645690) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272225) (lf 1130493675819008012) (lf 15101272225) (lf 15101272225)) (node (lf 3441003) (lf 8191075019440519381000) (lf 3441003) (lf 3441003))) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 5973286921) (lf 8486403099391829803072) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 1130494776270176282) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567328989228) (lf 8191020978444014092300) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1597603) (lf 7114014727) (lf 7969786164642314584102) (lf 1597603)) (node (lf 303113) (lf 954868679756480564) (lf 303113) (lf 303113)) (node (lf 1531270608053633044) (lf 8486466160781729382484) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1130525563669954602) (lf 3195139) (lf 3195139))) (node (node (lf 647179) (lf 1026943869403299936) (lf 647179) (lf 647179)) (node (lf 11437512780695877238806) (lf 918834384642457654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 9150666050922397696102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 630578716099051528) (lf 3350935) (lf 3350935))) (node (node (lf 118759605043336) (lf 85769020981276) (lf 118759605043336) (lf 118759605043336)) (node (lf 15235326147) (lf 1117002666804314170) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1103503963892465676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408249) (lf 8191102041038283653128) (lf 3408249) (lf 3408249))) (node (node (lf 87046201075363972919820304) (lf 7527136367765052981292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112163810721930) (lf 963875881829974080) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1130494776672829472) (lf 974947) (lf 974947)) (node (lf 112155286732811) (lf 693635708220522516) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 13221568645) (lf 1035933476740448320) (lf 999890383050162214) (lf 13221568645)) (node (lf 3288703019) (lf 1080973869248479284) (lf 3288703019) (lf 3288703019)) (node (lf 52232641372183) (lf 1117009264277127252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 138001461477438) (lf 3326217) (lf 3326217))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 4228341787) (lf 864791191127326774) (lf 4228341787) (lf 4228341787)) (node (lf 14832804045) (lf 1103472077786349576) (lf 14832804045) (lf 14832804045)) (node (lf 3391821) (lf 666607516339306504) (lf 3391821) (lf 3391821))) (node (node (lf 711654513434574986) (lf 9150485866255372320796) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747322053) (lf 1035945568885194810) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584145509) (lf 134700107087892) (lf 7584145509) (lf 7584145509)) (node (lf 136348502523915) (lf 101164197134344) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 1335331) (lf 900814491930394668) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 8855473088855513284672) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403)) (node (lf 9060565044) (lf 747682203089190934) (lf 9060565044) (lf 9060565044)))) (node (node (node (lf 13490004101) (lf 1026932874287022156) (lf 1071961177267748926) (lf 13490004101)) (node (lf 3288719399) (lf 1035945568885194804) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 9150611998930776129622) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 1130514569895690302) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8412697182392592056374) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373654) (lf 1103492968507588616) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440987) (lf 5903651732698609958920) (lf 3440987) (lf 3440987))) (node (node (lf 121506572230805) (lf 85770363551772) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 1117018059967332410) (lf 56630687899719) (lf 56630687899719)) (node (lf 925769) (lf 16443179030) (lf 925769) (lf 925769)) (node (lf 1035913685262712860) (lf 7969903241739952013320) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 16174915785) (lf 9150548940839411433544) (lf 16174915785) (lf 16174915785)) (node (lf 8523800631) (lf 1103503965503078436) (lf 8523800631) (lf 8523800631)) (node (lf 1026920779927552054) (lf 6125039693076896153626) (lf 1026920779927552054) (lf 1026920779927552054))))) (node (node (node (node (lf 1204357) (lf 117657073008698) (lf 828759099465662500) (lf 1204357)) (node (lf 126455045701766) (lf 116553870164020) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698586323) (lf 8265096220299510841420) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 1103512761730449446) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 1117010364392734806) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 126450951569460) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 1026943868799320160) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 138004682096710) (lf 3211569) (lf 3211569))) (node (node (lf 12416458901) (lf 85770363109404) (lf 12416458901) (lf 12416458901)) (node (lf 106115288670369) (lf 1008911876090232890) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3211631) (lf 828752500516749320) (lf 3211631) (lf 3211631))) (node (node (lf 6375858207) (lf 900814488306401324) (lf 6375858207) (lf 6375858207)) (node (lf 14564270217) (lf 8486421113790339317824) (lf 14564270217) (lf 14564270217)) (node (lf 110621361578709332567638062) (lf 138001058578458) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1116987274648551468) (lf 6272586616372495335436) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1409359877) (lf 131950724382778) (lf 101166210400294) (lf 1409359877)) (node (lf 58827026571307) (lf 1026926274868150324) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307415701) (lf 9150566961834990714964) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 1130507971886301232) (lf 3260675) (lf 3260675))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 1008906378532044854) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 136347898544234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162439) (lf 6493884492663606050824) (lf 3162439) (lf 3162439))) (node (node (lf 32437539397651) (lf 7379562406379015110684) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 112157300195386) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 137998641578004) (lf 7449927719) (lf 7449927719)) (node (lf 3539321) (lf 765686708141637640) (lf 3539321) (lf 3539321))) (node (node (lf 123705863954589) (lf 8486367059599694495788) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 981890278997311552) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 138001058627616) (lf 679987) (lf 679987)) (node (lf 117656804573236) (lf 7010456383720266088468) (lf 117656804573236) (lf 117656804573236)))) (node (node (node (lf 11074183301) (lf 954873081225707592) (lf 855785095679164458) (lf 11074183301)) (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110882003) (lf 981902373625217110) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260685) (lf 16845832262) (lf 3260685) (lf 3260685))) (node (node (lf 1187981) (lf 126453166358630) (lf 1187981) (lf 1187981)) (node (lf 483381) (lf 8265042165009354391606) (lf 483381) (lf 483381)) (node (lf 1826911) (lf 1103475376321282056) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 693629111150755848) (lf 3391829) (lf 3391829))) (node (node (lf 981871590588432522) (lf 8265105201110486532124) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571875973) (lf 1008926169741606970) (lf 125907571875973) (lf 125907571875973)) (node (lf 925799) (lf 1130525562193559572) (lf 925799) (lf 925799)) (node (lf 819740903148535836) (lf 7969849198544423469064) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 3422871587) (lf 7896161321232462676012) (lf 3422871587) (lf 3422871587)) (node (lf 14832738445) (lf 9150666030031676768320) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691)) (node (lf 131948911951883) (lf 101166210138134) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 106507) (lf 1117004867103031372) (lf 118759604551750) (lf 106507)) (node (lf 4228243499) (lf 117656200593460) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1035945570495938646) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 1130534361105285182) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 96111964126363120197550110) (lf 8486511180285328752694) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177982622) (lf 1103503963624030216) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277151) (lf 6493947543058389352456) (lf 3277151) (lf 3277151))) (node (node (lf 121506572181645) (lf 864785690750517292) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 1117019159478976570) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 138001863180310) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94561490010123) (lf 5682263784414951669772) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 6778363941) (lf 9150620983040286703660) (lf 6778363941) (lf 6778363941)) (node (lf 16174915729) (lf 981894678385999944) (lf 16174915729) (lf 16174915729)) (node (lf 16712130791) (lf 1103475378334548006) (lf 16712130791) (lf 16712130791)) (node (lf 1080963975187660854) (lf 6272640667264605274138) (lf 1080963975187660854) (lf 1080963975187660854)))))) (node (node (node (node (node (lf 155653) (lf 105562176487482) (lf 8191102050933888303130) (lf 155653)) (node (lf 125355869642914) (lf 100059450884148) (lf 125355869642914) (lf 125355869642914)) (node (lf 131956429390024) (lf 8855464086054305038408) (lf 131956429390024) (lf 131956429390024)) (node (lf 16577650871) (lf 1103486373450989606) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 1035944471588290644) (lf 882809985267433534) (lf 1269899)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 1008926170412744794) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244321) (lf 1130522266879852612) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670547) (lf 864776894657495068) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550622) (lf 8855473083357955145782) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556818464) (lf 1130484879725854732) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440993) (lf 8191047997842755108872) (lf 3440993) (lf 3440993))) (node (node (lf 990879889489035404) (lf 1008900880973856812) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 40136939708425) (lf 1117024657037197370) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 138003205521430) (lf 15906676941) (lf 15906676941)) (node (lf 900814492534374444) (lf 6493920523659648335884) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1335431) (lf 123154631229498) (lf 828755801064947750) (lf 1335431)) (node (lf 2617548809) (lf 126450682773556) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 137455329968348) (lf 1103489672254357546) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7526974222789667537028) (lf 1035947770391609434) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 136347495776308) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 1035953265735155812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522869) (lf 1103512764146368586) (lf 3522869) (lf 3522869))) (node (node (lf 12416458889) (lf 918820090991296540) (lf 12416458889) (lf 12416458889)) (node (lf 106115221553312) (lf 1116998268757737530) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778560549) (lf 1130507969470382092) (lf 6778560549) (lf 6778560549)) (node (lf 3342703) (lf 6494001586253917896712) (lf 3342703) (lf 3342703))) (node (node (lf 14966579355) (lf 1026915279751823404) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 954868681233039424) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958118) (lf 137999044624410) (lf 1958118) (lf 1958118)) (node (lf 3892740107) (lf 720652910891106316) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 4630618117) (lf 9329164346) (lf 855775193363628070) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 105561572507700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002017000365523092) (lf 1008922873220038740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 1130514568956166192) (lf 3514795) (lf 3514795))) (node (node (lf 86871083401350) (lf 1117018060974129252) (lf 86871083401350) (lf 86871083401350)) (node (lf 1107989974220161190) (lf 7379562420672666271798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305051) (lf 1130484879457419272) (lf 15101305051) (lf 15101305051)) (node (lf 3342663) (lf 8190984947447971807240) (lf 3342663) (lf 3342663))) (node (node (lf 85232590831888008332066826) (lf 864776897476165660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 116555346772026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1130496974890811412) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 7231916385199915925512) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 7822320301741961707564) (lf 15100813469) (lf 15100813469)) (node (lf 182524098150412) (lf 8486511185782886891584) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 1130514567882424352) (lf 2007251) (lf 2007251)) (node (lf 123154362794036) (lf 972878684514615316) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 188423) (lf 1035937874518523976) (lf 972874282441424944) (lf 188423)) (node (lf 130303739076749) (lf 116555346772020) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254427492562) (lf 8486511197877514797142) (lf 135254427492562) (lf 135254427492562)) (node (lf 3293455) (lf 134705074077790) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 1117024658312331376) (lf 1319057) (lf 1319057)) (node (lf 532509) (lf 954863185017077814) (lf 532509) (lf 532509)) (node (lf 69825364451359) (lf 138001058430984) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424599) (lf 855758700152012808) (lf 3424599) (lf 3424599))) (node (node (lf 15944730714125) (lf 981870489130188828) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 1035951066443415610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584129097) (lf 134701180551190) (lf 7584129097) (lf 7584129097)) (node (lf 954848891969896476) (lf 7969876220142187741192) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15235063971) (lf 8486466138791496826924) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 8412670170690432434248) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1103489671851704356) (lf 2023543) (lf 2023543)) (node (lf 9060728884) (lf 111063023042582) (lf 9060728884) (lf 9060728884))))) (node (node (node (node (lf 548875) (lf 109955995090955) (lf 6494001599448057430048) (lf 548875)) (node (lf 125355869642884) (lf 1035927976698888244) (lf 125355869642884) (lf 125355869642884)) (node (lf 131956429357200) (lf 8855473093253559795784) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905775325369) (lf 134701315047462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 24740957921293) (lf 981902375571374166) (lf 1071961172301365310) (lf 24740957921293)) (node (lf 62126769446957) (lf 1117015860944044084) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384981) (lf 1035947769519194202) (lf 14564384981) (lf 14564384981)) (node (lf 3162411) (lf 1130534361507938372) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670533) (lf 981870486713958428) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819284126) (lf 100064014712886) (lf 12819284126) (lf 12819284126)) (node (lf 15101321377) (lf 1103469879031496716) (lf 15101321377) (lf 15101321377)) (node (lf 3457381) (lf 7231844327605877866504) (lf 3457381) (lf 3457381))) (node (node (lf 4228128799) (lf 1080958476085526572) (lf 4228128799) (lf 4228128799)) (node (lf 5973286981) (lf 8043681241621995257920) (lf 5973286981) (lf 5973286981)) (node (lf 62129856929895) (lf 1130491477735243802) (lf 62129856929895) (lf 62129856929895)) (node (lf 981879286095626284) (lf 666609715362562060) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1597579) (lf 126452897726522) (lf 828759099599880230) (lf 1597579)) (node (lf 319497) (lf 8456192052) (lf 319497) (lf 319497)) (node (lf 48933972254741) (lf 8043744303011894837332) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 1130514568553513002) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 1117012563684425818) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 136347898544180) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843240136) (lf 1080989263351119972) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3522871) (lf 1130534362850115672) (lf 3522871) (lf 3522871))) (node (node (lf 101165808386184) (lf 1008892084880883740) (lf 101165808386184) (lf 101165808386184)) (node (lf 5033746499) (lf 1035937872303685690) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 1103492968776024076) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424627) (lf 747672309632122888) (lf 3424627) (lf 3424627))) (node (node (lf 53330676293661) (lf 1116987273641410604) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385855918090) (lf 8043744292016778559552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194289) (lf 1130534358689366042) (lf 16175194289) (lf 16175194289)) (node (lf 105562444922932) (lf 747674508655378444) (lf 105562444922932) (lf 105562444922932)))) (node (node (node (lf 9463472261) (lf 1008911878707740736) (lf 882796791127900198) (lf 9463472261)) (node (lf 11476942986) (lf 1026930672914726964) (lf 11476942986) (lf 11476942986)) (node (lf 52232775720983) (lf 1026937271729553492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 126453166194790) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1130488177992351752) (lf 15101305045) (lf 15101305045)) (node (lf 3260747) (lf 6493920521460625080328) (lf 3260747) (lf 3260747))) (node (node (lf 120407194837147) (lf 8265042150715703230492) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 981902372551442490) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255434215590) (lf 1103486372243030036) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539327) (lf 8191147077034557440008) (lf 3539327) (lf 3539327))) (node (node (lf 15100813457) (lf 900814490588217388) (lf 15100813457) (lf 15100813457)) (node (lf 13758980237) (lf 8486529200181396406336) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 1130525562998865952) (lf 2023635) (lf 2023635)) (node (lf 125351036878859) (lf 999880487445512212) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 1368199) (lf 1117002668079775816) (lf 909831590682116158) (lf 1368199)) (node (lf 1062944631225090188) (lf 981902372551442484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 1008923972731666518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 1130511271360757822) (lf 3227925) (lf 3227925))) (node (node (lf 1812111379) (lf 774704901304713244) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1130511267736879112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342681) (lf 972852292208476168) (lf 3342681) (lf 3342681))) (node (node (lf 88521223397525) (lf 1035913683316555804) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167501956) (lf 1035953265466703930) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 827465) (lf 138000118136854) (lf 827465) (lf 827465)) (node (lf 1008892087498440732) (lf 972852292208869384) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 12013887651) (lf 981879283881033772) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 8265105225299742343240) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1103492970386636836) (lf 8121147447) (lf 8121147447)) (node (lf 963870384875814966) (lf 999903577189629974) (lf 963870384875814966) (lf 963870384875814966))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364538) (lf 747687702794911780) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 105557411708980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 9150666034429723279432) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 1103500667102363686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000834017446539126980612) (lf 1026938371845161046) (lf 999917870841004102) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1080989262411497524) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384969) (lf 1117012562812010586) (lf 14564384969) (lf 14564384969)) (node (lf 3309867) (lf 134705073340486) (lf 3309867) (lf 3309867))) (node (node (lf 10256777044239291965446) (lf 85769020932124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764448) (lf 1103473177566429196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457387) (lf 8781370829800298774536) (lf 3457387) (lf 3457387))) (node (node (lf 6375596059) (lf 8412535047308448284716) (lf 6375596059) (lf 6375596059)) (node (lf 14564270277) (lf 9150485886046581620800) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 1130496975293464602) (lf 69826438324303) (lf 69826438324303)) (node (lf 1080958477629521964) (lf 8781316788803793485836) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 7158066364012550996100) (lf 9060565050) (lf 8191147093527231856678) (lf 7158066364012550996100)) (node (lf 401417) (lf 963875879145439284) (lf 401417) (lf 401417)) (node (lf 1531272257522401300) (lf 8855401042256591503444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3219847) (lf 1130534359763107882) (lf 3219847) (lf 3219847))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 954863182198292534) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 1080990362862747750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 5682227753418909384712) (lf 3547567) (lf 3547567))) (node (node (lf 118759605141640) (lf 1080949679992553500) (lf 118759605141640) (lf 118759605141640)) (node (lf 14161633475) (lf 109959619084346) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 1130525561656688652) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424633) (lf 8781397851398063046664) (lf 3424633) (lf 3424633))) (node (node (lf 10625756967207516225552) (lf 7822284272944942678060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119860459298954) (lf 8265123235300205346880) (lf 119860459298954) (lf 119860459298954)) (node (lf 974931) (lf 1130496975696117792) (lf 974931) (lf 974931)) (node (lf 116557292929076) (lf 999880487445118996) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 8781559997477323096102) (lf 10000375941)) (node (lf 26941055131661) (lf 1117002666804314164) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 8265123247394833252438) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 134703329247300) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 3959775259) (lf 9150449851752004452406) (lf 3959775259) (lf 3959775259)) (node (lf 14832803997) (lf 1130493675550572552) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 7453151213295266594824) (lf 3457357) (lf 3457357))) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840344261) (lf 117654858416186) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016421) (lf 1103492969312894996) (lf 8121016421) (lf 8121016421)) (node (lf 85770967089180) (lf 972878683709308936) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 14832738501) (lf 1035933475868033088) (lf 14832738501) (lf 14832738501)) (node (lf 2056371) (lf 1103475378200330276) (lf 2056371) (lf 2056371)) (node (lf 7113965579) (lf 855768595756695574) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 13490069641) (lf 1026932871938015243) (lf 107764488126532) (lf 13490069641)) (node (lf 4228259887) (lf 117654858416180) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1026938371241181270) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 1103500668712976446) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 7895981168451274506268) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 8486484158687564480566) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708973726) (lf 1130514566271811592) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3473755) (lf 6051225685288554807304) (lf 3473755) (lf 3473755))) (node (node (lf 88521223348365) (lf 9150666010240467468316) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 125352782102586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991305) (lf 16845832214) (lf 991305) (lf 991305)) (node (lf 1035913685531148316) (lf 8191264170624869285896) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 3557072931) (lf 8486529189186280128556) (lf 3557072931) (lf 3557072931)) (node (lf 13758963857) (lf 963880279876485192) (lf 13758963857) (lf 13758963857)) (node (lf 7986798679) (lf 1130525563267301412) (lf 7986798679) (lf 7986798679)) (node (lf 1035927978913873974) (lf 6272613645666841002010) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 1335429) (lf 119855827861562) (lf 855785095276511268) (lf 1335429)) (node (lf 1035927981061849222) (lf 117653516009524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 8412670172889455689804) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 1117010364661170262) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 1080990361923141684) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272277) (lf 9150621011627589025888) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 1103500669518282826) (lf 3309873) (lf 3309873))) (node (node (lf 14563942549) (lf 819740897981153308) (lf 14563942549) (lf 14563942549)) (node (lf 869299194036617376) (lf 1026926274868150330) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3244399) (lf 7010501413119470108680) (lf 3244399) (lf 3244399))) (node (node (lf 10805829787) (lf 954857684640153644) (lf 10805829787) (lf 10805829787)) (node (lf 118760746287240) (lf 9150503900445091135552) (lf 118760746287240) (lf 118760746287240)) (node (lf 110621361578709332299202606) (lf 1103486372645683226) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1116987274916986924) (lf 7010456379322219577356) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 2483101701) (lf 136348502523962) (lf 909828290939273254) (lf 2483101701)) (node (lf 58827831877675) (lf 1035933474257109044) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 8412724220483030745172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 1103489672657010736) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 123154363039840) (lf 1187975) (lf 1187975)) (node (lf 855785096552530086) (lf 1026920777309962294) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029675162) (lf 1117024657439916144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211591) (lf 7231754255613330292744) (lf 3211591) (lf 3211591))) (node (node (lf 50029725442067) (lf 7822284264148849655836) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412161093) (lf 1117004865827602490) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1130488178797658132) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 12953329823) (lf 864785693569187884) (lf 12953329823) (lf 12953329823)) (node (lf 42336231399437) (lf 8855419045659984740416) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 1103486373048336416) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 117653515960331) (lf 6272613642368306118676) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 13221666949) (lf 963880280480464968) (lf 855785096081817648) (lf 13221666949)) (node (lf 97318390292621) (lf 112158642372660) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653084887) (lf 8855419057754612645974) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162383) (lf 134703731900490) (lf 3162383) (lf 3162383))) (node (node (lf 10805715081) (lf 131950724382826) (lf 10805715081) (lf 10805715081)) (node (lf 483373) (lf 8486403093894271664182) (lf 483373) (lf 483373)) (node (lf 53332690034775) (lf 1130496974085505032) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424597) (lf 720650709317632008) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 1035947767908483130) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121016393) (lf 1130534358286712852) (lf 8121016393) (lf 8121016393)) (node (lf 85765799510027) (lf 8191210127429340741640) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 6644097059) (lf 8265096202707324796972) (lf 6644097059) (lf 6644097059)) (node (lf 15906480269) (lf 1116998269160849472) (lf 15906480269) (lf 15906480269)) (node (lf 9224480056518695862450) (lf 134702523777060) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 131950724382772) (lf 855775192826560534) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 221195) (lf 963886877550231636) (lf 122058139484230) (lf 221195)) (node (lf 7449468971) (lf 1008926169741606964) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 117656200757334) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 134703328313412) (lf 3244315) (lf 3244315))) (node (node (lf 10182836931262867980292) (lf 9150359765465805717532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 96114251527134608856825886) (lf 8486529194683838267446) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7010456377123196321800) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 900814488306352172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 126452293746746) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 16442245142) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94567328546860) (lf 5903624713299868942348) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 6778429477) (lf 1080958476085968940) (lf 6778429477) (lf 6778429477)) (node (lf 16175079625) (lf 8486511190180933402696) (lf 16175079625) (lf 16175079625)) (node (lf 16712130775) (lf 1130496976098770982) (lf 16712130775) (lf 16712130775)) (node (lf 1080963975456096310) (lf 828753601236353050) (lf 1080963975456096310) (lf 1080963975456096310)))))) (node (node (node (node (node (lf 548869) (lf 105557411708939) (lf 8191210137324945391642) (lf 548869)) (node (lf 1026915284114751620) (lf 864791188308672564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123158994157712) (lf 9150611991234194735176) (lf 123158994157712) (lf 123158994157712)) (node (lf 1117028512710705334) (lf 1130507971215212582) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1400971) (lf 1080980467862077524) (lf 7969876249829001691198) (lf 1400971)) (node (lf 4362477615) (lf 1035951066443415604) (lf 4362477615) (lf 4362477615)) (node (lf 123709622509781) (lf 8486529214475047567450) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277089) (lf 1103503967650562116) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 900805692213329948) (lf 10537312389) (lf 10537312389)) (node (lf 12886466742) (lf 9150620988537844842550) (lf 12886466742) (lf 12886466742)) (node (lf 193520556769312) (lf 137998104707084) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490145) (lf 6125039683181291503624) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 1026915279751774252) (lf 1302559) (lf 1302559)) (node (lf 5973286983) (lf 131949851967546) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 134705073340438) (lf 15906676909) (lf 15906676909)) (node (lf 918828887084204043) (lf 828743704692031500) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1597575) (lf 125353386082362) (lf 7010528451209908797478) (lf 1597575)) (node (lf 319525) (lf 7114014772) (lf 319525) (lf 319525)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 1130511270018580522) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 119853881704455) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 8456585268) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 8855473108646722584676) (lf 15101272265) (lf 15101272265)) (node (lf 3359031) (lf 1130534361910591562) (lf 3359031) (lf 3359031))) (node (node (lf 14563942537) (lf 954848888547131420) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 105561572507706) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1103489670241091596) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3482023) (lf 828753600028393480) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 1035922479140782124) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 8855392024062220468288) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1130514567479771162) (lf 1974385) (lf 1974385)) (node (lf 9328607284) (lf 7453223273088327909388) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 2483200005) (lf 900825487650652224) (lf 7453340380972290916390) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 954873077803057204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834291348) (lf 8486529211176512684116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 1103500667773452336) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 134699301388296) (lf 14832853205) (lf 14832853205)) (node (lf 3162443) (lf 666607513118081032) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897477251082) (lf 9150449837458353291292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1080980466318344250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135255904018658) (lf 1103478675661520916) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408255) (lf 792708305905909768) (lf 3408255) (lf 3408255))) (node (node (lf 106113677893777) (lf 8043681230626878980140) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758980293) (lf 1008911876761583680) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 1103500666699710496) (lf 2007219) (lf 2007219)) (node (lf 123151745187851) (lf 882786895523250196) (lf 123151745187851) (lf 123151745187851)))) (node (node (node (lf 319495) (lf 1035937874786959432) (lf 8191327243009885143088) (lf 319495)) (node (lf 792728653582860428) (lf 1080980466318344244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135254830153943) (lf 1008923971389489238) (lf 135254830153943) (lf 135254830153943)) (node (lf 3326223) (lf 138003608961118) (lf 3326223) (lf 3326223))) (node (node (lf 1450129) (lf 131950724497520) (lf 1450129) (lf 1450129)) (node (lf 434221) (lf 8043744286519220420662) (lf 434221) (lf 434221)) (node (lf 105784551419033653416149022) (lf 1103486371437723656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178841) (lf 882780298318888968) (lf 3178841) (lf 3178841))) (node (node (lf 18143888187405) (lf 8486529180390187106332) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 123152416636986) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 925797) (lf 137999715434518) (lf 925797) (lf 925797)) (node (lf 963856091224653852) (lf 8191237149027105013768) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 11476983971) (lf 9150548925446248644652) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 8486457146985404858440) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 1130511269615927332) (lf 8523817079) (lf 8523817079)) (node (lf 100064886734902) (lf 122058139484182) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 286739) (lf 109960491499578) (lf 828753601639006240) (lf 286739)) (node (lf 1368103) (lf 100062672109620) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 9150620998433449492552) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 137999849930790) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 42334217805837) (lf 981902375839809622) (lf 8191327250706466537534) (lf 42334217805837)) (node (lf 4362477585) (lf 123153758814260) (lf 4362477585) (lf 4362477585)) (node (lf 136904298930391) (lf 1080983764853407834) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 138002265882694) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 1008892084880834588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1116992771602710582) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 1130491476795719692) (lf 15101305049) (lf 15101305049)) (node (lf 3506533) (lf 720650711867850760) (lf 3506533) (lf 3506533))) (node (node (lf 6375612447) (lf 1116987273641361452) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 8265042170506912530496) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 1103472078994309146) (lf 69826572574827) (lf 69826572574827)) (node (lf 1026915279751708683) (lf 7453151215494289850380) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1335443) (lf 126450682773515) (lf 7010555472807673069606) (lf 1335443)) (node (lf 3288637449) (lf 900825483422728244) (lf 3288637449) (lf 3288637449)) (node (lf 1531272257522516036) (lf 8265105231896812109908) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 1103500667370799146) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 119855828156506) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 864791188308705334) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1080990361923174502) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 1130534363252768862) (lf 3244351) (lf 3244351))) (node (node (lf 118757994430600) (lf 1026906483658801180) (lf 118757994430600) (lf 118757994430600)) (node (lf 13624713411) (lf 109958276907066) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1130514566540247052) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3252619) (lf 7453232278088559411208) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808796176) (lf 94566456180780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177905) (lf 1103472079396962336) (lf 16175177905) (lf 16175177905)) (node (lf 109960223064116) (lf 882782497476739084) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 10000343173) (lf 1026926277485690944) (lf 909818389160575014) (lf 10000343173)) (node (lf 1417261) (lf 1035937872303685684) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 9150621005030519259220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1130534360165761072) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 1080990363466727526) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 8412580088802280210486) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1103469878763061256) (lf 15101305037) (lf 15101305037)) (node (lf 3293515) (lf 828743704423596040) (lf 3293515) (lf 3293515))) (node (node (lf 120407060603027) (lf 8412616103305648078876) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 1008923970718318650) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255904018598) (lf 1130507970007253012) (lf 135255904018598) (lf 135255904018598)) (node (lf 112159246352395) (lf 855785093397463048) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 15101075617) (lf 8855337969871575646252) (lf 15101075617) (lf 15101075617)) (node (lf 121509793849541) (lf 8855464081656258527296) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 1130534359092019232) (lf 2023603) (lf 2023603)) (node (lf 126452897726516) (lf 8191327227616722354196) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1122313) (lf 109960223506504) (lf 972881985465417790) (lf 1122313)) (node (lf 1062946280693858444) (lf 1008923970718318644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 8486529212276024311894) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 134702925660222) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 774704901707366428) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 963870384271835190) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 134699301781512) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359067) (lf 999873890375352328) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397517) (lf 1080949679992946716) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 125351439925306) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098313) (lf 134701985955862) (lf 8121098313) (lf 8121098313)) (node (lf 1026906486007955484) (lf 999873890375745544) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 15235113123) (lf 8855419034664868462636) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 8412679177889687191624) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 1130514568150859812) (lf 8523800679) (lf 8523800679)) (node (lf 981884783653765174) (lf 107756837699606) (lf 981884783653765174) (lf 981884783653765174))))) (node (node (node (node (lf 1106053) (lf 117656804573242) (lf 7969741127546529169444) (lf 1106053)) (node (lf 127005875298467) (lf 109955995090996) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 1117002667207360584) (lf 5839151123) (lf 5839151123)) (node (lf 136905573990584) (lf 1130522264866586662) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000834017453136398098442) (lf 1035945571099918422) (lf 8781650089261079969866) (lf 81000834017453136398098442)) (node (lf 132504104607917) (lf 1117018059967332404) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885015) (lf 8486529217773582450784) (lf 16711885015) (lf 16711885015)) (node (lf 3326251) (lf 138003608223814) (lf 3326251) (lf 3326251))) (node (node (lf 84023517546408279781031942) (lf 1080949679992504348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 963875879145439290) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939)) (node (lf 3506539) (lf 6125057697579801018376) (lf 3506539) (lf 3506539))) (node (node (lf 4228112407) (lf 8486322023603420708908) (lf 4228112407) (lf 4228112407)) (node (lf 13490495625) (lf 900825487046672448) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 1130500273828397082) (lf 69826438324271) (lf 69826438324271)) (node (lf 1080958476085461003) (lf 693631310174011404) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1089541) (lf 7114014731) (lf 855785095410728998) (lf 1089541)) (node (lf 1400875) (lf 981890277923356724) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 134702523875376) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 1117015861950873696) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 963870381587251254) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1117019159881777254) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178821) (lf 5903588682303826657288) (lf 3178821) (lf 3178821))) (node (node (lf 972878685320413320) (lf 1116978477548388380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235375299) (lf 981896874993221690) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103512759985618956) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 7010528434717234380808) (lf 3449251) (lf 3449251))) (node (node (lf 10805829789) (lf 7896071249239915102252) (lf 10805829789) (lf 10805829789)) (node (lf 981896882577490058) (lf 8412697187890150195264) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 1130500274231050272) (lf 811091) (lf 811091)) (node (lf 116553870114827) (lf 6125012668180596998164) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 11074117765) (lf 105562176995392) (lf 8191327237512327004198) (lf 11074117765)) (node (lf 24741897609229) (lf 109959619084340) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 8412697199984778100822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 138001864130628) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 126452897923174) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 864791192469504054) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1103473177297993736) (lf 14832738461) (lf 14832738461)) (node (lf 3490125) (lf 7969660047360073564168) (lf 3490125) (lf 3490125))) (node (node (lf 981871590655615114) (lf 8265096193911231774748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377215173) (lf 1117010363385823290) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 1130514567077117972) (lf 843877) (lf 843877)) (node (lf 85765396856843) (lf 999900281473581064) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 15906480325) (lf 1116998268758081600) (lf 15906480325) (lf 15906480325)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795)) (node (lf 9329000500) (lf 999883785980035094) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 900799099506311300) (lf 1080976068271767563) (lf 972885284000301124) (lf 900799099506311300)) (node (lf 7449485359) (lf 1080981565829988404) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1035945569153761366) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 1130522266477199422) (lf 3326231) (lf 3326231))) (node (node (lf 945853788618653843) (lf 8043555121041219354652) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 69823350956087) (lf 981884781439172662) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373598) (lf 1103500665089097736) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490139) (lf 6125012661583527231496) (lf 3490139) (lf 3490139))) (node (node (lf 121506840682645) (lf 819749693805723692) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 126450951569466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 138001460477974) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116978478555529244) (lf 8191327221019652587528) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 6778298403) (lf 9150611975841031946284) (lf 6778298403) (lf 6778298403)) (node (lf 16175079629) (lf 8265123239698251857992) (lf 16175079629) (lf 16175079629)) (node (lf 7986798647) (lf 1103512761596231716) (lf 7986798647) (lf 7986798647)) (node (lf 1035927979182309430) (lf 7010483408616565243930) (lf 1035927979182309430) (lf 1035927979182309430))))) (node (node (node (node (lf 1597573) (lf 119852807700491) (lf 882806693040783396) (lf 1597573)) (node (lf 126456052375686) (lf 119852807700532) (lf 126456052375686) (lf 126456052375686)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 1130500274902138922) (lf 2007277) (lf 2007277))) (node (node (lf 112711552835717) (lf 117656804900950) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953275011216) (lf 1117019159478976564) (lf 131953275011216) (lf 131953275011216)) (node (lf 136903762026697) (lf 1035951068054077536) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391797) (lf 1130522267282505802) (lf 3391797) (lf 3391797))) (node (node (lf 12416360585) (lf 8486322014807327686684) (lf 12416360585) (lf 12416360585)) (node (lf 106115624272048) (lf 1035933474257109050) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 134702523580428) (lf 15369789603) (lf 15369789603)) (node (lf 3260783) (lf 738665110377365512) (lf 3260783) (lf 3260783))) (node (node (lf 12819112095) (lf 963864884029112364) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 918839885556187200) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 1130507970409906202) (lf 16108085478) (lf 16108085478)) (node (lf 100064618266676) (lf 693631313126834188) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 4630585349) (lf 136347495383051) (lf 972878685722574886) (lf 4630585349)) (node (lf 58827831894059) (lf 105560230330420) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406084) (lf 8486511196778003169364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 1130511270421233712) (lf 3293443) (lf 3293443))) (node (node (lf 1302673) (lf 1035953267681312868) (lf 1302673) (lf 1302673)) (node (lf 1107989974287311026) (lf 1035927976698921014) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956933029609626) (lf 1103458883646619656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227975) (lf 630578719320277000) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 8043645193033766928412) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 963886874261880890) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365639) (lf 1130491477332590612) (lf 61029808365639) (lf 61029808365639)) (node (lf 3219847) (lf 8191120055436793167880) (lf 3219847) (lf 3219847))) (node (node (lf 15100813471) (lf 9150449846254446313516) (lf 15100813471) (lf 15100813471)) (node (lf 182524098199620) (lf 9150566950839874437184) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023669) (lf 1130507970812559392) (lf 2023669) (lf 2023669)) (node (lf 119855827861556) (lf 7010483405318030360596) (lf 119855827861556) (lf 119855827861556)))) (node (node (node (lf 13221798021) (lf 981894679258415176) (lf 972878686393663536) (lf 13221798021)) (node (lf 95119232770189) (lf 963886874261880884) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568621101266) (lf 9150566962934502342742) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211535) (lf 138002266783818) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 136348770959466) (lf 11879456905) (lf 11879456905)) (node (lf 483357) (lf 900819989488533558) (lf 483357) (lf 483357)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473749) (lf 738665108095549448) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236565) (lf 8265123215508996046876) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 119853881704506) (lf 125907840311429) (lf 125907840311429)) (node (lf 991335) (lf 137999044263958) (lf 991335) (lf 991335)) (node (lf 85771235573788) (lf 8781505937789120135176) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 9150503904843137646664) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053)) (node (lf 136348502523956) (lf 91264163037206) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 352267) (lf 963886874261880843) (lf 130854232637510) (lf 352267)) (node (lf 4228243495) (lf 119853881704500) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 9150666042126304673878) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 138001863196740) (lf 3277083) (lf 3277083))) (node (node (lf 10182981046450943836164) (lf 774704906270769180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96114251527134608588390430) (lf 8855464076158700388406) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 1103512759717183496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342687) (lf 693629114103578632) (lf 3342687) (lf 3342687))) (node (node (lf 990879889489084564) (lf 954857684640104492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 131948912394298) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 16844898326) (lf 16175177957) (lf 16175177957)) (node (lf 94567060160556) (lf 6051198665889813790732) (lf 94567060160556) (lf 94567060160556))) (node (node (lf 125905692565667) (lf 1116987273641803820) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101141137) (lf 9150593976835685220424) (lf 15101141137) (lf 15101141137)) (node (lf 16712130743) (lf 1130500274633703462) (lf 16712130743) (lf 16712130743)) (node (lf 1116992772206690358) (lf 7010510430214329516058) (lf 1116992772206690358) (lf 1116992772206690358)))))) (node (node (node (node (node (lf 548871) (lf 105562444922938) (lf 882790194058133530) (lf 548871)) (node (lf 125355399856260) (lf 954863182198259764) (lf 125355399856260) (lf 125355399856260)) (node (lf 131955087179920) (lf 1026930674659786824) (lf 131955087179920) (lf 131955087179920)) (node (lf 2039929) (lf 1103489671985922086) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 1117009264881107028) (lf 972881979022819390) (lf 1663115)) (node (lf 4362477613) (lf 123152416636980) (lf 4362477613) (lf 4362477613)) (node (lf 119311441764553) (lf 1035947768177016922) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 1130525565414785092) (lf 3211559) (lf 3211559))) (node (node (lf 14295474325) (lf 954848888547082268) (lf 14295474325) (lf 14295474325)) (node (lf 12886466718) (lf 1035927978309894198) (lf 12886466718) (lf 12886466718)) (node (lf 15101321437) (lf 1103466580496564236) (lf 15101321437) (lf 15101321437)) (node (lf 3514795) (lf 6493974564656153624584) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1035922479140732972) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 136347898544186) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 138003608223766) (lf 15906480301) (lf 15906480301)) (node (lf 954857688331354156) (lf 7010429357724455305228) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1204363) (lf 125351036928011) (lf 7453250308979743342630) (lf 1204363)) (node (lf 3288653833) (lf 131948912001076) (lf 3288653833) (lf 3288653833)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 138000118366250) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7527046286980976582794) (lf 119856096428122) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 1117024657037197364) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 9150621013826612281444) (lf 16711950553) (lf 16711950553)) (node (lf 3408183) (lf 1130525566756962392) (lf 3408183) (lf 3408183))) (node (node (lf 14564139169) (lf 963856087936090140) (lf 14564139169) (lf 14564139169)) (node (lf 4765294659) (lf 963880277192015930) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 134699570216972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359091) (lf 7010510420318724866056) (lf 3359091) (lf 3359091))) (node (node (lf 999903581619609754) (lf 94565114003500) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210993) (lf 1130522264061280282) (lf 7584210993) (lf 7584210993)) (node (lf 105562176487476) (lf 6494001588452941152268) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 4630683653) (lf 963875882433953856) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 11544125578) (lf 963880277192015924) (lf 11544125578) (lf 11544125578)) (node (lf 1761367) (lf 1026937270387376212) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 1130522265537675312) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 125353654730852) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 7822284278442500816950) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 137997836271624) (lf 14832853197) (lf 14832853197)) (node (lf 3195211) (lf 5903624711100845686792) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 864776898818342940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 1117009263874179130) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 134702523645972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441023) (lf 7453277314084833198088) (lf 3441023) (lf 3441023))) (node (node (lf 123705863938193) (lf 8265042159511796252716) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738507) (lf 9150593972437638709312) (lf 14832738507) (lf 14832738507)) (node (lf 2056439) (lf 1130522264463933472) (lf 2056439) (lf 2056439)) (node (lf 123154631229492) (lf 7969876226739257507860) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 581639) (lf 1080973871060746312) (lf 882809992917844030) (lf 581639)) (node (lf 1062946280693907620) (lf 1117009263874179124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135254830145746) (lf 8855446079352376918102) (lf 135254830145746) (lf 135254830145746)) (node (lf 3178773) (lf 134706147819630) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 136348502573176) (lf 1204243) (lf 1204243)) (node (lf 434205) (lf 8265105215404137693238) (lf 434205) (lf 434205)) (node (lf 105785658223678075989245982) (lf 1130507969201946632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227993) (lf 74771488489480) (lf 3227993) (lf 3227993))) (node (node (lf 2214830093) (lf 9150611967044938924060) (lf 2214830093) (lf 2214830093)) (node (lf 8412670170696942895236) (lf 1117015860944044090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121000009) (lf 134701314785302) (lf 8121000009) (lf 8121000009)) (node (lf 981870489734168604) (lf 8781532959386884407304) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 9150539933640156676168) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 134701180829732) (lf 8121147495) (lf 8121147495)) (node (lf 900819990092513334) (lf 104458302767126) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 548883) (lf 116557292929082) (lf 747685503771656224) (lf 548883)) (node (lf 6912663591) (lf 1116992771199516724) (lf 6912663591) (lf 6912663591)) (node (lf 5839167571) (lf 1035937873914544200) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 1103492970520854566) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 80999653353768227677749252) (lf 1008923973335646294) (lf 972885277557702724) (lf 80999653353768227677749252)) (node (lf 7583834161) (lf 1035953265466703924) (lf 7583834161) (lf 7583834161)) (node (lf 15101272279) (lf 119855224012890) (lf 15101272279) (lf 15101272279)) (node (lf 3244331) (lf 134704670638150) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856606773254) (lf 1026906483658752028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592289) (lf 900825483422728250) (lf 4362592289) (lf 4362592289)) (node (lf 15101304993) (lf 1103472078054785036) (lf 15101304993) (lf 15101304993)) (node (lf 3391851) (lf 7453205256490795139080) (lf 3391851) (lf 3391851))) (node (node (lf 2080595991) (lf 94566456131628) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 8412616123096857378880) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 1130493676758532122) (lf 69826572574823) (lf 69826572574823)) (node (lf 1035922481624170540) (lf 7969660049559096819724) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1597587) (lf 126453166161978) (lf 792724798580326438) (lf 1597587)) (node (lf 401445) (lf 918839882200645684) (lf 401445) (lf 401445)) (node (lf 1531272257522515988) (lf 8412679184486756958292) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 1130522265135022122) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 119856096591962) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 900819985864540214) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1117019159479009382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 5460866824533992112136) (lf 3277119) (lf 3277119))) (node (node (lf 118759605141652) (lf 1035913683047759900) (lf 118759605141652) (lf 118759605141652)) (node (lf 14161584323) (lf 1080973869248479290) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1103500665357533196) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375481) (lf 7969741112153366380552) (lf 3375481) (lf 3375481))) (node (node (lf 10625756950164884652048) (lf 7379562415175108132908) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 981896882577490058) (lf 8412679173491640680512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124990128) (lf 1130493677161185312) (lf 132507124990128) (lf 132507124990128)) (node (lf 109955995041803) (lf 8191327223218675843084) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 11074084997) (lf 1035933476472012864) (lf 972868784883286054) (lf 11074084997)) (node (lf 26941055131685) (lf 109958276907060) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 116556689129556) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 134702926594110) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 1080990363735162982) (lf 3288473609) (lf 3288473609)) (node (lf 4228341803) (lf 8486367065097252634678) (lf 4228341803) (lf 4228341803)) (node (lf 15101304989) (lf 1130491476527284232) (lf 15101304989) (lf 15101304989)) (node (lf 3342667) (lf 7231790284410349322248) (lf 3342667) (lf 3342667))) (node (node (lf 120407194820755) (lf 8486403079600620503068) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182403) (lf 1026938369496236090) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1103489670777962516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116557292929035) (lf 882806691161735176) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 8265006124671624773776) (lf 9150485875051465343020) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130305886871749) (lf 1026926276613275712) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 1103473179177041956) (lf 2056419) (lf 2056419)) (node (lf 126450682724363) (lf 720660604922314774) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 9740205138888510980100) (lf 954875280248963148) (lf 999903583229689918) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1026938369496236084) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8855464093750886432854) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 138001460543550) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 7084324429206577840156) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 8265123229802647207990) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245099679) (lf 137997836664840) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391835) (lf 1071931485487022088) (lf 3391835) (lf 3391835))) (node (node (lf 86322065875085) (lf 1116978477548781596) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1080989262411497530) (lf 47834058006599) (lf 47834058006599)) (node (lf 991345) (lf 138000520839190) (lf 991345) (lf 991345)) (node (lf 1026906486276390940) (lf 1071931485487415304) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 8338730055520019054755) (lf 9150566939844758159404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101173961) (lf 8486466154184659615816) (lf 15101173961) (lf 15101173961)) (node (lf 8523800663) (lf 1103500666968145956) (lf 8523800663) (lf 8523800663)) (node (lf 1008906381149601846) (lf 999917870841004054) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 1138821) (lf 117653516009483) (lf 6494019616045590200356) (lf 1138821)) (node (lf 100066766635142) (lf 112155286782004) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 2056411) (lf 1130525563401519142) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 1080981567373705302) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 125352782102580) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493385) (lf 9150612004428334268512) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 134706147213382) (lf 3178801) (lf 3178801))) (node (node (lf 10805747849) (lf 1116978477548339228) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 981890277923356730) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1103475376589717516) (lf 7181492323) (lf 7181492323)) (node (lf 3162479) (lf 6272631650169745866760) (lf 3162479) (lf 3162479))) (node (node (lf 6375596055) (lf 864785690750566444) (lf 6375596055) (lf 6375596055)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 134702523695130) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080958477897957420) (lf 6125012663782550487052) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 872488965) (lf 9329000506) (lf 882806693175001126) (lf 872488965)) (node (lf 32438747504683) (lf 1008911876090232884) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510599237829) (lf 8265123246295321624660) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 138001058758704) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 1117015860944044043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1117024657037197418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 6124949611188743929864) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 85770363158556) (lf 1269787) (lf 1269787)) (node (lf 1017928978064244931) (lf 1035940071326974010) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751)) (node (lf 3506553) (lf 7231889363602151653384) (lf 3506553) (lf 3506553))) (node (node (lf 106113677910173) (lf 8043645201829859950636) (lf 106113677910173) (lf 106113677910173)) (node (lf 119860392116362) (lf 8486484164185122619456) (lf 119860392116362) (lf 119860392116362)) (node (lf 811059) (lf 134702523744288) (lf 811059) (lf 811059)) (node (lf 116557561364532) (lf 6272586620770541846548) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 13221601413) (lf 918844284206678088) (lf 8781650069469870669862) (lf 13221601413)) (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 8486484176279750525014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 16443179078) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 126452293746699) (lf 11879456909) (lf 11879456909)) (node (lf 532539) (lf 7896107283534492270646) (lf 532539) (lf 532539)) (node (lf 8265136760400524181660) (lf 1130494775062216712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375445) (lf 8191020976244990836744) (lf 3375445) (lf 3375445))) (node (node (lf 981870491076804746) (lf 9150539909450900865052) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853765) (lf 117656200593466) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121098343) (lf 1103500665894404116) (lf 8121098343) (lf 8121098343)) (node (lf 85771235524636) (lf 7453340364479616499720) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 13758931085) (lf 105561572851776) (lf 13758931085) (lf 13758931085)) (node (lf 1859763) (lf 1103478676735262756) (lf 1859763) (lf 1859763)) (node (lf 131950455947316) (lf 747687700647411734) (lf 131950455947316) (lf 131950455947316)))) (node (node (node (lf 1138699) (lf 1117004866834595916) (lf 999906881764573252) (lf 1138699)) (node (lf 3154468903) (lf 1117010363385823284) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 9150621006130030886998) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 1130525565012131902) (lf 3162395) (lf 3162395))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 981884782781349942) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269340830) (lf 1130522262853320712) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211615) (lf 6272586614173472079880) (lf 3211615) (lf 3211615))) (node (node (lf 121506840682637) (lf 94561892728876) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 1080990361923141690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 134703328296982) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1116978478823964700) (lf 666609712141336588) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 3557138469) (lf 1035922479409578028) (lf 3557138469) (lf 3557138469)) (node (lf 15101173905) (lf 8486484168583169130568) (lf 15101173905) (lf 15101173905)) (node (lf 7986667575) (lf 1130534359360454692) (lf 7986667575) (lf 7986667575)) (node (lf 100064887128118) (lf 720660607472500762) (lf 100064887128118) (lf 100064887128118))))) (node (node (node (node (lf 1138823) (lf 119856096297018) (lf 101166076182564) (lf 1138823)) (node (lf 1035927981061849222) (lf 123151745237044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 138001058709546) (lf 2007261) (lf 2007261))) (node (node (lf 112711552966797) (lf 117657073336406) (lf 112711552966797) (lf 112711552966797)) (node (lf 131954281685136) (lf 126452293746740) (lf 131954281685136) (lf 131954281685136)) (node (lf 14564368585) (lf 1080987063388291168) (lf 14564368585) (lf 14564368585)) (node (lf 3473717) (lf 1103503968053215306) (lf 3473717) (lf 3473717))) (node (node (lf 14563844233) (lf 864776894657544220) (lf 14563844233) (lf 14563844233)) (node (lf 106115624272032) (lf 105560230330426) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 138001058463756) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 7453223270889304653832) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 981879282807029804) (lf 14966595743) (lf 14966595743)) (node (lf 58829174317131) (lf 7896161332227578953792) (lf 58829174317131) (lf 58829174317131)) (node (lf 1966319) (lf 1130511268944838682) (lf 1966319) (lf 1966319)) (node (lf 100064886702132) (lf 6272613637970259607564) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 999900283486847014) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1080969471201902644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406036) (lf 8855446078252865290324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 134701986136112) (lf 3318163) (lf 3318163))) (node (node (lf 1302667) (lf 1080989263955099748) (lf 1302667) (lf 1302667)) (node (lf 1107986675685277862) (lf 100062672142390) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 1130480481410842632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260743) (lf 7453115184498247565320) (lf 3260743) (lf 3260743))) (node (node (lf 50031738707987) (lf 8412580074508629049372) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 1008922871206674490) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1103472078591655956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 828759097586614280) (lf 3416479) (lf 3416479))) (node (node (lf 10805813393) (lf 864785694911365164) (lf 10805813393) (lf 10805813393)) (node (lf 182524098199564) (lf 981890280339488832) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056437) (lf 1130511269347491872) (lf 2056437) (lf 2056437)) (node (lf 119852807651339) (lf 6494001592850987663380) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 882802288686039088) (lf 1105927)) (node (lf 97318390243469) (lf 1008922871206674484) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060287959250) (lf 981902374967394390) (lf 122060287959250) (lf 122060287959250)) (node (lf 3244303) (lf 134704671424600) (lf 3244303) (lf 3244303))) (node (node (lf 1187977) (lf 9329164394) (lf 1187977) (lf 1187977)) (node (lf 532533) (lf 918834387998048310) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 1130500272620437512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490133) (lf 765686706262425608) (lf 3490133) (lf 3490133))) (node (node (lf 18143888236557) (lf 981870487788011548) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 1117012562409111610) (lf 125908377182341) (lf 125908377182341)) (node (lf 843849) (lf 134700912082966) (lf 843849) (lf 843849)) (node (lf 900805696441352220) (lf 882780298453483528) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 7896161336625625464904) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 1103486373316771876) (lf 2007269) (lf 2007269)) (node (lf 136347495333899) (lf 972868784883023894) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 614411) (lf 1008922873824018516) (lf 999910180299456586) (lf 614411)) (node (lf 7449468967) (lf 1117012562409111604) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438565960) (lf 1117010363788755030) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 1130514570298343492) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 819740897712701468) (lf 10537312403) (lf 10537312403)) (node (lf 96114251522628260181950494) (lf 1026920779055136822) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556818520) (lf 1130534357481406472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375457) (lf 7453178234893030866952) (lf 3375457) (lf 3375457))) (node (node (lf 990879889489084556) (lf 963864884029063212) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964805) (lf 136347495776314) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177933) (lf 138002265882646) (lf 16175177933) (lf 16175177933)) (node (lf 94561892663307) (lf 6124985642184786214924) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 125905692565637) (lf 94566456573996) (lf 125905692565637) (lf 125905692565637)) (node (lf 16174882961) (lf 1008916276150272072) (lf 16174882961) (lf 16174882961)) (node (lf 16577781975) (lf 134702523793446) (lf 16577781975) (lf 16577781975)) (node (lf 1116992772475125814) (lf 747682205236772890) (lf 1116992772475125814) (lf 1116992772475125814)))))))
set_option maxRecDepth 524288 in
private def p33549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35aa3c7c0bd01aa1e3a47bcde519a60e0c6f446479b6638746c98e311c56034413a807b01da001e1f684af000d08f630c8647047a020447b9111226a44e6133913783ca092a89ad111225639a2899c53506f544c618681aca2570c4c15a8304a22323dc6adcdf7044a386a4fdd115018518ee31d8673021d23de11e864704ba097c7198e4d00fa09bc47b8185034a06840ce8ead1b1236ac6e689d100c6034405b89fb1ab6386a87cc30d05560c126adc0d1044e33fc7349111024604746e6815d1ab527ee03581dd21f2085a47bc23d0c8e097c72689fb19fe23dc11390f91c35448e0c7810e93fb05b488c48f791ee37344fe830493f723dc6e681231cd123de0d4823d0c8e097c1858307058a0c8a11ec23d017e27ea11ecd370c8e44a418b8dcd019201e430d912b1c66448c4fd80c1034a06847568d891b5605fc0af80ed00c6274447b9111016e09dc70d82170556043c336866f0c5e18cc33f8679035e050c0a084dd047a25c24fdc64713f644a2891c6472252448c4fdc9fb060d448e69b864722520c5c6e6802d13ee36ac0af912b1c66186413581dd1c3609dc0328031019223dc03c8617034a0edc7568d891d4a274407684af224544be39e8678a25734dc3239129062e373406488f700f2093430b8259049637dc0168031008227dc6d5815f011e194c317867722560c1c0d283b71d5a3624752912d81da12bc0a1512b8c8e27ec894c61904d209b4892c0852249449e136912583be092a35cc73b0d71448e0a180b70cf2448639e865c800f050c33c867d0c6618ec32e86cb016e001c1d34317833a0c5c18346478c8e39a288fc67d0e3e1b2a88ec67f035d444607680632221446e0d689d7816e275c33f51198c2e445e0418154a22b174c2e3806b057e2732323d1030c8e3934189910f860e443605e829aa207067418a83068c8f27bc7198647049e37dc1298d3700aa02046e6910319fe443c0ad80a1221a2712887c06101a223dc137807d221e06940d08ead1b1236ac4e8911381da02dc888c65b0cba197c31786330c6e19fc33c8671035e050c26d8110a21f0c2c886c2b52217089c70d510380aa020430d80d304020284016811d02fa27de0d090fe8d1319cc38f868893ab19b439d86488cd31cf4334464793ee39a41898e4d13aa191c1018df70442386c880c2b5061527de18389d5a20227544fb51018c2e17442e381a51d5a362474c846708a2277a4fec3151cd127de2e885c7034a3ab46c489f71d3127ee1898e6893ef119c22889e693df021412349ed87960eca4eac61b0c2e17442e380bd017e06940d0819d1d5a36ac6e684e1095e275475283b308ce23cc1e5817e93c71d14387c73f0e1d080e101801b041523de0c48d888c8f191c4e688f693af1cec32d49d582b605740af8d5b1a6e274e02980a093a30fa474c49cd81820c2a47bc647060a0c2c0d281a1033a23dc67f8e6906263934113822d1c361e5c6fb49cb891e118247bce691b9a36ac756861b0252047475585131ab605f427e815d11ed271605e830a938301ac3cbc1dd042d191e32385c70b7e0b24307478f86460c1a323c9e308d2186430b85cf0b7e0bac296852b13ae27bc3c787970726427c4e289d113963a942f283a30c5227043a083f50c8e271c37f84dd09fd1e3e2df86190b9e14ac2e385570a8a1e3a3cbc617139a1e5c4fd89ed06a60d2c88089d48f1f185c4e4878f13ee27a41a9834b2202274a4f7c05d22160e2474c49d78b9e16fc30c852b0b8e275c4e7855f13f243e42a349d78f36185c4f789fd06a60d2c4eb49e38c32173c2e385bf1d56278c881852d0a56183402e89cf0722442e8528cfea2130074883c0310401441602890a4a207186430b85cf0b8e16fc295860d06a60d2c4fe89ef0f36275e4eb9101876a0e8c75250ff8c2e43f6041815893c743e475585d10b9e171c6c4854708c6185c4f1844b1d5a43ee0d284f893c715744f150f9856a39a287bc5e106a2134421e46458c8a1aaa0f3c1e703d2176a87ac5dd093a1832879c6df0c12190e3218736a1db43b43a050f181ee04b2877c5e50c551a7639f869ca1db191c3978608a1d717cc1b88454a1d3069427b50e78bca1822872d0bb0065438e2f8862aa1c313fc36c873f0e01437e0df90dd820e05f286dc5e1082e122c2698107087d4366208842ea1af131c31150d58bf61254868472b8e5616ea36dc7350db5434e07183228ddb1d0c37650d18bba1832867c4550dae1b863a186e0a19b0c8414cc2990185432e27f90c98e661cd438150c78bbe14ac310843ca18b11b4861c40f0859430600c802f06c5306e60e8569183542fe35f90bd8e3e19ca85dc1e103c6176a85cc087076d3f362e485d508c13ece7e68fb3089a3f2a85bc19f09e5184e2fc8612a16b00bc08650b3817603040e746158bba1852858c06901ba01d21d7c087075d42be2e3846116a5119623285cb08bd42b62878622a157141c31150a9881602f427a50a799e612bc67d509f810e0cb484f50a580d2037c851c39500e942860cf850b09e9427e1e283ae88b31164097509d89aa188a384c73f0e110ff61fe80c2a13718a484cc72f18cf1d0c3a04c3f8baa172c10b854a986730cc61f846f18cd30ce23984791865425e2f5860895cf106c20e803295b3136c20984b095af2b6456b847d15cd2b66239847515b1) (ReplayFast.packedGroup 6 0x1aae35591c50c2e171c2e88d9d23a638e418c91cd034639dc4e5c2d914fa138426e8a7313962a1a8e6c0830c2e05640aa861b005a006407791cd0401474e041861705060c848e8c19b038205528e7c4fd08961364230851318c9473612f8182a39718bc6fe46ab85ae1aac8e4c2d91479471e39f86ee8d570b648e291c7154617c415186ab055e08a41128ddd1bc20c4c6ec46ab8c2e29f42f8861b0d561acc3a5862b05ba136427084dd122629cc54381c9091a144a8e3c2d90b7e173c30c85690a5a2a428e2c2d91549432628090c90c111cce39a8732a3870c5c89450a789e2429a8e0c73f0db146fe2478512a37b0edc73851bb849638828dbcb7f16da154c5ba4ad1861a2b448db8b8093ff269c4ff82f1137546e65688b1e961736446ce85d30b8e357416182ad157e2b4656882ed05ee2f5a568cb0b05e22b428dbc2f5157d46d62f784df0c5546ce0418246a363068418551af833603bc0ac51ada32a35728d5c19b13f9429e26e8da893cf020c30b89e69bcb020c30b80370072348c6a689e781de05bc0ab478b87ae02923a0c7430e8243ba3c4cd930aea36923c3d0a719950a361468307014e445414183230b8e17444da84671ae639943c38de513cd1e1e8a280db0ba2171c4da84670c3616fc30b80c3002e1e2c3c48125214a138408b843f1d4e3ecc743842b0f0d26d630b90a0851b029c4f782830b8e17440c281a1034a067489f8323060a119c15589b51cb239941f48285051a35cc6cc845101da45fa4dac617137e26dc4da84e11cc9447e13782711bf523d60318e311c4e23d40cb911ea3530fa470651a789c2361a8d2c22d1ba1467e07789f6814f0a0c114862f2206186c8cf919d034206942cf80a702fa041408e822f0466335c66981dd0401029e05388eb22c70b6447640a7817a02fc053811d13a6458c8d2815f0466333a8d2c2331995458e1198cbe93a702f405f89d2814f186c2df85c70ba246840509163014e015c096844307e2468e1fa8467095546868d091a31a06057468451a382ca057c69d51a19a7a362c0b18d0ca33f0b2c1648304a33b0c2c1628306a337370c0c48d7ea333269c16c8988a32f45d46ae81871ac1465608780ed01d234ea8c9c241224302dc890868ca30f1cec3454d11a30e344468c519187d6463e8bc915ca31b00dc048518b83ae14fc1095189819e032c65f518784ae094c6ea51818d0645f6396864c8c6f05740d6462f800e452431b86171ad218bc0c48197230236c28a4c07700f601f46c88dfb0342452231bc0d122fa36c2317c0071ad245ec031823d230609d405b865b0cbe18bc31b867f0ce2461c6d88315060a0aac0875187a2f6018c30b810f02220aac2238305061a06cc27d84f11c2e1144706518582b606b28c1c3eb1c1946068508e16a2ff018c05b9147022945f6067812319ad45ee07380ed13ee36428bcc617010e0ecc1e58d28995b14dc656517781a2033c66751758312063c6c54d11849e3442584cb0b1612163c58051738ba6171c0ce9103057e0c2a8b8ce110a7e3a328b7c73d0ca945b66c8853f1b4545ae02a80a08d0f1a1c8b4c73d0d19459e0c3815f016e02448b2c65b0e76194a8b1c081009602828b0cb7b0b1a2dd28afc61b009601340c0515d87ce0fac74646418d8602dc3208664a2b718dc8acc65f016d455e39686bca2ab01940338e0c93db020430b89eca2a7174c2e382bf06460c128a8ce41229f0cac228837aa29343fc3c8c02d04950eae1f58e40800f001c89489ef047a0eac3c88e1e93d719c408748f581ce03b44fb8d928f2308f400383ab00fa23d43c88323060a0c1c1558185034a06844f5479191ea08f400383ab225206743c88d1e8c7f18fc05b479180d6094c3c8914381c6030a6f2c4511cb11e4604387910aea397247ac23d000e0eac71b4633810e030a1d5d12913de01ac30d8617056a440c1858217017e06140d281a1006207440ee817f076e0eac3198db51b2a346c6ec8e1d1c96390c0af84af04aa23d2319c063227e37948a18633049e094c688514384ea370c6968da51d4203440af83ed2225379630d817f0c2e34646ea8d931b6638ac718825702be12bc47a43ab817e27bc6f28d6a800f01ac00381dd075608f48a18185034a06840ce8323060a0aac8a4514da28e02da31dc63b016d452e3968670a293020489b913f1c6e27ae13a8d731b72366403180ed01a2043c4f591478ce21cb432f463b8c7619828a2c23319c5450e3c780810d3701ac061463f8cc60a4431f869aa283019c6be513f80f601f46c9513d80aa080289dc73b0cd9001e003806b226b173c2e385450431444e0319112a23f114408a49eb9ae6399403183ed016d191e03583ab856a085a003c619010244dc133823d0c36185c00d802d006227dc89d80bd030a06940ce80a501420edc0be83b902b6191c01689f703a2186489b826700fa09ec89a8063000e27ac6ca8e4b1c8603b41f684af0aea0eac88f81428cfb1c7c33e49eb845a093c3198e5d023a33ca319c27b00fa185c1f3857513d6090434686330cba02dc0688d8b095e372a003cdd91b1e36bc6f98ded01da0344003513b8c32020489b8267060e0c2c15a878f0646070405051358c3244dc1338de506160ad46b94de5805a27dc0188617034a0edc6b78d651aba35fc6c3824f0aea12bc4f546478c8e)) (q (ReplayFast.packedGroup 6 0x191a5b7c2d916dd477616a8140a3b70184063808f00de47668be8656a3af03b408751d185aa08fa8e7c41309b612ca4ffc0e113fd46660d0830693ff066c87f80210106030a352c41108590946053868b04a227fc03686a5058a466416f82d71449472655082d916f9272e4e580b6a333472458f49ff8106174c2e38619033643fc4fe802123860b0c89b826901c2030a128d1990d16029c03691cf23a21a94162825103424672128d1b31baa37844ff815504a237620aac0830c36185c14d80bd01ae05548e9d0ff01de060a8e8c68b2332473c8d98083014e185c0cd815513fa37740e081bf23a237844ff8d11053637628e8c317056a37641138dd0a39f1a2c05391a70402174c2e3802d03ba27dc16151a78106186c30b801900b201540ab81590336060a8ccc68b014e01b48cc91a70d4a0b148d7d1af144946668cc81f7239b0b6c51251998d16020c0f8819b13fa43fc0169199238b1864125826aa35f0b5c51e51a7814e1a2c03686a5058a34ee16c82df163d1a962e985c70256467c15e469180c203340c481ad021e452c341468b8d2234ec34586a519951a2e345917584663652352c11d1b311a2e3488d3b014e174c2e385d10d16047408f81171b4e362c6ae82bd0d4a0c048538da92273118c857c61709f1429e30d85c70ba2473a345cccb0d161a4469d81211b311a2e6d383910d151a966d3861b0b8e174418b8d8b060e06946ae8da908c2144c35250a39b1e2c2e06b825f05351a2e03086911a76029c1558231045636646c78d9100b2077415a82011aba367408c824d04be09648ba8d8b1a12364c89f80cd006e09e403786490e7619b43458697821e00341204691814e0aac07b8d99058a1a4409181271aba332c6d3806300721a5c6ce8195232a19b439d864904663654070829b072201bc0638d0904be08c46c74697856a0c5c5b24691a32e1a5c6ca861b01ee05f46cc80a7058a2f548d08c651b1e035c04082ab214636745858d5d226e0a6c03191951b2644fc126867304f2075438f86909617029c6cc82c51615428e34b8d950c3603dc0be8d99014e0b145ea91a118ca363c06b82ab056a36446ae829b00ca074c8ca824d04b619cc6c9913f0e3e09dc348c69104812f564a182d712611a5e30d80f702fa1a5c4898ba385b224c234bcd8b0c3603dc0538d99058a16fc2e88697087e2e8c1888d9d056a08a46c84ba3974628f234bc0f72342362c06880a71b320b2416282ab025235748cb8ccb00c6465401c822d044e19b46c78d910e76015415a81dd0c921a5c6ce820100de09cc188824d052215b45ea4ba381f22e8a632c08101ae097c8b54b6d838205f25b2cd91044e365231ec69300261bec31e4b438032012c596c18302ad275e4eb81b093971c7c33049a78c36144c2e385d108c235a46d88e171c2a1a9622584fd18c9029e35289cb0d4a029c17b91c48d57045c08e831e8d4b1aac6ae86ab106e2e040538ad123720bac30b86a5126205540ab80bd0346066c00c80ef1b0e0c846b08d390c4a05946c48d050b3e0a5405046a58d562e040538ad123720bac35280ef02d643fc19081a31b0e1894377cd890db316ac2cf46a58d562afc5c085f10c3616fc2e886a5087e1b648538b7e8db3185c5ae8b81091212645a984f1234d1a963558d39014e2b448dc82eb0c362d0c3528d73144a0704165832103062dfc36c846908f610ac0968b2d072a35e236ccd830252331c1118d6504be0b944d346a5968628943558abf170217c40538ad123720a841588d730d4a0b2c3a18b7f0e5e428c30446ab957e2e042f888370c2e2d740538ad123720bac2e882ad0d561b641658a2516fe2d945b690a71686104485186090e621cfc37791d30965429e5c0861716ba186c2df85d1087e436c2348b530c12104c2708731238e12ca5b6c833106e185c5ae8b810ba224c40aa8157034600b410b8d411c2e03e42708b4316a6122c8574b65814e2b448dc82eb0d5620dc55f86d916ca0c8451282ad1066186c2df85d11b2234ec0be87971262085c6c791a101f2006c0fd80d716862db4051835b08852d961658b7f106e186c2df86170ba206ec0e081cd024e05545b2843f23ae369a36cc6171b32474418f46ab814e20dc56891b905d6185c3558b7f059636648d7831e8d572afc5c085f10db2428c3558b42a14711a441988370ba211e423d846f16ca2cb45a990af09da0ff236cc0f70c2e2d7430487310e7e1b6435590d916851aae0838a2505ce24c2321c6430dbd029e35580a71b3a185c41b8e51214e353489c815900320554419861b0b7e17448e68e75087e2d0c2158e6b23b22d940e18183025a034c85151d98b7e171c23c860d16fd473630b913916ba2e048e68b6509ba13d473b51cd894e12945bf8573165944e630b8b5d170217440d191cd1ced429e30b8b5d1702174407790ff034639dc2708121215d029e3558a25106620dc18280a72362185c5ae8b810c3616fc2e88d991a760c540be893101f22d0c21f849b0916429c5b240a78c32467c6cc91d51b2a47646c781f70442029c89c8d90a3b3467c8ea8d950f2e3644113811d1995475e23c8b42a3ab0c4c18251d389b2473627084dd16a642bc2478b648d571aac4e5c2d914191aae16b91c90d56394418581a11b311aae355830b0d5647140d081a51b52185c2e385d11395) (ReplayFast.packedGroup 6 0x1ec8eb866d0ce61cec38f86530cc2356405b89d1046237424e8c0b11b2201ec18680cd017a0a146fe8c6505363454126803713a135662e785c72306386c568c54b0b4527460af808e91ef38cc8f08df68cc7168c7264239861a06a4058861b02fe08e447b807b0c3606a4058817f00c2061447b91d70446089c338872d0cf603b40ad86630286050425789af1bb2392c11a81a523c926be8f78b0b1be637540d291f91bc123de0588227044626ba331c15b019a02c40c280610c2e198c38f86730d0a475c08981af088e13ec2788da308a236a2331c1a9019a193c47b8662935f428c6ca48f78c3606a4058817f13da00ec6f6822711ed198e30d80b102fe05f4030806d00de089c11186631bda23de5858e428cc7014c05f861707660edc1e888f7013e441a11cc61b035202c40bf815b019a06140308d9100f603b48eb86730ce21c7c39686610cf605040a1823913da384211cc07b030a174c2e384af1c2e06941618e0515a20bbc1d280b68163061405f86170ba6171c0d081a3033608ac33180b104720b0c8d58e051c2e36c490a8de91bf646cc125824d005a00c40ab83b702b6384403f89af0622480c6fe920123de1c7c68a8659011d26be90a91ab035a1a4434291e70e3e350432c89e7011e345211cc19b034202fc30b861923c635646f2823907ca0fb41f489d11c4e167c6e08e6f1d1a16ac1d9917913da0f1419082691c820fc473e831104a60e3c4d74de580fa01e403f8d1913d727b47154239a3c602c4331819b0342061403082391c4236cc0669131016e197c6f2872d000627aa898d1e3050209cc71986d91c393796331819b23c636cc06681a11c4235640588185017a02fc03086170cb6197c39d872d0ca619fc338810f23fa039c186831102ae38740ad829b226609340474239a26202c433181a1030a018411c80031bca043c13c914c847344c46ac80b10cc606840c280c1017e018430b823902ae00b401780e7076e043c339871f0cc21afc05b8279043239c429a914f1cdd44c60cd806d019a45dc06391311b6908e60cd806d047248240d08239243e056c6ac80b10cc604dc128819b030a018405b865b0cbe1984899873b0e5a1c7c90e867f0ce21abc129823b022636d471c81af09be0bfa90fc27904de38e211cc15b1ab206840c28061047244c489980b704f209ec36c8e78a26702c4331819b030a018430b865b0cbe198439d872d0e3e19fc338810f022603a4899920123fa06bc26f82d716c144ce68689e71a7944c609b82510336033468689ed2266370a11cc15b23c604dc128819b030a018404480c7243a093411c8255016e196c39d867f226207748d38200a43b031c6ac80b10cc606840c28061011e195c32a872d0e7a19c432e8113016e114490dc2791cdd35668f180b10cc6066c0d181a1030a02f405f80610c2e39dc6e58e31019a01f413c921b016e196c32f873b0e5a194c33f867123fa043c186831101ce000c0748e4b02ae356414d815b13ce09340478d32a437478c0d18e3100fa02fc30b92171d420edc74a802f065a0fac0ab8e871d5a056c01e838313da167c69985ab23b6094c725521787c63a52058c0b103460aac1158e17242208c46f940b18456066c0d08185017e018430b80b1235638146d891a9242a37a46fd91b304960934016803103be055c1db8dd102b6384403f92170e7a19540478d1523de48661168dfca42f197434080b705e606b26f4c22b2352068470291ab026e09440c2806100fa09e405b865f0e5a1af46f48e110aea386c2cf82330b5637f290ac037007234544f38d40a41f018401e838f00dd37a611591a90cc602fc0308617076e3834192832d08a20dcc1c18e08816302fc30b91e31bd202c41f283ed07d22744713859f1d1a0ecc1db9179078a16ac01780371cfa39040ab838f04a6056c8ed5205850238ca6f4c2311bd144ce2ba92049bd337a435e872d0cbe0aac0cd81a1030a018490891331bc236bc03e8279019a02da6f4c2ab0cc6030490782310f2e02fc030806d0c2e37b41db8de9064a0cb422888f706e544ce8f192111ba9087e06080bf0c2e39c41db8e6f00620c942289133043d484e2288b56a42303043cb520f8556198c0608061042e08740ee8535229e482e1188de88cc7198c155920aa3ff0e0c1ba46ef8a6a0862331c663046635ba331c1a31b0e47fc0d08d75045635a48f18d6b04f2066c6b080cd030a018403e80b70cc61bec39086610e3e1abc06082311aca077410c85350dde48360c280bd0c4a166c17e85a5061a0a7a905c22b1ad203043cb82311ac9482606691771b69481e1f689d0a40b1b646e652038c2e2bdc1788ab6a4031a143398185017e018430b810f0226039c26d815702b606ba8fec185017e018430b810f035a039c8fe51ff87d235f28fec15b02ad47ee71c82ad1add44c60c280bd0c3209ac6d79131053547e6076818f00fa0b54156814123ae452c33d51f795a22c7a349c6fb0d2537666ec91251c3947d68fa8daaa3c3077c8f051f585aa38ca8f9c3b71c8547c60ef82688d871ac436151ef8102096c12351ed85b224828b2d165016d47ae02a825d03be08028f4c65d016d46ae06680c71b6246ac68a51e781d235a28cac617232a043c04180e702ad479670e82d51c71478e0429136a3c3021412c8248a3bf0ad4190464783ba))) (q (q (ReplayFast.packedGroup 6 0x2c401a91e3227e061406080bf00c2185c1ce83b3076e0f144f683b922a638cc71282810dde02da8a9c031244a488c058803523c644fc0c280c100c209e405b91530dde3a2c6cf862505aa13642e385d108ce484c6bc46ef8cbe1cb435e8325006201841c186ef06e9454e058803523c644fc912818500c209e405b865f0e5a1af40609167033e1bbc8a95167816200d48f1913f244a06140308279016e196c39d864922ce48ac6df516784f24894058803523c644fc03092291af234146ae803d22cd48a6058803523c644fc912818500c209e405b865f0e5a19c432d873b0c9203049148d9f245700f41c1806ea453475c913c2ab042d4896911803523c602c40c2806107d60fa48ae8dab1c6608f475689ed1cf2067c69b82d51b9a36240af8276a4471b643315221888e48760768110a43326bc73b819d1b9548568958e64a41344ac6b94663806a02c40c28061046636543318e39034a001c6b78e4b0b4603b429a8e4107120fa42288111217e0de2331c03523c608cc70e80b11b2a02fc30d861705aa198c1d58e4d0b3e39041c483e907c6392c721819f076627b46da83f102fe346c901c15f1241198e11986631c8147ce2ba82450486003417481408cc702c401a91e3227e08cc70e8279030a018405b865f0e5a1af405f86170712198c1ba8325065647ca331c5350a6e198a900c031042d4636228862516ad454e05f80610c2e3a841db8e95064a0cb48a9421f830a463405b865f0e5a1af410f82ab1cde11448bf51ff806a478c71080b1227e02fc0308617007607540098241064a46f62ba91bca2bb457474c83e31d4947f632d80b6a3cf27b473851bb86220b544cb51aba43e09cc71051a5819e16ac6da518d87d239ba8bdd17b04fe0a04702517b9c3609f473c516b93da34da8a9d1ff1d0d45362578e42a2931894257913385a22d82851c57516b9379606785ab1add00d601a822b1ad1350612682469597168c2e785c70a9527462ba8e20935f067c0d28dbc8e531cfc39485ba8f1739dc8b98dca806b08ac01a464d8e5a19c48eb42399b52067c6c54035806a02c405f86170ba6171c2e88d911b6245cc0cf82c31c0a385c11c862d095e38441db8e0d08ce00c4228824b1bf60b5455a82f516ad18b630b920305da0bd45b04239806a36c40cf8e17235245cc70285d30b8e0b0c0588d9100f6061405f80610c2e08e470d859f0b4a18b46fd824b048e00c412683b71c2212bc31782951bfa033c139863e8c5f185c5658bbf05ee2c5a316c0351b62067c70b91731c0a02c46c886170b8e174416a862d164a2c5c2708467162918b601a8db122e6381413c82391c36167c2d2819f1c2e46a40db862d1bfa0c64700462d8162364403d8185017a02fc03080cf0c7e0934129824f1a2a45ac6e84239806a36c40cf8e1722e638140588d910c4a08e46fd82d503762c9211cc0351b62067c70b91731c0a18940588d91017e185c125803103be0edc6e88e11095e2efc7008319243100d601a822b0c5a08e415591d51c0108e63168239006a08ac0d28e17235245ec8a480b11b2203340c2806123ae1a44339815f0e3e345433091ef016e37ec13d86d91c3518b601a822b0352173c2e38dfd22a62b443174035845600d40d480b1034e08e40c280611b22381407691d70c5a1a443388d1502b605743968d410d5a274c3268dfb04f2058616a82f8806b06a405881a7047200d46c88e0502c21e2a326d1ef04ba19323c5c62d1a2a02c46c880cd030a02fc030827705aa37ec12591ef03be19368d28dfc8c5b02c46c8807b047203340c280bf00c2057c0d682770d0a0b5438f8dfb0cb2091c1268037011d09de076807b1ab2050201ac1a9016203340c280610c360ab46ce807b01da00d40ad817d02fe26bc0d6805306421a0c34291ef0e5a1c7c710864d0ce2198413b8111016e18b4037836f1cdd18b605e80bf007600f46f08e6b04be1e2a01ac2ad006908e6186823905560c144e882ad135e00d68988de501623674076807b0352069c0668185017e018430b803500de192439d862d0cda004c0888325088e0edc2788e7109f6428a01ac0bd017e00d401b803d1a4637a473550a38162367403d80cd030a018403786490c9a1cec396862d0d06004c0d78329214639aa898c0bf03a2075c8dd4de586fa379473583831cdd37960588d9d01da01ec0d481a7019a061405e80611bca0444336873b0ca619fc85181af09f610141dc83d7231a348a851c0bd017e05740af8d4d1a46014c6f4c3d70145379630b8de4935f02c41558305055a367407681a9034e03340c280610c2e056c4d781af0d061cb433881111bcb111c27885091cea113473749af8c3606a4058817f05560c141568d9d01da069c0c280bd00c2185c27d84f1088e0444336873b0c9226bc1be8e6f070610141eb8e6a935f186c0d480b102fe056c1558305055a36740d384d9019a0184037803b044e26bc8fd4d598c2e19ec33c872d0e7a19c4340811116d306bc22384fb09e12746186823905560c1406681a901620614030861b1b22381403d80ed05da0bd470089d102b605f40a08107024219ec33c8b491c2a1cb439e86710d02044423581ae93a302c46c880bd017e24dc0ae815f0356350468a8b6900a604840518e1507ae0fbc704838d166508e606680b1030a018411c822b1b22) (ReplayFast.packedGroup 6 0x14445ac4035830a02c401a91e3227e087c09f819d1bca04e406781f513d6477433d872d0ce236240768061088e044287cc13f033a07d46f282d51cdd379601a81f521f127ae2cf85ab1c81087e0fa8139018e45e474681f5027e067c2578e9483eb04fc0cf819d0272031c01a91e30c2e171c2e88467043e07d44f5918d05aa2d745a58b61234a15d43128de5229a361a8d2cead08a236228c6c5d10b8e119c30b8e771aea39e4691845113da274c62c49eb8ba2171c23386171c4235ac7188e3308a2189462f41f5843e174409f819f0b8e119c0ce8139018e033c01a91e30cc627ac59c82d5229a379425781f51c9545368b5918d227b27b46994de59d4a3a84312923483eb00d48f18139018e04fc0cf8663033a2ce416a89eb01da087c05680b1227e0cac2578ead1a6615d40fa8df318ca06dc5854b399cee348c25791e693d70bfc4f68d048cc738c468c84af13d5087e2e8813f033e171c233819d0272033c01a91e30c2e167c6f2821f0b564794725863d88a22d2a10fc139019e167c09f819f018e16ac68d8e4b13da453209fc139019e033401a8db5027e44ac6dc413f827203340638d0d13da370c01a91e31b6604fc6e685750c2e36f410f82d506522d746df83a107ae2ce210fc139019a031c68689ed1b8600d48f18db3027e37342ba80cf1b6a02b4058913f1b7a0b546b080ed03ea36bc0ee825f227907d6030803b03aa18f4122413f827203348d2859e827302c409c8da30272198c058803523c644fc0c28061043e07d40ce819f231e04fc05b865d0e7a19e48ff51dd9b12477473c51ff9afa389c73791dd81da356616a814696d32da46e046658cca02da10fc1390cc602c401a91e3227e061406080bf00c207d40ce819f1cde463c09f80b70cc21c7c3579223043d34a616a857505d2090a17fcd87095e35fa10fd1e31c4e0b5430b8e991d2a12bc3128e8d05fe0edc155920083eb07d410f81a5027202c401a91e3227e06140308dc11afa34a40768d58a31f486c87cd1e31c4d34a66be8e271cde03b48ee4b6982be463c74c49af8e5a18d213bd167246d087e0ad81390cc637040af8d2918ca482a0fac663006a02c40d3912b0272396209fc6d9240e3a5209cc0b1006a478c89f818500c2488c91281391b56364c902827b016d04e60fa9223006a478c30b813f027209dc5ae89af034a388473c821f13a715d473849af8c2e04fc09c827716ba2d8491180b10b9e171c0d3823d0b2215145ad4277827e04e40fa818500c2274c5b481a5135e09dc6ba4b69827e489491180b1006a478c89f818500c2069c11e8b69016e09ec91580ed1ad52da64e9813f21f1274e09f9225244604ec4e981a5245647fa09fc1f5244600d48f186170b8e17440d4819d033e48647108e79043e35d423384511ce215d42578c58827304e40fa9225244602c401a91e3227e0614030813f16d202dc91c86170b8e174423381a7245208f25b4c1f50cc602c401a91e3227e061432e873d0cf2050c07692091ae904fe09c81f5244a488c058803523c644fc0c28061027e2da405b922b2473069491bce2104f639e2915c03523c602c40c280bf00c2185c0d3823d04f635ac7188451095e44d47158673076e1c7c192832d0d7e0dcc1c18e2496d307d40c286170cb6197c39d872d0cfe19c487c81a5135e35d45b49134a1f3197c39686710cb61cec33f8663006a02c40c28061034e44ac6dc922b035a43e48eb522ba44a00d406080bf0c2e361c2578d7f076e1bbc1968d78843f02c401a91e3227e48940c2806103ea488c73c8e2104f602dc06080bf0c2e0edc377832d1cd504e60fa9223016200d48f1913f00c2185c2e385d1027a04e491581a9033a067c90c8d7508ce388473c845104f631642ba821ea457274c0d2922313a608f401a91e30c2e171c2e8846723fe48a613d8d6b1c62114462c859518bd47fe4e98663006a44ac91280b123c644fc0c28061016e197c39686711ae644d42288e6493a7056c0fa92252446198c058803523c644fc0c280611c4239e46de827b02ba057c05b8d4d1a46197463289d30e7a378412686310d1a47fa902d225244600d405880c1017e185c91983b70dde0cb46cf515387720eca8a4cdb302ba350a89ac061022137a605e80bf0c2e0ecc0518d2d095e34ca0fac0b1006a478c89f9225030a01849119167016e198438f86f90cbe1cb4338865b0e7619fc30b9153246644d47198e2b240a36cc91581f52452452471841f58656197439e86c70c62196c39d86b5244a198c058803523c644fc05e80bf00c2056c0ae8c651a863754029803b1bd2028c71283b907060e9c1a2813b03ea004a89ad22322a648cc058803523c644fc912818500c2459c05b865d0e7a1a3416a9135047e093491b5135a44600d406081d1226948de911915324660b54058803523c644fc912818500c2459c05b86610e3e1abc33180bd0182173c2e38545043a0a6c155830d05f148d62e884d90b8e119c30b8b6116ae12bc2288d7ea46700d48f180b124630944917c7891b5548b62ba83ac9bd302f405f8de8a45302c401a91e31b2606140309228a45700d48f18db30162364c0c280610c3634640bf815f12c638c4914cd6b23ae09dc909c2ed0359258e30b8625095e258a902c185033e35ac71884510c4a12bc273516784f248128a9d2252446)) (q (ReplayFast.packedGroup 6 0x44ce31291329a2b37ec8f78d14a45714ec70d52299a4647bc7105225806a174c2e383070616488e18982bea44300d41838617214246741915147816e451c088521b816e196c32f873b0e5a192435e806f000a0dca90ac617214236f209cc139006a480a905c137232d4826072869aa407185c900c4f509f2171c2e8850908c52d4e1f58617006a13e422384f500c22d4c192832b23e645c489e8378a3e7185c85c4b5387d6185c01a84f9088e13d4030837306f60e1c29f8b52a3bb16945c0858f22c345845bb51cb8aea2afa8bcc617214236d271ec617214236cc8f78d0c9a6f38cc8f78d369c2b19e43468e148517021c30b83b7065a009401a84f507660b5411a82eb0c322b444f690a10a120fd41f78269064238f47418b2f13320a2c5874e83870e0e0c7414e3d8c3604dc0bf8e3d1a3636d41c19202a2d70c4458f515387c6093c8ae413b832201ec09d513d870e142474e423f85d208fa70ac2d504f2064403d91f29c1300d4030861709f213d4223837306f60e1c29a85a30a123aaa694c0351c4e0fac0fa8e328743478c195803500c2185c27c84f5088e0dcc1c383a0993f00d403086171ad2488427c4b538a12385259cc24b00462b4607280c293a7142427a48f79c66021489b8e1b044623da058c2d30162389a169c3e305a51bbe139827d1bf90e862848e2e85a702c4715413b81da0ab48bf413993a604e409d82d30cc639dc122c2450741198e377807b0322198a377c0c72279198e756827b0c2e3a541f5808700c202dc32d873b0ca6198c72589ed0dde34ca419c59116f90b4e09c813b1c62021c89b8e170cc60b4a09dc9d302723ab401a8ea10276031406680cf018e372c7258d33062e020473b91ef1c6215d416a8833018523d629b8b7487e7385c75685cf0b8e3a542a782fb8a7e2dd209dc9d302723a8409d8e7705f60e8670b9215000d0bee09c824585a600d490083068277274c09c8ead07ce01ec0308191050202dc32e873d0cf21a3409d91e31c6215d416a8d29048a00340a0413b93a604e475683e700f606440308281016e197439e868d1c2e04ec718857505aa075c122413b8272385c4e98ead07ce01ec0c88061050202dc09d82d3844e392a09dc0850cba1cf4318865b0e76194c09c807b00c247bc123824b1a6609340e88037240a023c1d0813b002504e64e9803523ba04e416982fb07e6031c59c83b5000d0fce09c89d323ba0b4c17d8e7904f6021c903819300f6018430b80b70cb61cec32988f5000e38e43778b3885f7064c03d82d505f600d4043806b018a030a17dc27900d608d430b8087240e00d40308619016e198438f86af0cc62b4431282fb13da427c8bc82690766030c5c289ad07e60a2c71e8b3307063902568d20704f2018405b865b0e76194c72680870c2e45ac377c25322a648121fbc5371c190b4e8ee803505a60ed490442d38272274c3778e7904f6171c8ee85cf0a9e481c0c9807b00c202dc32f872d11ea2b441fb8e7916a614fc1698b7a96a738148e58e0087ef021c01a861709ba427c8bc83b3076e009419280c31c120fdc2c8858f193d2b4670682271c8123d633191dc876b021c30b83b48ddf274c2e391dd0b9e153c09c803505aa1bbc3128b7b1702162c8bc8b848ddf1bbc331c617010e00d41dac0e515a20eda09cd1dd13a6481c0c9807b006a171c2e883b51cf204e48f18e271c420c2c18380070cc60aac18683171ad6119c6d980ed08a21a448bf813d16a616545ab413991ea04e48ee515b8b1a163c8b0813d12d539e611e8e7891eb0ed48ee89d3240e064c03d80611c6637ec710827f0cc6456c338803506160aac47a8d6aa41327b48f346ef9c36089c72643b5a3ba021c4e99207032601ec03086170cc60ed403591e31c4e459c05b909f1c4a1bbc1db4663810e00d406280c70cc6092c8ffc02301850ed64e982eb22f6185c8ee8087240e064c03d8061016e196c39d8653076a47fc1258031076d481601b8092a3ff18944e985c70b9e153c7138dfb0a7e0b445bd43b5810e01ec30b8e33048e092c126803103be0ed46fb83b9079600ec0498d36a3bb274c2578ea5240e064c03d803500c24814715827b229a39c418582ab23ba02dc32f872d0ce247fa8eec0cd019e47746e1514d9c560b5431288431082030c072914ca40b12bc0429137049638440ef82231bd907d60438617076e00940fa859e93a7274c2cf85ab0466392a900c3131cc947fe8eb82fea3cf033c0638d1a9c13018435e8375070638241138e3ca2f3185c8bc51dd862e390a8bcc087076e00940fa424f8b3e16ac127413f810a092c011813ea29b390c71582eb0c32038c06c8dc3064243e669682692147094c8dd41f58c2e021c0fa83b2827f186404282470496030c0ef813e9bcb000c0374b4b8046007c12549d3806a185c2cf89d3010e0ecc1db83f915a3009406149d38b3e16ac257824f8466390a10fc24f051907d61fc80c2827f03641364139810a092c0188617076d02c62e785c7010a44dc5684035816204e406780c7006a365468489ed0db248ca01ac139018e033c30b813f033a067c0fa9179043e27ac6f280351cee3a8475682d5214500d66f2821f0272031c0fa9179027e067430b90f916ba2d8401a862513a500d610f861721f22d8409c80cf03ea27ac09f8d89006a2d2c22584df1d56) (q (ReplayFast.packedGroup 6 0x37ec6b58625055a2c1a122c0832232056401080ef0186035c070818283eb1ae4324413b818a00d430b8d9d1c42020c3c88158827306540cc8d86818b00d409d80c5019a033c09c81f523ce36d4040823fa20627ea0fac1390276033445741398276033c066813903ea08fc1279179048a392a127c13903ea0b4c01a824f00d62742169c035027204ec127823f018a185c16a881f0d35093e127822b1c090a2e7028e790c2e173c2e3854f1cde14fc643424f8c2e04e411f82d503ea173c2e3854f16b607d430b813916ba2d842c88e1b0ba6171c10782c3156d08fe09d80cf047e479c70e8081226e08ac6fe423f806a04e409d80c703ea033471e9229047e01ac8f185951c6108fe09d80c71a2a033471e81f51a6e00d409c92370c2e173c2e3853f0a9e22846458625248507d609d80cf018a04e401a86170db219e48f38e3901020b5440d80c2827f44bc35d413b827608fc09f81f5047a001c1698227230507d609f823f027600d40368617060e0c2c0fa828b056a0c8c8509145049d0a2e910824f044e46a470b424f9c860f94725413f847e04ec09c8617027e093c90382d305160b545ae8b610b263ab485083211b9a0c4458b428b847e093c9038e791cee0fac5b4424f827e08fc01a828b00d607d41278e6f07c639c2127c59f006a07d409c861705aa093c5ae881f073e030c1fc8b3485170a2c737813b0272185c2e985c70d220ecc1d582271c2d0ece11f83ab044e46a2145c3ab027e08fc09c8137006a186c30b83e307d20a2c73b8e7109ea4854850808713da427c1d9850907de05fc6918e8302be2522145c23f07d20f8c09d813905aa1da414591528ed308d430b86191d4227b41348d3304a6267a1d5c13b1c7204fc1d58e408d234284190862f858618b6316862e875708fc09d83e307d2390c1458e4a827f08fc09d813f240e0b4c1d583eb16d23a52346c3110c5d0eae7198085226e442a169c3ab1c9904fe11f813b006a04fc7138d2905a519e609f8e1c847f08cc11f46638b9e171c2a3423f827604e411f86631c82001c6fe8e4d0c2e173c2e386190a7e153c6438b5b0446376411a85750476390c4f489ed04d1198e11f813b006a168c18585cf0b8e152c15a8e36847f04ec720813b1c72064403d8061047e393414080b70cbe1cb435e865d0e7a1b1c09c80350c2e19e48f18e1d0d2209141c3866313a6391a33cce4d16a61da211fc13b1c72064411f91e313d638741c48690847f04ec71c8191027201ec01a80610dde37f405b865d0e7a19e4346813f1c3a479411f47698b8e173c2a786171c7237f47268e4b0c4a14fc645469180f6018409d921f016e197439e86790cb61cec3248235027247946f242838c2e324464685911911091671c83a11c9904ee01a813b076a1b648ae413b8276482c18b89b5114504ee09d91e300d60a0c09c8137006a186c30b824518b20c5c183830b061a0aac4f5823d0d2203941da80c30102229c0bf85750ed2370c0af8d2c8d2300d46d98d6b01ca03b406186910102057c68c4c59848a04ec8f1806b050604e403d803500c227ac8c780b70cbe1cb433889d11cb223dc2ca49d19cf203941da89d091ef185c73e45958c2e38cc9208e208743185c16a862516c1091609c803507420c2c15586d9047a23dc2ca9203048916562e385d109b2119c2ca48f7827600d48f1813900f601846b583b504f635fc05b8c9f247a19722cac07b0c2e03b42288c5918be16548bf43a18276478c09c807b006a018430b86d904ee02dc32e865f0e7a1cb436386bd222a23dc6ac866309ea0ed41d0913d0656327c70448f782761b640358139006a185c73e88f6a22b388473c83b5193e39c247bc1390c2e44cc47b4e59a3c601ac09c80350c2e3a5427c8e591cfb0b5440f8ad09cb3111c030921d1ad5356632f872d0d7a197439e86c70cf204ec8f1813900f600d403086170cc613e422383b506e60e840078d588cc704e403d8ead1c62198c7508c9f865648b2641cc8309be31621d0c65f0e5a1af48f183a11c55228e0c881931ced04ee09d8035060e0c4c88a81390c2e228c07283b50db2030c708823d010a229c2ba8dfa914704ec01a83070626396409d8035060e0c4c88a81390c2e173c2e38acb047a153c29f88a315a122be01a830706260c5c6dc413b8276039409c80350db222bc73749d19ce2030c30b808513a2229a457ce791c0a185c2e785c70a7e153c45088a3018504ee09d86d9115d2da630b803509ea04e409b861b22ba021c1d989ed213e428428483ef02fe39f45b48e91071a2522457c035076a457209dc19100f6018445786d922f602dc32f872d0ce2327c457819100f6018401a81390db245ec05b865b0e7619fc30b84f509f613e422385d30b8e04ec85082c31ac218b40d95235852a091a457c139006a185c36c92351c2e386c31280e5115a22bc0615235832201ec03086d922f648d405b52439c62039491d52418c4a22bc568496382be258a91ad17b027200d430b85cf0b8e153c91b92410a7e22846438b5b19160b54312858d1c6248d464452418cba1cf43468679032204e403d88f705aa08fe0eb823f028948fe35d923d8e7a1b1a91dc085018548e604383b29bcb37940a352378c2e173c2e38e951d32153c3128c8b16c2323c456858b05aa32447139235810a091c919c2970185) (ReplayFast.packedGroup 6 0x8e418e8acb02c2174c2e382c302460fca0b0cacb04721bbc0c8807b0ba6171c19083ab017e05847088e431d4a370c032831101a20b0c6bf91b9055a2ab456a82d50b2616347158d410c7d05861d580bf04720c845658161048e27a412e82d11b6236d41108dae85a309342e985c7058618b4377819100f60c3c18880d123720e9431786af1ad2018c31f858d05a22c92357d1b900ca18fc2c6822115aa0ab46b2462f9c3608846fb430f8ba6171c1618dfd23f60c3c31741618ba6171c16183210dde2afc0b08db11b6637346b082ad11ad0586316819100f60c4406891b9074a0e7c03180b70cc21c7c35781610aea37ec156862e82c3064470d8e33055a058255fc3b523ca47da558c617162e2c7c25789d78aea3ab21d5c23906422b2c377819100f6185c1d58e111c863a946e18065062203445588ea113ae022427a854f0d0a1c7c3309191016d275e7218dc301a201ec30d86171a5a05fc0af8947128613d42c984fb13ad2ac66e18ea5032201ec30b92070c4a02dc5df8b250cb604f439d89eb8cfe06b21d5c2390c2e27ac90083aa8c5f0b44556454f89f606ca1d5c23906422b2c2a783ab13a6385a2a7c3210ba6171c3178dca87570c841d5832113a60c442e785c70a9e3a5429f82d116390eae2e985c71d5a12bc1d549fb8c4a2efa4f5c3210c2e274c9008e4a93d3021430c9127048d274e2e985c70c5d274601a8cff19b6333c2ba82d522d5272e4e58cf2923b1864134803519b6247466f49cb824639724d7c617162e2c9430d8ea109c2137458a91bf163125ae7158e430c3243e24b1c1231cc92526091831c923b00d466790a3197d23d60c8807b0c2e387468c8db302be032c18881b1128624f434283a513951a3633080b68c5f12bc31743ab85861a32145c61b0c3209a40bf828b05aa0eac47a84af1b96428c69948f58c2e2c5c4cf831104a634321d5c6171b6a346c725815f095e24a2145c6171c3a34646d98e3102be0c44257893c847300d42e985c70ba20eac05f8185051636746d28ccb1b2201fc032827d0db21e446d591e123de091c12583e71b1e3424126801b008222bc04980c90472362c26c8625024a0b0c6ae8da708c20ab42258aec915f00d466583bb214a367a450cce70246394240dc57523ed0fde03291f887e700d430b8cd7198e33fc3c38cfb055a206a17dc0350c3633fc3c38cfb199e0e8466d91ef02fe258c65f42d38c2e2afc55b83a315610a2e03d83ab030a4554565915d22f60b4c7388e051cf239bc898832b0a7e35d4076828b0aea388491491e11bc2010400986310e7a197435d80b7229e032490c428b8b8e38145658e791cde14fc01a8ce70b9e153c30d828b16ea12bc09e8e7712d639440cf811d02f90b4e2e383ab1596173c2a780bf0ba60b4c7088ea522e22522169c3ab1596171c2e7854f22aa01ec05f861b0ba60b0c1f9819f11420b4c11a91e123de091c125817f049a074417d83f71c1a35a46d88d151ba20cac076815f0082032400988af011d0fde15682251ac90bee17d83f70a720bee30b8abd15e604f448e42d38b8e173c2a782d305f638346fd82d50aea23d2450c5c70b9e153c30d86171c36362474c82ad0a762af457991f5027a47bc0bf891c87e7174c2e382c307562b2c0d383f3114206ec3164949858635fc1568abd16022c1c16a82f10b1a38ac567923516050bee15682fb05aa35aa169c2d311af0b548e543f38b8e173c2a7861707e6386c7068e17095e14dc57943f38ba2171c233861707e62bcc5728539234a3a621f9c4af1d5a14e41f943ab8756021459c48af935e195a049d1650125229e1568e1a914312bc17f82ad1c2d0eae45086d90f22171c01a85d10756339c7388e790aea0a2c2578e771ca204a489c43ab8b8e1b642e7854f11421e442e982c305aa0eac7088d7f1d4a45c41568abc8757228436c879124060eaa17dc2ad1afa36241cf82fa91431b643c885d30b8e0b0c7108dfb1ad60ab4169481b8c4a2bda169c5cf0b8e389c2a782d307e70b4455e43ab85aa0eac2ba8b810c4a0fca1d5c5c70b9e153c74c8ead095e0eaa3c8d22f0d151e262ba8769a3ba2df21d5c61705aa0e849158b5a848b397409dc4af1cc903160e08322806b04ec1d5803506160ad4183806b018a020c88c8245064607140614245806a0912062c13b075600d418582b5018a36621d9d199244646c21d5c6170766020c01a81590042446409d919f07550ece1d99225027519e60308679016d1a461f18e6e8cf3018432f872d0ce2489c08743b7862206b21cfc39f1b110ed67218e1d0aea39321d5c0c30c360eaa1d9c0c516c904ee01a861b0c2e04ec041911902b2008407780c30757038c06c8182827704ec062917484a3487c8d58e1c8277031412880350c2e1b641d58d9d1cf2020c0ac802f237a04ec1d5c6d9006a0ecc8f1824507550ece1d98035048a03146d143b38c2e00d490085c70db2173c2a7917b018a00d4030861702720ecc04383b7005e0c9419690ff1b3e36ac6d4916d07060fac312837511ae1af4396865f016e031c4f68d0887671b6401a82450b8e173c2a780c5006a36ac6c88da907660394312853f010a235406142458c36185c12243b3818a48c21d5c0c504a200d46d583b50f11093e2e385cf0a9e38c4169824e873f15d46b542d39c6614fc6fd424f9c66))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0168157030604747284247826e174c2e382c3014e38842ba86d91cf102c6123862c812702a42e985c70586024c17d80dd00d204dc05380830c36185c03a80b123de092c016815703061aac08e862d053e0fc416940b18152174c2e382c30db245ec058831f0126037403482fb00ea04dc053829f07e20be217dc04d05f90be61028e5c8163024c06e85bf0ba6173c2e38619023a04a417d81ef05fa4294295860d059a0c3417c829501610bf6041861b0c2e2d0a058c069026e029c04186170b9e171c2e88075214a0fec19b846309e200cc09c80e7049e0bf47088d7f055a02c217ec24f073e15d445380b0849f093c71342f981260c342e785d305f607bc06e806922aa04dc05380830ba20c3c02590a5066e00cc07382f91c2235fc15682fc85f345541cf82f905fb06542e785c70a8e043c338872d0d5a0bf46ad858d07410c3e30c826b05390bee049811d0b7e173c30c804f214a14ac10542058c5a0e7c1d182f90409082e041861b0c2e081c105802d04be2cb217cc2ad1bf615d470d42d39cba091e1d18d7304720812122c3a3040908e61568e00840b0b4c56241618c1a0b32058c5cf0b8e152c8aa810f0ce21cb435682f9047626542aa8992812704dc0538083006a185c66b8cf3199e331c032827d00fe062c15686d919fe0f9c2ba8cdb236647848f7824b049a334c65f802d0192010404990ff0746068c57b862519f502a60b080a91b4a368c1f180b10472478c89f8d9d1b16062c6d180671b2609e46ca80d1016e197c396867100d6174c2e3824503ba081415e8216848b36541178d8e840b368c0338035199601ac0ee8217023a0aac8d640b1815205848f186d90f2102a60588e510162091c05440b1815202c410281230ba6171c15e862d136a0912102c0a9016208144a440b181620b54054803519de185c2e385d1136a331c3c38cfb08ce18f2102c0a902c2174c2e386d901620c3c09182bd1cd208141d58e5c840b058405486d923c60c3c102861905f609ac070808103761a6a17dc0e105f60a6a187d1e3006a185c67f90a1061d0816091820485f70c64070806b0ba6171c15e81bb0517085c014869a848700c41b4420580d6174c2e382bd0f2d02c60b080a9006a478c66d81231c3d02a60b091e3227e02a40588e711c42081473c85751cf238e42e785c70c3216bc2a28e6f0b4e32b2102ce391b7a03440c3803519ce478c12886911cde019c19580b70cbe1cb435e85a30a6a0dd41c091051cd502c6054832102c2478c01a8619016233cc7218dc31c5625ac18882d5164a2c7c4d782051d4a16342d78b20840b012c03583f30b3d02c60b080a90642090c05882fb05aa1654102808104860b542ca80df23c601ac2df86170b9e171c30c85d1214a01d41cc85450a560a2c1da8267014a0fbc2c943b583ba081a145c5c70b7e183416a8ab1236e0ed42ba83111b9908168f1828b23c6186413482d500d616fc2e785c7214a0fcc2a2852b040a1e2430c82691c9a373468891ba840b077410242fb8642478c1288e3323c638746d9831105f638c406883e701be064489f806b0c2e171c2e88e2700ce02dc32d873b0cfe1934025854f09e2118c347c39900e919361f3913f032238746d980d100ce02dc32f872d0d7a0cac18882fb1c62186c30b817f1a3223d40af84fb1286251c2788591088e0dea17dc617095e27ea058c16101520c84121819123c6094489f806b01be167c2d1853505f602c416a83f30b2b186c30b8619009a012c8af805123420f8449489310746248a1f9c0df0c2e171c2e88594816338746d980b11c4e0344033832b016e197c39686bd06ea08bc1be83f31ba90bee06f832123c601ac1458081034e030a121d1e3006a185c66d8cdf199e247416a89d106222c7c58b859f19de0e8c58883f107ae2c3c1c08cea815305848f1806b006a16fc2e785c70c321b640548ce71ce2388473c85751cde151410c8537003607748528de10a5a39ac2918ca281531b640b091e300d600d42df85cf0b8e18640548cf31c563a9416a8e8d0a8a086429b801b03ba42946f6852d1cfe148c5b540a98db202a40b0806b0c2e173c2e385d10486037417d85450432006c2cac07507320fec2c942fb81ba1abc14f427788c614dc2268c6d0ad231da121d1e304ee00d467f8cdb0aea0b5470a873d0d761c646638cef07ce0cac12185a50a6e165a121c831170200d430b8b7d0b1e0dd41bd837d089a42a42848cf6815305848f1913f0c2e228c0548e711c4236f473b83e5095e1b6473c82770aea22947378c9f0d8e1cf432e80b701924632054c16123c602a475086d91d4a069c8a640a9914605848f1913f0db2459c17d80dd0d5e0a6c1268833103602a42ca8ead1c6215d416a83ab04860aac347864d1b0d20ce1f283e71d59206e8f19167114644fc2ca8ead1c6215d416a88312242090a2cac06b095e069c47b91e300d61652357c06b0b9e171c18f82c50a8a087211ccd99006a048c665416182c2364411c82291b29091e01a812319cd05860b08239048e3812317c06907e5164e23184f087e7013c03a4247845238e20b0c61702c2428412342d385a60bc456f43ab85aa206a1d0c3a105ee20cc8b043a196061644584424782c2091c01a89ca848f091c0b0803513a6258c67d430f806a336c3c383a119f50b462c58c8a848f) (ReplayFast.packedGroup 6 0x93400d8041059e04748ca91a10cda19c439d872d0ca619ec04a8d8b225a486204ac24d00fe056468488af0129056603f80ed028637a41d1809581920252020c0351996333c3c38cd3197e03b4020815f0192023c0a18653016f1cec33b40b181260c4c18383170162069405b81398aea1b6488840b78c36185c6c98db31c6212bc094811d0a2638bc0be914909fa2572058c035048d02a60498313060e069430b8d5d05fe02c40548bb905ae2d72058c09306260c1c0d28d5d05fe0c5c6b0861b0c2e47bc0bf8d0502be24f416b892881531b641cf409382c2397404981611ca1024e05481610162066c2e985c7057a024c30b808302b2008417c4093815204dc2e985c702c20af40538093063a18b41d280b1040a185c041819b02b2039c88c89fd00fe186c2df86190ba2455411c86ef048a0f848508125072a04e43088461038635cc08786730e3e198405b820b0196347a105ce4b1c8e112c56b8aea816302a4049816105fa04dc2e985c7057a029c18e82551ca202c410591e304a1082e054809302c20bf412a82fb00d204dc2e985c7057a029c18e80830c36185c30c862d074a02c48f1830f21fe055c05e81a3042e077413380a50306047c10583a11b710c3e03482f9805a085a12ac0a905f601a40b08255017a01d416789e705a50b3e30d8619214a0f8212ac0a905f601a40b080830c36185c88c815901de060c09780d30d1d058604980a9006a05840918cf319ce081603f819b223205ac0ad89fd006a185c66f8cc7231232fc661827300c6065401f8205011e195439e865d016e0f948508cfa840b00d412682532366336a0b0c093015200d40b091e304a208146ba8ce71ce236f471c80630312047403f80d11a9a03a40948e75059e068c73b83f304a90b3e0548035059e339a102c093064202a401a861b0b8e17441028cf31c86370c6bf811d01a20c440948e9d05f2068c750851308c2112c27e8bac85f33a746bf8d5501d2018c6e1919b2232056c0d686830e5a19c40888447089642bc7504205812605848f1825100d60c84054820505f60474094820b00c6065417c80bd034601d41be83f3074234f46e38dcb01d2112c18743a18b8e1744230861b0a2606541d580d106220e821f9c3e5242d0e86031807f0106185c1d0815702b6446a1d5ce471c96112c27e8bad169a0bc463543a180c601fc035802d01ce085c10c82ab0a6a043c339871f0cc21afc05b80d122a2392a187c1110ce61c7c35f90a51b7e3704194837285f302a4049832123c6094410280a9059f186c88c818301a6020c34d420b80fe024c8f182510152450410583e31af9081603f803519be45dc6638ccf00c606541888205198603a416781a319f60f9405b865b0cbe1cec396867f0ce206cc08781110556136c31642cf806a331c031807f0c2e44640ad81ad0d061a14396871f0ce2198408880b7088e0f9427c8cfa840b00d466d8cdf0c32279c65f826904a60b3c4cb4161815200d40b08d7519ce0bec08e8129040909562259146840b16fc30d85d1087e39d46a68e05006a339c2e785c7214a39ac737854b08c610ac29d844d1861058605485d30b8e0b0c0498321006a186c2df85d102c233cc7088e431b8635fc17d811d055a0c446aa8129087e3a74563842b214a39fa0b0c0a90126174c2e382c30642081409485bf02c1082e6b08d6f0316034418880b70cb61cec33f81b3035a360c27e815b1b0e068c88c42058c5a04dc05383a500fe1bbc8aa8083006a185c66b8cdf22ee331c66782ad032a0c4405b865b0cbe1cec396867f0ce2055466180ef230a055a0aac0e9021d024e05489ff012602a40aa8e711ca200d4673806b23c638846de8d75025239d436c82051cf239dc2ba90a682ab024c8f1806b015204dc2e985c70c32082c18f82bd02aa029c3cb821704d6095400d89e701ae01d4169c399025d082e049806b0b9e171c105821d0db2151212ac09323c60b4a105c09323c601ac05480830556095406e811d0416466c7158d7f1aaa09e403180e9021e19cc338871f0e5a1c7435686d9040a3a94750915d1d1a1a6c29b920c8417024c12a80dd01520bec03582c5053e0474094807523c616fc2e785c70c32174436c90a5040a0fec29584610a8a082c18782f907423ab474a8df31d4e3a1c29b844d0a4631b21d0c5cf0b8e15141d090a7089637046e6853718e90e867558e910c4a114463d42f985f20e846d985751b990e862df86190b9e14ac1d085751bee3aac74584fd0896148c63043a18b7e186c2e8843f1c66350c7178e250c4a13f42158c42861f16fc30d85d1087e36241cf8d391b06361c6bc86250856313a17cc9d71c610956155809323c601ac054803519e6333c6638cdb00fe062c03182790db233fc1f3857501ca081467d8625058a055414f824d0b4a166438d87230e5a1ac433886950d2d081604181a315a1024e05480830c2e024c0cd8159005a092c102424f805e00641ca8366840b02a404985d30b8e0b0c01a88a10c2e020c0cd8159003200b488c89fd026e029c30d85bf0b9e171c30c82f905fa070411c86d92142429429583e10a8e093c1038205238a37b47528d2d22e209544ca4245848a18b211cc2391ae50bf601a8ce285f3048c169c03519e6091e66d85750db233fa049c0a9012639c401a8ce70106186c30b824723de)) (q (ReplayFast.packedGroup 6 0x741b54b6581b202925aec05707a22d4e1968362968743442e4852c9673131420c843e965b103c584d1c108592c062ef862295ef10642214af58c06119a197c5d50a5a14ac02e832f06c52bce20b843e95bf0d6c2984ad78c060af256ac1c9063d2b2e28d852a958b470455fc4df15631c0427f49ff8c06122c23049fd86aa431a4fdc51d0065277e2ef816093af1c0438191c10e6610bc2d9860893a7053401949d18a3a146c01941c7883212e20dcc1c70372030a4e6c107087d272e14a8320905b04840be47cf8f9e0b6441649b583be09224c9c07f00fa264a4d7c6f1134f1ccc30449958802030a4c9c5150af525c620884b492db01fc1f3868e92d7020406a80c292c70064100495f898e12fa4aec0570145252602c8206833306640c78948833306647e98197200906660ca819103323f5239dc0e30e7525260c981911fd524f60cf91429263018c22886bd217e0452491c03f00c6032447b8155123b44ec32948f782ca023a47ac5df040d235e2678182915f07d403748a7914e418c1c6905e914f0e0c1c39060914b012c05148a38b561672450c58707c11c860478721035d20ce0ca82ad021d20c6077819b02d6054240dc50d0c451e5e26887918bc2188a3c5c4d30c451e261ec81770145025604a906a8df70cc41b1426184c21bea3c3c2d902811da60378743a3b2024239fc5ad0c451cf60708405080e16b4856473b8a16073a39ac29f0e5b1604135472b834a2b42393c1a501851c9619383728e4706bc0488721a2de1a0238fc66b0cad1bae8be866b22961bac037471d89a210fa344c031040d084e34482128e370444009d0bd00251c6606c817907b2028a38bc5dd0c451c4e088913b0ccd1c2e347911c8e0f10ac07e4705855645fa37ec2630c451bee1ed80a48df30f6431146f581da061c32b8659229618d408781ad05560c3418146ef81b20f5c05246eb81fa11b408846e982ee188a373c4cd039d0cc6198832f0bb50f7e02a826307be0292371c67709fd1b7e071840485830b6407d42bb85761734160467980d619e236ac19322251b4e02d90b48da301f48e846cf80fe48b2363c07f193d08fe0ce823e8d8b019c8c546bd87ca453a35bc07923b505560c481548d67062489a46b180f24812357c0350f0d1ab602c820080df0184037414180f60502120c07d0481050e03d8142828f01ec0a3437780ce0dda1bac06706e9023e03c808e875301fc1d4437380ce0dca1bdc06706f50de60338378828b01ec0a2421380ca084a08ac0630229044603181108227018c089410f80c6043a1d3c07f074d024603c8090875b01fc1d641598bba0562355c7350e551aa639a86e28d471cd435446978e7e1b42316c72d0c591a4639686e68cd71cb4335468f8e7647f2345c73b0e2d1a1639d86c48cf71acc35146778e0e1c12339c7070de919c638386de8cdb1c1c36a46638e4a1c4a330c7250da5197e392870a8b771d0c2dd465d8d621c8a32dc6b10df9195635886ea8c9b1bec390463d8e3e1be231cc71f0dd118d638f86848c271cf430946318e7a1ada2ddc7270b75004e31c80128c5b18d400946138c62004a308c0ed00c6448a307c4d321bd08160c382048c1b177430940a581020292296c5df0a59085e03582168763021c1d8421b80d6086a10cc06b04310876035821c84930214124443f8bc210fa25dc617097512f630b84bc897f185c25f44b98c2e12e2051c0810145028604080a08a57177c29545338bbe14ca297c5df0a5d14c62ef8530888b178422244418bc2110221ec5e10879110e2f0844280eb01a403a45a78bba183a2cac5dd0c21054e041815282a3020c0a841578106055a260c617098101061ce80408497021412545938bf243422a7c04f21610fce01a8cfe876700d467d43ab806a33da1d0c03519e50e7e01a8cee861f00d467542ff806a337a17dc03519b50be601a8cd685a300d466942cf806a333a141c035198d095601a8cc284a300d465f4247806a332a122c03519cd08e628d8336840b01ec075815d028105862c1862282b312442fd860c8277064403282ad23ad02c628590b6815313d427b841f097d025681d82ad1fc5010604985d30b8e0ecc04983170c360104182809523de27bc0bf82950b3e08f433180a902b21a2a054c09300820c1404a89ef052a167c331823d0c2e02c40498041061606948ea8160812b010405480950276024c8ea830b0c2e2bd417e804b034a27344e2831700ea1b643318c87041e0e644d3413b81521a2c049804104090256054868b0126010418581a523aa0c5c175861b0c2e171c2e8817f012a04ec647895f234208e408f84610a26320a09dc0930616069409d4095806a1e1c04a40a98082024c8ea80a884731e2c0af8d328417137c4ef4205861606948ea813a8083174c2e38041057d058609d8d9882b3185c0ac8769027a25c48ad896c82b3323c141858f190d04e635886ce81630a0c2c682d0815304e470f4041855601040498313060e02f406080bf062e186c054829f0162012c03a811d02fa0fc405140b181260c4c18b861b02fe04748d08bd481530aac020809306260c1c0d28317006a335c3c38095006a2c2c1128cd2812b00d4667868b0c36185c0bf8cbf02be257a020c0a901260c4c18381a5017e0c5c8cb915500fe0bac30d80b123c247bc4f7824b02fe) (q (ReplayFast.packedGroup 6 0x2d6e0708b51833a030a5a0c0e1115f067c06147418e821cba438c5150a49215e4578857067e21c2457c3410676218234ac8af06e5197632e8694966f19f432c80909423063c07681408e0f011c38345998aea1662505d09f1f1926b607480ed1ef1266e1ed80a50b021022492c063228d246e02e803291db18042ed40998526161c04c82688efb0fac29b83748e5313fc38091c1070210ca2d8c6730e921bcc331858d0aee16c4313453d89aa027c0c1436b86d6145e2b7856515290dae55385691525026e2fe853d06d60b5c16e82d905b623b448d85170efa243404d89828a2f0b6416e82d70bfa17ec2fc85e30b9628ec5198903140a28dc26782f70546129c0e18513087e136451890e3081e28f43a285170e51246e2fe853d06d60b5c16e82d905b623b42fd85f90b7a171c48d8a3b1466240c502897909be0bdc8da87490cee31ec2698a071461246e16d82d905ba0b2c48d892511d5246e16582dd05b2026c488891b0646321c18e491b852a156448a48ed9486263c04d891886d714f42fe899b11da0b9c172836b123624dc04d89ac91db14f44cd877d1456246c50f477d8596129c0e6812e86d7266c29e85fd05ce0dac04d8c8312550dae17282e705961df43c08b3711da07341b58b40924f1cac191491b93360b2c29e85fd14160b9c172891b11da24960e0831f061602f40d0817d02f604ac26a804b0149246e50582e713360b2c2fc853d16b617f42fd809b124e246c191831d03520bac5a889249237246c14a8933043a163c10785a12081282e4cd82cb0bf214f45ad85fd0bf6286c5058a1112020ba44bb8c8d18d60c72646c90105d225dc6358323190f06ec1854c6b852a15645134a1189be070418f82eb236a1d2433b8c6a941714f44cd82cb0bf22d6c2fe85bd0b8e188c505897705d224040e0831f133b46c40be499b8bf214f45ad85fd0bf616f42e3899d13360b8417182df12ee240450d8a0305ea284450f84df236a1d2433b8a0b0c4631ae2698a071431284629e899b05be0b8c48082e112ee17e45ad85bd0b8e133c3118a0b8b02161451385511441266e29e899d1426282c4cd8b1894170b944cb82e7123e17ec58a85f916b6178c2de85c709be284431387490cee282c31185810b0a31ac5904a118b222c7a505c4d31626281e23584fe933714f450982e5132e0b9c48f85f916b616f42e384cf0c461604643453d8bf6178c07b8a0b140e266c4ce853d14220b9c16f891f162a2c84083858f1626327c6468b18993f2da426f86d71923319c3134c8d9416281c4cd853d14220b7c643cb2105ca265c173891f0b7a171c26786230b0a31ae2a88b1a942314f4503899b133a282c07b85fd0bf6178c2de85c71436280c5138a1305ea163c17082e30c5225dc4808745020e470450c8b69081e287c21884cf0c46161c2c28a170682288229eca071336267407b85fd0bf616f42e3853d1436280c50982f505c20b8c4bb89010b02041c3118a19099e1b6c50f453d940e266c4ce8a0b01ee17f42fd85e30b7a171c17382e505be247c4cb8aad162a041c2c082a11626188c20784c9099e2c5c58c84db16d211ac36b8c670dc216ec313853d08a9267659282df1455266e50380f70bfa17ec1658a110382041c18f8323061602f40d28b410c2a12a420582951336267459b8c6b14560b944d64b37943e0b944d0499d933a0b9450d499b94320b944cd4a118596281c07b85fb166e0b9c4938937190624ac635892594222492641c2cb14112cde1658a0701ee17ec5158a1b14ea28646358a09143d29d61658a10940f282c64182cb140e28462508614940f282c64182cb05b20b7407b85fd0bf6281c48c890911fe241c17b86db121a28262538614940f282c64182cb05b60b6407b85fd0bf6070418f832305d60c2c0d28b41166e0a546468a75140e284436d8a0894eb17ec16c82db05d629d459bc98312fe25f436d898e94eb0bac2fe85fb0bf20a542d0821d166e156453a4b37991a321c59b4c8d8ab22a22643c6db0ab22aa259bca6914be299426f8b3699070b6c16c82dd05ae03dc2fe85fb0b7a171c4bc8a051206290c51982f7020e28c436d8a37099e31ee31185810b0a28fc2a88a3898eb24941718b1298d71b6c23584df16d20bac8e0831f0e0206a42804b69881e11ac2174b37841e163c82b46db881e1b6a505c5fd0bf617e45058b3696a311ac26f91b50a0219dc3a44a0b85b20b7416b80f714762a7c538891114160b2c0e0810705ee0c7c530840f061606945a08a850db711ac8da842f0db61d1a5a0c4a7099e144a59bc5f914460b9c16f892f163a0b2c5b485f90bf62d445bd80f70bc60704083831f16820bac207842f0dba1b5c3308c67166e18aa5b4c5f9105620bc2348c6b14462d8c17382df125e2c740e084cf05962da25adc5fd14460b9c17282df125e269458e809b83820b2c18f832305260c2c0d0817b025e04ac04d84a900e92cde2fd8b5116f616f42e385cb09b2138426f8b5b16c6130c25d84b90c4620c41ce851309460f245958b3706760ef2635cc7516f211e42398b4116a2436c6354c7588d217ec5a8846b168231d40838c6a98eb172c21f84d318d7288c173892e98b3132c21e4c4f8bfa169a621c0ef02a12f562e38622970317542954b7d883210f25bac5cb21a12da6289836b86461cac18f436186c2) (ReplayFast.packedGroup 6 0x15fc2be83649b4b48fc1d34da386560e9a259c0c1004242740a942c1882210b436b86ed0966057416082049b3f13143114d9d818201a430b84f5076536666cc8eb502c63bc26ccc16502ba3aca38fc0910e3e03f26cac55f1165364e24a84f69b2315f42954d8f881e43aa6c5c295064536263d682d910110b1e2fe82c70b4d360e2c286229ad308ac76e4c91859216523f9c1fb1e2917d62fa87f3112a434242fc85f08d611dc42d485f90be11b4447484b818213dc42584f496d3105c2314895818217ec27b47f38bea2254035905516d21fca44ac5f50fe622540358fe116d308ac42a48958fe611342fa885500d608ac828485580d23dd4776844d1ed91fce3f982cb10a921662cf854c90ab17d4232884705be1ee23f9c5f50fe61194035908120f63f9481f844d0b2a17e42fe884f912a083c3f5484b883e118a3f9c0c119c613da3f7c6170176101486b87038176102c2bf84048beb11a403584a9094212542fa82cb0c160b2438187ef1ad215343f98589113a223c2f88d828fe717dc035854d0b121fcc42a82df0fc51fce6c1884b05be1f0a3f7c06b0fde1fac40087f30bde15343f3c4ff0b12324437f47038a6a1c0a2fac495094212a42348c4f0f8217d43f387f28beb1f0462780c1092a13dc254846920f62164184906f109e2da42fa83711b152da643682f51089213e42782f511a92166060849509ee41ec25084a908d2169c2f185f91b12362c42c83711166220c27f8701063e47040e08b690ee203e43e64859894212a4234885910be13fc380831f238207045b4875f01f21eb26c5c89d111e225427f86ff18ce14dc3134d8985d6362c6c78371113a36244474d8f91aa36244594d8b90da217c6c4c5e31b0f35fc3154d838c4e35fe37187488413005401185830b0e08226bec3d30c4535e678282291e0d35d611582332015203e16c880e9ae713243114d6f90420b643e14d6b9d9608ac7df480385b2200a6aed0e108591c0e6ae88631166220c44a87f3081e17dc27f87010e064704354842d070211526aecd5d0abe216a6aec55f10be216427f840f0e061aa4875884505be1eb23f3c7e70fde1fac6ae87e89ad3213c16f87cc9acb01ac6b0c5190a95357620790eb09fe1b8437f4d5b8992060a6a0c32706fe0dca68fc4d3087934660758163028534460f3821687530ea42cb864d0d9934362578146822b063c076811499ff0cd42ed4cf7817602e4196805b006533ae069807499b70b7c5134cd782fe235c07790fc8de70cd41d846638cc61bca5a9c069039a04b24f1c6030bb523962fe90d091b7127487b45b3833a48ea2d8c4dd0b6216d42d9857713c6189a2d8c4dd0b62203244fc621112305fc0be80530149219e28c852a90cb14b4295805d16a520e6301845c901b137425847ff86960d6401947fb9e4a1f6e81b8383207119ee2ac88d2812b02543ae87390cf61f6c467855d0abe238c44888668fb715bc04a867b0ae21564469889110c90256406875d0e7219ec05f87db0bf20c2c04a856f0ffe23a417b88dd0b3e163483840958052085c04380850ff6239404a82f720b2236c2cf857520e11f6e406875d0e721f6c2b7867b0b4e33ac406c75d0e7220e433d85710ade203441f88918952185240cc4a10b291e061aa839a8ebb1d7440c878090471b8422b4813911a224426e889e8923124467147c7810e020c26484bc8f8317e42d347b78052085a3cfc0bf010e020c2e584f709811d7616d875c8ef715f431147578926118233dcd41059634b46ad867b0eae1d7616c877a8eaf1e7c40980290eae1d7468f89491ab91d7616e85610edd1d5e3ae8029042e0c6418980810106177c2c286230f6e05ec3d287568f6f03dc67f85eb1a7a356426487b719ee1f1a3dbc6090e62470416c87b721b21f02409c7390fb70b643ed47a59a1a335c16a8d188ebb0204042826904ca161468247398102021414a8d108cf70b2c69687e51ab61e0433d8cdb0eb919ee69e8d1f104607c46ae80f70f4a0a84154867b0e72204a6aec081010a020c0bd8181063218841344d5b85b620626acc0810106134c08381809a7b02040418d3c90330b943d24813a12e11a423984790aba2064409882f1aab105c6a6c5ff08c5350e04683a31f49346604080831a32335a686c0851a1a350c0af81631f75350e6868081010a3e040ae8f9e9a8302fc043830b012534f626781c902fd34e61d184b09a6f1224699c5fb21a1348e0438083098a348a696cceb107d34a616d879a9a47106425f4d1f81020214041826504d60c64310817e9a37005c01482009a3334641568fb11f9e05947ca4d198102020c7f88fb502ca3e5a68ac8f504d534462c082689a1b020404280831f323fcc0b28fb69a1309ac682c0170052081a66bc0810106334e66b8cd31f7a058c7d04cd799ae3fd23e3c2d90f8d33fe16e875785b21d5a67dc0870106107c25f46b1806e01bc8ec86b08f3f0b643cf4cf788f20b643db4cf383820c7a677c2d710a533ae16c87e099cf201c16f87a499c717ec2ca4cdf8bf612542ca4cdb85ce1e9266bcfb902ca3e6a669c15d02be3e1a667c1e50431332e90789d5021d331e02b80a49987077410c4cbf89ee32b605e84089947039420440e181c20c6414d4c9f8a7e0de2646c07f07ca1a3a643c0cb01a23ad263dc0d704b60292635c1a102a1)))) (q (q (ReplayFast.packedGroup 6 0x3d426fbcebd1be7188c05d83db1b56101a6f6c06b0bfe152a6f4c37d0176101c2be876b86fa1daa6f2c4d9018201a401280210ba2171c30b828323e643fc23384510d5e222a6e5c0691b870e047724db9871e36e26dec5110e0536e61c481db006a41cc0908fc483b700d41be80bb004a00540ed8d7d86c6126c20241db83b600d4090837d00d209546be485786fa36e42868069073e215a6dcc37d00d20e7c05d84051afb0f4c42b4b6985fa188a0edc37d03b601a417e88579b4e0826437862283b70df401a8025002a10dc1e98362806b0df405d8025002a00d40ed820910ae0f4c1b184cb0809215e03488571ea20e348394857870e0dfc7a7420983b600d41be80691f863d4c83c8857070641d20edc03506fa0094010801503b6133426784cb06c608240868b68914f17a4304420980420054086806904123b441c68fc484130e1c1bf8ece83b700d40ed84d908ca0df405d8069080a0f4c26884d5114e2da4104812d059642ca5b4c0691daa3f241c18fc6914f00d41be80bb1b861012104c37d10be2da443d40359afa0e246be806b006a0e448274035841235f401a837d1b72229c71f8dca9b73089c6bec0691afa3d441c28f529afb36e410481db09b211946de8de502320e140348d7c9bcb01ac0348f4904523cba6f0ccf51bb30eac3114dbd83b636f46dc4dd580d237461cf86229b9b0e141c58f5e9b7b136408c85129b730df403482551b7908261be80690f8608246dc8dbd9da2330476a837f1b963b3a6dcc2090f860df46dc8383070e36f46e58fc69b730e447e44d7d9dce3c3422584fd111d08263e1837d017601a41048db91ea23d4c670837f0e7e3d3c2058da7215a04ca104c20903b5277e17387648a0f0e3c1c8908e84130df4104886f1afa116e1c48e8f071a39ea104c7c309b20df431181190a261c0a0edc2090712116c0ed820913be00d41be85071b9a3a3c1c78dcb211d37361c882089b97188c6d3c0bb07aa369c2034b6988ea11b444349df8722424a2a6c4cd06c5082622d81db0a9a277c1be80bb00d208242038b69070a0e2c6768f5f1b4e42aa6dfc3bb074d2da605d837d080e277c2838b689b6318041664b6980d233d47b5837d0c46369c5b44dab802a2d946a8c5810c45082622d81db0a9a35441048d7d80d233d4676837f19d1082603482091aab2da47b5420984120fd44ef8385215601a478e806b1e5602ec2c3829d044308847a2420993be0054011820911ea42aa6a8c45b03b615344ef837d07aa21bc85549df818217442e39138910301a43e182fe90df009400a85e10bbe0d9a42bc025002a0f4c21d83628a9b01a47b683851ee9076e22d81db00d2153428481211ea9087e10f82fa8f8701ac034802523e6010602083a08ed7215c437833d110116ee16c883a8a9b116c0ed854d070614242dd454d88b6076c284854c8e53009400a83670b060d8a2ddc12120f515361be850d0936153409090768a9b00d4012801506ce277c1b1445b88b617d445a876b0a9a1f0c22d81db0e5217d403485bb024222ce1c08f4e8b7722d41be84390b7612aa394c5f506fa009400a81211b6a10e42558dab06cd153639487c308b617d445a806910fe11ec2a688b316d30e047b148b388b617d445a887f08f601a42a68f750f860df4012801506c60ee403483c51ee201ac0348f2f1aa214ec45945bb8ab616ea3e1c45b0bea22d40ed80690e5221fc23d87c3024236c47a847c38bea22d46be876b8ab622ca394c45b03b6041c3b582e70f85076e22d81db00d23b447e580c107223f2428485f5116a156c2b388b3116236ac27b41db87121ca40ed85f5091b17ec24690d083b71ca4034806b1d923b5c22d81db116a14ec2ddc567116636ac45841db80d2142c247812c83b3076c0ec85ba8e5301a476b8ec51d9a116c3948ec7024e3b54226850b111d1ca60348ed7035204b428480691dae030427b445b86fa030405d806909f615342fa8b690e523b5c76a84050772116c25584f309a2106422183c506b63554769445b80d23b540358ec91dae3b441be8025002a122c22d83810a763b3c1b38d651b95002635f9157217a456400481109aab01a40358ec91da2354445ec53b117a2342394cb6909f6153403487291ea204847b54b6989f617d42a680c100d601a4234847d08ee11c46aa8887113223442328b6909ea180c59c87fd0e52083c79547298bea36fc394488387023d9a394cdcd0a9a0df42fa80bb00d601a40908f751e5e10141c0853b07723d8c1e28f711aa2234439488bd06b6220a6e6c37d00d215347a9806b1e4a17d40128015070214ec7a7843909560d9c6d58dcb8e52220a6e3c5190a5922f62ad85671179370e010801509a213540864dc18baa1724231496d92da19226dfc47d08ee221c0838db38fba367617387749aab11f423b8471113235544434d7d8182424c27b85ff109515362a68db306fa367405d838907220e3c0908e8f211e10143818d7c8a9b0e242a64d5186560f8c060853509ee13d422384ad1b4a0dea2a6c37d1b3a02ec6a884050e060e3c6be8fc48a9315342e4854895e713445794dbd804a00542f085df06ce353a6dcc391071241e26dac38f071241ca6d9c3891b6301ac11590388e3f059438f4daf9b5e3fdc0b18fa29b5f05940ae8f9c9b5717fc6b24da98bca189a6d3c025002a) (ReplayFast.packedGroup 6 0x188a38fc37d017601a4202874d093636843a7833b19d116b603c806907023aea1b7c66f23d20dbc08844b38d6618b41ef81db006a1f0c093837d017601ac03487590dea16b42d5854911061c7c28687ef080a12cc26a83d91b3214dc3b8471f80d21d6437a87c30e7d1bd61be80bb080e102c38f850d0b0e1bd23acc38119d11c7e05d829c8deb1f0c31146e78a1a2c0232dc0bb004a00546be454d90de1532160c7290e3e0f8c19586570ca619ac8a580b70d0a0c6416083a68c5b076c1c480350c5a076c22683df01ee196c373850b16a6070c232884705c61d92373c37d017601ac034801500461014373885f111e21ec23e84d111321114164859306b61ee4103884f0fe6224a373c46515e613642fa8dab08ee11ec45a465b81ee36e2316c03501ee01a4096806919ea01ac79783ab07be076c01a837d017618b420287030cb60c547ac8623055a0b140e084d10fd21d6407c879c8cb701a40ed80bb006a18b41be84050dce1c0c6f0462d81d2030405d80690042005427d850b08ca3dd40cb83e908a20c6433a81c30cb61d9427284ad02a63c040b184af1d823dc41e580a287bf076c03483df0d6622ca1efc0690d6601ac7928ce105fa0df405d876d07a60f7c205873f04523cfa108c03f00f203a40c487290192195c329914b0c5a1a3c108810e87bf0f7c01a80f700d21bd23b6c03501ee0df405d8069080a0f7c37ac511026115366d380bb07ae10142a686228d670e240ed4319832e0886228811083b7076c1108db510ae0c6221bc4370c450c6601a822100d203dc09842218442076c18c86f50d660e4483146b38dea076c1c886b28ecf0f1484f8b3906c51bd609382208dd70cfc236908e8d6701ac113904e86331bac35983188dd70df46de837d1b4e141a18cc069073e0df439e83191baa1b9e06080bb09aa1b9a359c37d10de1332110c1db044201ac115900e87bf00d407b806902550886110818903b601ac1158fdc8443076c01a80cd00720df406080bb00420884202870307720f7c35986eb1baa135426383d302a636bc1c780c11f5a3fb4803872901d21bd432b9083229620ca375c0f706fa177c30f886f1af639ec693818301d2059438f833f0ed91ace05d837d0e0610141eb83d91baa13361c78e7a87bf02ec1be840503b600d403583df1f560f5c1c7904a87bf01ac7ee80e91c1602ec20283b90e06033401c8069073e0594394871f0cae1964214914b0dd618d4359904f035e111c25585f509b6188c3f784d50ecd08860ed8035099a1a0c1ef8221019a00e4034839f06fa01ac6f98fdd1c1603a43758da1209d37ce034839f01ee0df41118713025a36862868df28e27005401188f51bcd0f7e01a80f700d2235c1ef812d094e15cc3ba44cd89f6076c06681af07bf03040ad8021006a076c1108daf02a6130c0b2837d07be369c1c78fac87bf349c6ea422182ba056c034839f06fa030405d8021002a028c26683d70442054c1ef8e7b1be50f7e05d801501460f2c2668069073e0e341ef85c31d1e142425c43df8176005405184cd06fa37ca110c069073e0df46d08df283b701a41cf803506fa33b47a88ee701d2076c1ef8f6b0e263c340c4811122961a0c110850d1c0a03246fb4e058a1a13ec0348ee7031233b41cf81af02ca37da110c0691dce00d47a881db0e263c340c480e9022219bc1be80691e1a02ec2028e05044200fc0238ebd07ae3d7a110c3b922de01a477380e900d63cac02f87291d7a0f5c7af83cb04423da479c83291bf5088605d8015014201ac0348f2b1c1a096c1108f1c8e5305943944e0d8176005412e80a09c0b0ee48b780691dce3c34074806b1e5603dc02f802302b614f46e88ebd07ae0f2c7af8f69008e0ca46fd82491e7137ee03e81d70c25374601f872981920242389c06907be049c7b546e98c060b0a1efc06906fa030405d8025002a0f7c2148477085611ec7af83630e261ca437484cd039e0b2c45a472980d211a4878471386fa0f7c2148025002a01a42158f5f06c61354374c72900d233b46e843df80d211a407b80c1004237ec3898ebd07be3bf40a9816d02590f7e03480f71bf61c4c75e8ced073e02ec00a83df014602842c386f887bf01a477380e9031e044433786690e263af423480f702b603f402380451ebe3c7409680bb07be01a4676839f0dd11c4e0348ee701d2381477e818f0e2622c2702c0c1004243f26fdc469167221ec23284d909d217d46d5c87f08fa221a458c03f02c603f22a6c025002a132c2a6472382ca1c8a0edc1db09f601a47738ced073e00d407b837d004a00544588f0d031237ec286849b094e38141fa83631b563d7c75e804702ca03240d78681076245bc7b48e0987760242702c5730ae223826fec0c90e3d37ee4588db980d204b2458c0691dce142c2888f6d08963daa0edc8b106fa02ec20580691ea2076c034806b1e5615cc2af822911a23d14305c5ab0a91076e0348ee703b63dac2fa860b09be36e46b2855f11a936e603580691e5600540118d95840e089478e48b1806a01a47a880f71b2a15ac4584d9586fa1c0c05d840500d23b9c0ed8f6b088e36542558b8189a20d6c5c084429b2b182c6b28d9483b7112c23884750bea22d201ac069006a076c6dc8dfb1bfa04847684dfd80d20e046fe4dfb9b72076c0348dfa9bfb04847674dfb9166)) (q (ReplayFast.packedGroup 6 0xe5c09548939226223e1718a3c91070b645aa4881944e0b7448a487f81de043243dc47708f211ac5f8476385ce1d8a43ac87505ce0b644954875943e0b74486487385ce2e8a42fc2df05ce0b6448f485785be0b9c4a1475f85ce1d7a427ca2105ba243a3ecc8270fb120d623c846b14ed209e17182d7120120161668e5e8fe711dc23c8a528fdf289416e89128fb3240c16e8a128fa728b416b8a148f97241416e8a1487530f9c1d447c5899e335a390c0c90e4102d606480b48f63187468a479f819a06ba3cac19712611e3e07588b08f1b01946fd45078712141a2d8c58d0b611e260c98d0c8f0b03644cd477f87d6327a3bcc03f11ed1b4613c86d08d9f0f9c36746c787c61b1a11fc0e3047d1b1613d86c48d7b019c35e46b7806e1ada1b7c1a306dd0f660d183d88e5300fc394473b8bf61e7a399c19f0e75098606c826081ab03543c4415580c6055206bc0d70f1d1c6630b8157005e445c85c81a101251c16011824b0042030487f913f00d20a0c12380ed073e009430b90b907420f8c440806b05f209c46f283b309f2111c0c7809322e645dc382830a8e2b012c67546738596337a336c0530e3115ee0838442896b0b7c16c8804877f0f041df82d91069125e0e68512877f0b6417283bf0b0a1dfa1dfc2d9092e01fc03c807d096a15ec38a866d077d12d628a8826892f125c2c285830969125e24b88730b0e0b943c644978aca125c339857f05ca1e52339c497096b0b943c244978b02161c43a43c187821de43ec43c18c4201ec03f80790afe15f43e987b10f96264c38a866d0ce60f0419c833d06821ebc3da84970f8a1ccc3df84b515b210343dd848708791cce31087d30afa1f2c4c987150cda01fc03c857f0f620f0419e87af06821ed419c87110e66106421e8469093a121c3ef88a70f75125e03d807f06720d043da8497087a103420c84b50f7d1de63f787790b0a15943e547ef85b61e8a3f4c49308c91a560168019040d000690d800100161a523e1c1dd04351dc62eb854a8edb0c9c1bb476b834a13d23acc05902191d3663a82d705ba24ea391c34110e11c7e17382e913191c0e265843e8be717cc2f485ef19691bd637a8c0f0b16304237ac58f0b1a3022359c6010a32151232dc56f0ab2303231dca4b17c603e44a6462d81f21b6a2d6c5710ade30122a6c0d3114912ce20c84ba87bf176c19883cf8a4200ca1e6ca9505b22dc21b7c4b709e90b0614d8581053d08462678d5083b7076c43f847310f5076e23c846f111d00d60ed803504220e2403483851dd508460ed838905820df405d8405006a01a416081db06fa1c0c10883d31b8508460348cc504210db626a81828583076c1c48069006a0a0c0ed8cc510360df46d38dca84230a0c31142098b8616f423341d3a1da189a05ac03f0e4500d6316803507be076c35981d304120df438f81270422009400a83670936128424580b505820d941dc80e9018201a402f854d1d7e3ad403f83e306560db40c48eb901a209c43ac836f08a248f476183cd074d0b0603580690a9a3ada05ac01506fa00941b283b906ce10a4074806b00d200fc05a8dfd1e0902d6044801506fa00941b283b9018202ec034805f016a3c3c20583e305820f3c7838c870966065c27b8f10879f01ac2d5854911790b06138827f1e0e16ac7894211879e1c7c1be886f0672049c32d83b907a60d6c108803f08d203a403580690b5a3c1479680c9058116b601f808906fa01a402f80b51e0e3c3c643827107c60cac2598197031e06547888ef11e1214242fa84ab088e16b435d853b06f516b6010916f0122056c63544b380be02d401f808900f203a403480210c760dbc156916f1e1202440ad8c6b1b3102d601f807901d2062406480b50e510f3e38f812701d20df4060806b00d2017c2a6865b1d7e3ad475b83b900fe0f8c195818906da3ae406882710eb20dbc2238451247a3b0c1d38509079b12b4279436d86fa196c1e9886f04231cfc37a4209804a0ec40e9802523e60f341e78208816b195c8b7914b06de044405a836d042108261be820903a50f6625b815283a71acc31683df024e00d407481db06fa02ec035806900be12cc2d681d307b206243a6840507720f2c1c08f291e863aec13880d102ca37448b7836e8e9b049c2d683d9004a47cc07484fb0a12126c3b68327008e1d343b585df1bd2206a3a6c18900d20ee41e5874d015e0fa43918ec28e9b01ac034805f0e9a3c8c1088eb88e9b0624074806b00d203443918eb70e9a3b0a3b6c18900d601a47948f431eca09c4068845107d224921ecc06907023c2a0e9c1db0c5a1acc2d684b307be049c01a80e900d601a402f802307b23c3c7968f611e8e0624193804701a209c41b7916f0c2637ec0e98f3b1e3e0924126825d11ee3afa3acc18901a224923a7c2010a610f660ed832b07c60f7c38f862d0d6616b42598127006a0df405d83d90e9e1db4202474f8e3e049c286849b0e9e188c19583e30eb21db61dc838100d601a402f8f291e16084475d475980d601a46f48f2904523d0a3a7c0690c3a177c67483e10ed50f661f180e906fa01ac03483d90a12368467c8ccd19aa33743a6c19708a20344138892487b30df405d84050e060f6403487590c451c7e060919d012516b6034802500fe16b48f983a08b5b16b403f80690e3e0f641e583db19e2) (q (ReplayFast.packedGroup 6 0x29165228b93174e11dc5e34a45948a11ec23c8b8c946f2ef451b4ceb97b62f4c2ad8b94985b30b42708c368003019c0004a4194820b7c16b8a28948333ac5204ac796260bdc5634f5985ea0bc45604f5185b229a2755cb4716be2cec5b38eab16612ef65de84dd178d2c965928a429e9f0bc44044f49899e1c5a078c0f101e6176a575c5e515d53d1e269843f1e87049c0c141bf837e01d279dc19f09ed31d60df8c749e5306741834f099e1240ac1158f3e9e4705fc08d8180914313544504f1fa1fa05ea765c5fd1d953c5626484b890570b6441548219042137c40a47a78f420b5c3d34b9b9d562e7251bcb9b177a2e9c7558b92946b0b645b34a31946e28b451a8a2f146213747554f1381823c3e18382ba9e1b179c63c4f0b85b22e0a784c2291e0f08cc7924f05899e188a780c015004a01a41b4839a87930f243114783806a1e0a62dc411081e316a5eec34117b93bc6253859290e321c43524aeb8bde17c45754edd8bf237da5eec33f17b93b56208841318693b4e2398c2e9da30a641914ecf8bfe176c1e7c51f079d0f7e2ff83de8e8317943a049a7a36a269c3a349d988e611e44ec482390461cba738c2991ce2030a438c70d10e136ae1d18daa8d570a842fb86aa9b7311ac6dc4e4789aa391a535c2cb19e5082e10582e514d53b362fc8ecb8592169a105c4dd04153b1e08384a1087d39be26e8e6e8af314542bc4ec185be2f324ddc3511ce90cce19990b88cc7198c2bb49b7936e28d2481c9bb120526ce4d98a30936326c41728a2e9d7f13d42304ebd8a5601741004ebba136182275ac6690d753ab623b8ac521893aae19d847721c21a92753c4a91cfd3a9626f899a9d431ffc2954e9d80ba441c1b1482d824e20b2712c1dd0a9514be28c852e9c4315f46e346dd8afa14ca330c411074611dc19d842d077a198436e4e1fa1961822634c01b00620d8a476c5df0a3223b2406c3a310192e262ae8b8897cb38947104b898ae62f92522cb8917411fce3f98a53151611dc53347f398d21fcc23e8a4498d3292423d8a5e971311f45c44c418aba38ba5fec715025524c605c840a90f731a43d6447588ea21ec4988e1e88eb11d474e8bfc88eb30b4620847517c13a76237847b17d531a616f884497fb2ff42368c689c3f30d42388be6998f0e8c70f460f89a6041c3078cc703012ac68e784db156125d617089749d3329ac54084db14f129ae26f84dd14d53a562b7857314a13a462b7855d15353a3685c83e08ef7177c3bd4e8b8b0614aa743c35b1d070cb41d845b1874616c273fc2cb0c2939462698e509cfb136c5588ad89cf3134c2348e4a9cef137c2398d7f1b5139d62698107093e1112738c1c5064138ae0838e2a9cdf137c5d54e6b89c236a2734c2150a952f8e2c18be29cbb160c1ad852a9cb342ec1004dab882636aa728c4a11c951836254860c9c9b160c84e4489882e1222050c053014126ee16f89ba9c97041c2224e478afe1c5a62ac4dd18a926be17a91b4891312244d74e219c422902721c6010a42176a720c4e109ba31a271ec4d30af538e617289b88e3f1c7c48b4cff85ce33fa71bc57d10cd38ce2ff85da9c63127c21f4dfd8c020f7a19ac57d0669240e6fe898891df103c62e474f91de1d3c48148ef85be0b9c47748f985ce23e2717ca3b05c2261a715c1c10305389616f8e249c4f01741b345ed8b2217b43134e2585ca26f24dbc2e5136d3886170898c9c3f28d41708980937f387c16f82e5137d387e4c782e11485387600d8216943317e450c4e1b8a92148410b4e1789be189a487c2e9121d27ee299852d06ba27ea70ac6771c23137c27f4e0d8ae628b2702c2df121d37f61708a3c9bf7180c3ab4dd59baa290a477c2e511dd240e47582e1120537de25190d099ff0b9447d4333866633fa6f9c46f08f2318219ac031003a0cd26f4c0e505351d3e171874e93670b944d948f985ca23e24ddc2e513751d3e1748978866b0cd4196874e9bcb01540514de180aa37426eac5911475374606c80a29b970b7c4a04dc38b1216ba6decc9708d631c26dcc341218536d62ff854497bf2f7c552495988de25623adc2e705b21d6a3aac75505ba1e8a3e5c7cb05ce47b26d7c103006536ae27084b098ab137c62a47d39b561f4a4d3c5e5134d36ae16f82d9161d369e01a886c9b4300d44344845806a2112590c2d916411f160e487c49563471c5584d9981be01d26bec2d71445345650f82d7146d343616c8b4699d70b645914b2585b22c9266fc2df05b22c5a5b0c2d916c1335e50e82d71469327e0e08320826f04dc0bf4c878be20bd43144c75836a030a608c3352171242e16e890a935f17ec22e470d8ce21c324a6d0b9066a25320f6c1ed03be14b2406c5e508f226bc4064c0992220b8c51d4bf1884600ca5f1c35310cd2f7e17a8a0c97470ce4433494d865a14aa4a2c2e705be251245ec94d11792bce28c889294330b2c2d3499b8bda163c313499381ca0a7a449c5f90a89215e42b8892929b0b9c16f89469277137426f8c2a926311cc23e8bde901b1044406492b8846176a48fc4e118c5245602e8206921b12a48684905803a081a149c29304d923de47b82d905be2c4a47bca1905ae28c2439c2d714551d063a086088fdf21cc3f748bd92320b8c52148b38336030a458c2c505751eb601a87ac8fb3217c3ec48a5825e) (ReplayFast.packedGroup 6 0x188c8e9817e977f02a425e4b6d87ee291253fc57d14fd095626984d504aa15f47cc8a7f9c6e3a746e3497585be25d20dfc051037d095626784d504a927be2be852c87ef001c2be85df07ee133c0e48f0502fe060c53f919f13950fde003857d07ee27bc14a81b104d22d7e0fe824a93df15f426981c114fd0cd619a90b8851b27bc146825305f529fe2ef86230b9e1f0c5af853087ef001c2be85df07ee29fc3118b6d052a44a25b6c1c116bf05fc0c18ed50d5929fe0e08a7e83c3175c0f08ebc94ff29fc14a83211b1613541628a3506152d760d090fc94ff13541fb857d14fe041410080310a3a0d8c2954a7f899213541fb800702f6258c87e8a35817a10124b1c02d12c518a62f290e70e5e319c6e186289343017429543f7800e15f42ef83f70c46173c29881c10f871c140bf818301063b54077919f00b6024c3c6c32d00651a6617289a081af314406b8ca087ef0fdc330c57d1b8e168a1fbc4d50afa16bc12ac0e50809091e53f82d916bd08fe074811083630a5413640d79972305461486611925001e00387150afa177c0d884d30c46173c30b823f0a622b7c02b9239012609540e480d703920b44269831305fe087c1238ed521b9095600385df0afa06c426986230c2e173c11f8adf2472024c38a8255062a0bf212ac0070bbe15f426986230126173c298805715be095406bcd8b01ae029212ac0070bbe15f426986230e2a024c2e78adf05a20c4c17f8bbf043d08fe00385df0afa06c426986230e2a09540e4823f07ee001c2ef857d09a6188c2e785c70626191c2be854b1f310fde02a8d8b064608040ee89ed0081095600385df0afa06c426986230e2a0bf411f831521ba01542e884d302de3b54221820106b62efa11fc5df0afa134c31189ed012506c6003857d047e06c426a86dd00ae3daa123c2950496099a0d8c57d061a1c54040815b0bbe188c2e7870505fa0b442988b5d01260c4c18a82ff059e45dc12a817d048e061c14180ed07ee13ec0d88681225e050c357821f012e1c9a10fc9ef043d0fde2e385d102420eac231847484ab2d7404989f71daa430404f8249043d08fe38a857d0bbe09542678f05047e173c295425580aa1c5412a823f09aa0d8c0188bbf040108fe11f86ee84ab47ac00387150afa177c71b825502f205bc31182fd05f6185c2e385d1048e056c16281210f860eac14182f908ea0fdc75f8461034a091212ac0070e2a095426a8bbf16490a4651a8a8a84ab47ac02a830d0afa16942ef86230c2e0c3c17e82fb04aa011c5b68201049a027c14a923905fe024c1d0826f0c8e0c5419482f902fa45dc4fb829101ce1e3434c4b6d96da3b56018802d13ee35ce8f98092964b01545b24873964a0b7c439457b95ce15ea61cc5d10c451e0e3c182e110892e2e7a9905d044e40f2416c4cf1e0a0bf41d5882d05992c7e30b8f04959708645c9413582da05bc09a46d58c2e1dea362c0ff01e91a1e2ef8b168ab72c742ad8b0e800f2c7c02a80070daa15f4100851d0a55075e5c382ed1619001e36a8e370e2a15f42ef824d013e2b2c7cd8f050b9e185c29883af04ba097c2d183a101260bec17f83f3060a001c137857505560be41cf81d70d8a1a1c1204b1f8daa1b72589c4c916252c5e30b8d729627109c0a683b1097d23be76a88ef18712b2e36a857d159520b62e3882d13ee330c1614a31829612ea45dca3105b22c4c5878b19162e2c7c3308b108dfb15744e4417782f205dc09a46d580ae1c54040857d0bbe22ec6e38fb1099e1bbc04b81fd0dfa08fc382834f0066030c0dc81031ee108fe5ae808102b6177c04f809704ba097c37e90c10e0a0e8404982fb13ee0bfc03f8727047e091c8bb826f073e0a0c1d982cf07c61b5255bc5e521ce1cbc633862905d60b0c55b8b8a9f633e6c3774f598c0227c42ed4ad39eb22b4a5dfc09708092e6e39b86770a0928de16b8a3694ab074c52a8ba9177e2e545cd8bc89f3f0bc45574b8b8bca18240e987310e5e13648e08c671f3e18a456386a50ae62e2a55bc5e50c12074c39784d918ce3e7c55b4e0d85b238321d4c57507513eb62ae8c0e9e2b106478a4fab94be0b6459f4fa5817a0c1a4fcc57313f13e76301892a917722ec37749f98abe27e24e1c9c708f2270a789c2d912f127c61528f9c939f01ac78946ef80ae1bba23bc9cf13e211dc4ee4fa38c06118a4d0c2d913413e8604986229f3f107c78a4f9589e210647ca4f9d854e00ca7a5cf4508a23b825acc2d916b13cc67a5903304663cc27a5c22904563d2a45dc57d1176097c7cc4f9b812e027c2024f998b4616ba75dc5e51d753e5627884c9097e052c27b41d38bca074a569cb2305ee2b4a62ec0410c4530b626f8c5c927724ec61648638aba218a7b8c14902f93dae1b1851b0a5922ee02b809f117537566ea8a3c9ecf052c0da817c917715f42ef852d0b9e146c3c58362915b22ec45684db1139200e82e82331ea51e9e3d382df10053d460a480ff036a05ea686c60308460a9c2ed4ab78c522adc3134bc789a62b9c0198103087d28de51b8bc696632cc416c8a5299d733ac60a855f196933ae6758a5585be15cc52a4bbd830606040da90fc95731dac37484f0948b291416f87f2956f321c1788ab909ba2ada5d3cd0d14cd069e0da81a69727180c15f4b8d9ea22d2257acaf509552ad617882f51569)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c2be8f00946f2344473806b00d223842d0858f1e65000e01a88d100061c140358d750ab21cfc4704003819a06240d6868322fa452c03780030221202640484930f59202601a82d909262022517c451207d27e603585d70b920afa157c4491fb90a8e15182ed055d27de2c082950b5d274e8738b2d0e61273e30080d70bae0b0a4dfc57d13670d5443348b5888e076c443846b1169228604f88a09363134c76349038b062b7a413c2df104d1de6064877883db16140f648bb898a2df2004c063001121ee0c4823e90cb016c1b1470389361c0a24bc49b092d0a4e04b829290c7020404383e0908b020c04384be905b141c6aa4803a1260e247ba47839d7e052407a46d58b96173407a460b81a602922bdc51b069e14aa2a1cf6b0a6514c618b809287ef44bc32543df8a86176a0dfc1c911ad06e60d2830681af18042a540078372001c06b81bf06b60fdc1fc83df0c5e0bf41ad83df03fa07fc45080870afa134c2ef8d910e7e175428d826908862d2c6d741bf81ae06fc71b834f09a606e4003857d0bbe14c441643f789a6041c0c18127088906fe1fb887b0372001c0df83df03fa035c6ac81ff09a615ea0dfc0d709a606e4003857d0bbe0d3c0df85319e0a185c3e191c3091f0ebc04941bf81ae134c1fb8007037e123c01080c1139e3c4c08390fd08323d1a247c1b901ae35642be800709a60d3c0f6835f0066040c36f8182837f0fdc06b8d59059a06fc6d0803510c506fe2be81b9000e134c1a781ed06be00cc0818183037e0bf4269877a83db14740fe852c83d707b412540d78372001c2be81eb1b8e07f42f981eb1c6e035c1a684d503720fdc00385df091e135439f87c32386024a247c57d1b8e153c2ef808716d215f46e381fd03fe0b343008d6500663d4491940d783d614642be88651c6e06e46e381ff06c60094015832f218207f41fb80070bbe035c36a824b04d2153c5b489b1091e11d440140d783d614642be8e370372371c0ff8363004a00ac19790c103fa0fdc00385df0c36132426785f30a9e123c30589c10d66162463a813308d22bd426c8a5501ae28dc755448f859a18046fe82b30a950a467208c2d0521075e0eb8bda83d706e4003857d091e13540f5853103fe07f44228269010a333c45d88a107ea12ac23a87831b22146c6088b4b13a522ee24783f50afa123c88281eb09aa177c45d4845891e13542be85df108a06e4003848f0a6207ac26a857d0bbe240c0e187c31e09240e2a784d5117712ac23a8dd88a6313542be85df04da0f7c14b835d00ea087c01686230c2e1f0c17e8119177907ae24781eb037207f4003857d0a6217ca422c52b0b9e1cfa298c00707ee123c0f585df0afa330c2a784d516d214c42ec89b083d713540dc83f7000e15f42ef826b04da0f7c667829706ba01d410f81eb0a622da23c1c18102fe3c4c08b8b8a891f001c2be85df1206123c36ac1c31e0a235c0bf861701fe2d74307d2390125123e00381b912061e0c24781fd0afa177c25584750c1e09a42a78dd88c1f47842f9448f9206001c2be85df0c1e070c247851309da3052307c00707ee06e4481878303fa07fc2be89b30a56175c2e4851b049609a42a78cc30a620afc182860f0daa33ec58980331b4e211401a8f4e8dab33ac36a88ba8a630b342988f129367001c0dc89030afa1e0c0fe85df0a4e219412582690a9e330c62e49b1859a180c23181211e85240e267882d8372001c2be882d03fa17cc14681b8905b06e400387838afa087c28e89ee8dab0b7c16b82f51405183e81a822b1e9917ce12582688a63466437443df8afa09ac298851d04950a3614b840484ab17cc786421f849609aa0dcc3f717ca0a340dc846904aa001c2be85df07be3c1410f85d118b10f7e0dc83f70daa0f7a2adc2d712ed0f7e3e9847b13650ef62ae8bee851b0fdc12a81b9051a11a4522835b1c950a3614683bd037211a40838b38877b2db40dc428d87ee06e41468e7914890cd603a812c851b0fdc0dc8255000e2914307835f069e020c2348783178e00b487e819b020e060a10fc5d10f8610fc0df811905f906e62be821f1b8e38dc02e85df066a09540038201004600a478281b90f85087e19a83f50bbe15f419a8b1f043d094617f828d04a1087e91c85df0afa0cd412a83f71e0a087c2e9809312c620b47d2862e843f15f42ef8f050b9e14c4481821f1e090cd67a9833507ee15f42ef855b1c6e371c19c835b06be258c0f08201004600a474383bd0c2e106478a83df1f290ef65f283bd05c2439c3978c671d3a0bc416c90ef130613744c043bda1ce1cc41de8ebc8ab70fdc2ad8be49207443c7d043bd877a240c4d882e5198d0ef634b89bf0d2e0b641de8a2e937f0ef4588492b8bfe24aa19ac33507ee2f9210fd105043d1e36043878c866b0fdc19a89be9007024c1d589f71e450cd619a83f70afa156c71b8dc70a3229fc1ae81e1040207744fc91050a92162455b84ab0a9636c44014ab7867217fc55b49f994fe0f1471b455b93f20fdc170855a93f327e437e49e38c2e278a7a9c3f7137d278e4f889e2843f0bfc049821f05a13c4e0bf811903013af678989969d3b0b7c4bb4e0d85b22c526e1c0b9053531461d8851b10c91b5616f82d705c225da19ac33504aa1b522adce0d0ab50cd61fb910f04aa177c19a80930e7d278e20f89e2982b) (ReplayFast.packedGroup 6 0x2bec23c856115f20fec5814883911621dc44c85dd110629da44cc5df08f611e42b7856918c22fb41fd8c6e90ef17742f088771869225654e82d916f1222e23488878b7a170c23148778bbe17842b48c2e908b187c2e1884509e521b6226844b1d2521a630082c287b303bc1ec478b8bc21e2a430c5850a591a36030806300ce3b9a067c061019e09bc346485b83ba252242ac4171f45211e2f086171b3d111624d84448a03134c280460b8096182a420cd73065a024a419c41713fd20ae861840f219d20962098d389047160c299482189a6110a40ad0690a7640d2407cbd3163a0bdc5674809901208bc112902a9013406411490109003126486847cd8f9a413429b90528f9b14ec29c90908f7b1f343de47eb83ee07e454a47e385ee334a3e6c55d0ad215bc65247c9809e39623dec7bd1952156465347bd8aaa159465847b98ad632a201dc03b00dd1ece10e8219056e079a047c037011d1e8607681108f3f0f14741479d89961e423c3c0ed02851dd67b684af1ed106b60c481ac8ed30394203476586560f8c1ba4763806e01ba3a9c0bd080d1d4624d812c8e970b644d446f7809e081c10086f38b0a14aa353c1e5042d191664a8c4508f2329a321c58104cd189e8618643114d18162a58215040117d623989a68bc7147c2a545bb8baa1bcc25f45038c2e132438b44e589ca050c89786f68a032b9c21e44b383760c0418d44878846118a20ac46f13a50fde0cd808322850ac601c80eb02ba03340a183f700dd0abe1f48d4084fb037c0348726844f0f8c195837284270e341dd876883b713f40c6879e82a30e6406f8509080904ee06c83cb014600741d7405f898a12ca009cd6f0026017c0ed81510fc611a409d88a683b30d542c2886682a3004c02f81db08d235bc45387630277137c23490ca80bf017c2fa85bb0fb9017e0098d6f090e12a4157401382a2030427b8d6f00d6089c00985e50276439c3978c6700be137c8da909320aa3fbc7d9874b04fa113c29d80e9032a043c0ec821280bf05443dc806900bd04f635f90bd022104ee0098d6f02a201a423987b900bf04b416f82e7108e07043b240139ade089c01a8151018213dc034801300be137c23585f510aa221c3ee8da1025a2ce40d488a90a061c048e391cf027639d43ba813d107504ee28187010d2e0ce41a8887707860b9417386b680bf000c02f4013844e054406084f70006004c02fd0d11131004e6b7806b00d2017c26f85ef0bea215484990551fde3ecc3a88039089e03a409681a90562221c59c88a90a021c0437f91c718ce076456c91cf236a0cac009813a8563113c2f784df0a021c0437f91c118ce076486191b5064e004c419422782a2000c034812d0352089c86888e6844f22746b784731736229a0a8c1510ec61f8a0a8c0c109ee35bc0358021002a008c0a8810d02b6076c26f88550bea22d482a8035044e088c83290210402093412f86b71f5d05460a886270f7105460a886a7018213dc20a82b10bea1912158c41505ce17bc6b7847300d641547f79093089e0ac420a80c10042041c0a99009031e03b4308866f225e1e1a20ac5f51ade1f742398415020e1d4a20ac7bd018200840ad8153201204f43d04151818213dc20c84c50976030401087b302a1076e3ce87b88007000c3d340bb81d2105422b40038bc6181400180bb1ade11cc2e5846903b6277c3d9c4d313991d2e0359055055a3fba2f1c74b1ade02ec2f18e1e8f5b134c0838e308f3b0b6440a474b8c0a000c3ce874b11391e766b784df0c0a1d8e16c88408e970b644104627820e277a302cd6f000602ec3dc84730c0e1ee43f184df0c090ac63a082ad1046229a05dc0031ade02ec3ee87b90bea137c3f141ad819a06b48c0806e8177000c05d82b1113235bc45a88e7090e18166bf85e300d618ac31382eb0b12152445886048563000c6b782b10be91a9e6b788ad09be137444542b19d4e0abe01a86a68177000c2e58d6f00d600d405d85f50bfa17e444a82b10d4e236c24e876309be1d2c46a820f055e3f7a3b1c5cb004a227426e888b098a1d7e1d884b88e9701ac26f845108962354107904e8d4f216c26f886c817702ec01a886900d2127c0988645820e367205dc003006a21a432288990176127c0358069002a008c1cd83551186081c0fd9013089a405205dc0bb000635bc060806b00d20b143fe820f11a2152427b84870b563cc205dc03510d2172c24f80bb21ee1022322c49f00d601a400a802307360d54461820703f635a47eb45fb86aa3642243c8e709be2262158c7eb09be2002001c5fb00061f742fd85ba8007000c2ff82b11056000c2ff82b10b96121c32286a7091610f2353c03509a61d7a322c4870176101401a835b0aa62182243c0c1090e119427a88bb06aa154c16c8824856303043e6848b08ca13d445d87ad06aa154c3e440038c0617ec6b7880908ca1364001879d0fba1f8c3d984790e820bdc3d04003901235bc00182b108ca1364034812d01ee203c23c89d709fd0ac623281a909b2178c15881c10ec50ac623c90c880070304404846509ea000c2fd8069025a07046ce40038bf6180c3fe82a10bfe2344473846509b2111c18685e30b9216f4010801501ee04340ad81c1099236841078a3700060ac435386450d3a1d2c154899b03e207ec47089ef118528de3828a3707e2)) (q (ReplayFast.packedGroup 6 0x27ea09cc1390019022e29d808a82730204042875d0b0a09a2006c00d027e09bc09c43658b9a1dc2160c83f13a633ba137c0bf003e02e400b8075051624342548ea70bf21854184811d024609bc2aa8081010605ec3b988d9105e1f8c3fa426f8102020c0bd87f10ede1e9441441959efa148c7c44145810e020c2e5873b098612fa09fc00d027217f405c801700ea12a46484139918a159447188dd118a0204042883f0272214c682813f04ca1e6c14381f90476405a09fc0b9010200a4160821f053504e641f87391a51003609c800d017e04fc46988d9105e0b1c183885105e2005c0148219040e3c9c1128f1a827f04e400687750a76155405f8029118a231c41482c7060e213417882191e4d04e6006802b0ee9022e014821b017e02140418f211dea022c2d0830b1e4e274c065c2d5100e1f9417a8842811700a410d80871e5a02140658f330a6e232a015c029043602fc185802b0fee232c46f88370a760bdc793402b8052086c04285a30056022c065853b0fea236417b882e81973c842ba8f3281173cd42ba8f5c805700a410d80871eae3ba479687cd055a1fd2006c0bf001a00ac300830a805700ac42c800d148a04e2015c02b0196022c00682eb0eea02fc09f85d508ce0c2c0a282c7060d051604388e91156237444d844d08a611447b983a310f20fd46c388b8827f152c0068a450b4e00ac06588c511d222ac2b5886b07f622e426e8f548057003417580870106348c09f802b09821f1c2e585d5083e152c52285a711d2226c45c88890eee18b43f0402b801a04fc0158d230c2e02fc05c8087010602a42638409017e02141858307058e1ce4462888910f2237441f879b068208ec79b413f810e020c26184bf0b9617542a58a4502720fec2d388c50ad621aa09cc5a714a900ae69180bf010e00ac00b808306ce0da44af84c70b96175420f84bd0a8a051427b408b8a6a1dd405f8087010200ac00b808301163ac477480cb095a348c09c84f7098612fc2e585d50a8a04fc7728367028b0fec2cf413f86560f8c1c083bb1b4a0dd209ccd23095a021c774832b07c60204758802b002e020c223841f06f6257c35d8369247a36fc77240cb817e13d427c81150bfe04fc28488c50272032a09fc417090a118a09ec15f035d04e61fa88e30ac60fbc43540cb911223143ba802b002e0da443c839b068221ac1c28f628117021476f85350eea021c040802b002e020c76c8eb11dda3ba425783e903260cac065827b04de3bbc770808b074e1b2436591570cfa0dec1ba8d1908920df41c08ec51dd63b9421c836681173bb40438ee901063b6425785ab011628dc45540cb810e3ba419580831db20fa425780811d6214d403b80cb075a0e9c1dc83bb011627fc77240cb83260fa403386c90d9604e48ab867d0cca0dec68c80c908923b1476d811b1dd5022e2fc80871dd20204758802b002e0ee41dd8ee506ca43d41b4400d8eea019c043808100ee00ac00b8085010629fc55b8a950332032c76c8eb11dbe3bb477484af07d20cac00686c7074e3bbc1dc83bb0e2e3b941c98364801b09e425782d50d9a1b2c09c86930cfa19943c48145011600343684115817e13d424684f881973b343e08ab7032a14d40338087010201dc042808301963dcc7618f031e7a0f8c16a8279022a1aec8ab912f22b2284406481631e22046476b4115810e3dcc19583e30056005c1bd8375089a0df41c088031eca12841b340cb8bf214d4043802b002e0fa422880cb022a0dec1bc832706fa3d841b38d231002122440941158106021c77f80ed0d7e42f418c40cb8a6a020404186bd0d7644bc08a80cb1d660b540768788822b1af435f863d217a11441f48195010a020c77b80ed095e045409f82f709cd032e29a86bd22ae0fa40ca806700ee020c13c813d22b2032c77c87b70db2152255bc535010e020c7ab8efb152a3b8c09e8f5a952b17e454a8a9d8a12434254ac087005635cc05f80b9010602a427a84f7098e0564202413d831e03b4228813d0d7929fe3f088c5002e02140148083107e081c0fd8f1b1de60b5478b4a5594aa231209fc08501063bdc76f8f3d0d7a04fc3c44a558aca238a51bc087010612f405c84c3098e10223baca370eea2372522c0bf22011dd60428f39010e3da42ba8f6f118a1dd42cf83f507f621e44ff886b067a3d7a51bc0810172005c0428029146e0b1c1038f1d148a1cd41324a459b8608bc7a24a378052085c79580171b2927fe015801710f20da41d18d2311551dd647488c5073e02fc043802b002e020c45c8775015213d42638d2310f20da444483411ebd1dd60418efd010e3db43ba84df1156226c20f84c093f73dbc29c8f2a8e2f164c2d14711810a3ce40438f691ede15d446e8af311951aae2c189fa8aef160438b441388260e8c35587110aed277e2c28b0083fb14740fe8902939b273453349d78c3a021404082690eb9274e39c875c939b0d0452c49a783f631224a5c05d0d120d9a470c0cd00dd077e2ef804f040e077c101861d0e2a153c13448d58d721b92468c5df0bc230ec0fd8a5e83eb07d411348b58392144a458d16f0e5122b65f080f912950f461e88368915303641eb895c913b065411f48998bba17845f38a5301f22542445c61f0bbe178430e80170056020405c8cfb06ce3a3420245618bbe17742f08ae1160a) (q (ReplayFast.packedGroup 6 0xa5c14a824d0b4a0ec407383bb1c4616ac744857504f600dc03c806100de1adc324815b230e1a14345868f0e6609042cc8e850022138c36740e7806e01e403085e11c5216ac751827b00de1adc324815b0d1e1d640c28d53039e0fec073424f804a008c0308297052a1604126826b1a1e01e406380370cfa01bc35b864902b616ac3998df51be20fb46b181970d1e0a0413f8ddf1b9e0674035923a8487014c08640e78bbe178444c85690c75015e02b85df0bc2090a012c02504be096c6e98081004616ac073867d1bea09ec6f383eb049d009612f808100460a5c05680af0cfa0094127cde30b5637d42d28de7064e1df429b824f0d8201ac326893d0b3637c431283171bbd009604085df0bc2015c1eb80a306d2009463a4023852a008c06680c71b5a2c2c68543a980b60432121c32d07a1008e2d585c10b7a151433e85ab00c2177c2ee802300d6330c10c8ccf1bea00c40e88dd30486379c29b83a8848716ac6fa827b00fa09341f883b1044637ac0c2857507ce464a011c67d0b56093c3b982430046005447a47738bbe177439d83a9981a15a460042438b5619f4073824f04b20a54585867b0b4a0fc41d88223030a090c1158e188487090c1158e071a2637e4707827b06520eec1d4424380c214e46898df91c1e1d8c13d896c81cf16ac2ef85c10b7a039c2a2824304322454127c22b1b9d090e2ef85e10036090a111c5df052e1604919923b01023422073c67d0b0209341dc83f107ae1b2c12c86b11a1d00b62ef85dd052e0a5400c80e70d2a093c3d580ef005a0b3408c80ff05561e946b18d8d1b5a063c30880cd217a193c33e87631996343c6f183d7014500b63ba85df0d2a376c127802d04460694731824f0042009c01685df0d2a376c1118b5b1b6e03346b880e70ee6192489d83191cad088e2de85c5057a085c1118dfe8f57093c03685df0d2a039c2e285dd0b860a543ba818501ea066c09582cd05561e9469f8d631b5a00e408780cd217a193c33e806e8f4b08c412747758042009c91947738cfa00ea3b8c5dd10091dbe34988828e2f358c2268de68d2717742f087170d2611ac2398a668d271c5c2ee869311a11c5e2ef85dd0e2e234423781fb192d1c5e2ef85dd0bc211ac23989a68a7f16f42e184630bbe376c7338e5f1ae2395c6ff844d0a7e29c40fd8c6c849f0a5c12787168ebb11342248d848e5b047407a46459af63a3c4368882849f006403a85df0d2a00b42e085bd0bc216ac12783fb07e20e642a282190c8a378c1128e068c8b16f42e184630b8215142ef86950bba17843968d631bde379c39d844d0c8a21dc1a08c208e5b17042de85450a461cb439dc73b0a7214ec74b473b9c3214dc705472d8bbe17742f08645044a384a38bc5df0d2a00b466885ab0e2e08641128cd48e2f17042de85448e230b7c52546cd8bba0b3467046c782423382349c46f151519f614a867d0d260df42e085bd0b8a16042d585450d8e39ec1c283891d0233a409487150d920afa363c5c10b7a16ac2a282950cfa1a4c1be85df0bc216044378361220a0f5c1fa86c90d9602141be85bd0b8a17742f085c305861cac57a86c68d97177c2f0826b0cf6389a364cccf198609aa363c37d0b7a17742f085c308c611d4747838919e91af62e285dd0bc2170c2558af511161cac56b46938bba0b3472b8e5307124414670467d871e177414a83810cfa0b3472b467d87160e041be85c10b7a17142c08ced1d1e16ac09481df0e2a151415f8ccf04d519ee018801d0f6119968f1826a8b3309ec2cc4663924a0024007c00f06e51906320822b044a3c62320d01104623c9231ec63d1d7208a475b463d845608cc7d3462d9aea35e22b1c1e10405139e17b8d86819713d406580c2811735ac04582291d9112c617a8f9e89132b8c5a482ed175112165ab8aed05da2ec2229c2e305ae2482217cb9105be29320a0c0ed0cae194c32c914b016e18d4308921302810eb606e82c180a201d2145c4a7092a13c209fc017005204fa006c00d19ce003416b82d90f5500364e9800c8273105c719400d801a04e414582c106cf167c35942c18052085c2cf8548851700342b7855d119d09be207846f085d06662c184d106b6218a0a2c081010a1cb209fc2011c4104e609c856f118104e62b4800c822b0e8c33184b08197185c05f808701062efa04ac86306723572045c22b04663efa03bc5f91219007e2c3909c801b00346968ecb003e04540a280bf010e020c03b84bf0986364c8684077822a051405f841f153a13da00fc0870106007c0a284bd0986131c05c890d0809007e045801f017e02e4145822b012a0c240438085010601dc7fc9027204a12bc40f884905da1fb203bc08b003e02fc05c828b04560254041830903320184043808100ee032c8008fff1f2e3f447fe83e50712031c22882790c82089a065c08b017e0c24115801f01720a2c04380cb208a3f6c82184af08a20e2442e81591119025605f8309010a020c81490470196400a045c2c7012900360068ecb1a5900ae2c1893106a6218a006c00d005602fc00f80b9051635842a485f90582167a015c00d027204fc01585a301161c4209fc13f0b0a02e400b802900ea09bc1b384a9121a2d0c2e4837ba20a1bda1b3c7e105be214a137c7391d4e19ec471413f81720a744e9829a8117168c014821b0116) (ReplayFast.packedGroup 6 0x3e1a002c185034206947bb89ad04423e42000cf77000a03040004005842e07747be8005045e1b647c140059f16085c00d80bd000201d41be81dd03d2087429a81851f260c5c1f58f871b6a3e140948f8f089a0de435f90bd220a04440ca852f135a001463940c18182085414f8f83045e3df402782070a320dea060c0bd1986086410e8f7d045e3e147c182c503ca0a6a000ceaf030a340c68080c1046208cc7c88f7d1f0a3e0c4e082b505660aac15b8f771f0e00047bd819b01c23de44d682590c223e0433782d5225e1e240a38f8d095a0cca060c1a5033e3ddc0008f7a800b189413c40019d5e03347c38185018202fc6818d0104ea3e4c1188f7d1f0a07744e08cc3056e0acc15585350a823e2c2ed838900023e440d18f79135a18446658675217a3e24361864f04ca01bc213800506ea0f8c505427983463e4213aceaf019a09d47bc81a31f223e1c1188f7d1f1600060668185017a0e2422883e900020a0413982791f263e0c7c085ab04b20a7213ac2751d5e3e2c1f5827b046207747be427b81da01ec0c2867884eb3abc13d82751f023e0c8f082311ef90ed600680c2862f3e2c00d807506fa3e4c014853507d60c5c1bc8f770d7e42f413e8f7b031204444d681a10d350c5e7bb831708a206947c84317805247fa169c1a5062d0a7e7bb827d01ba08641da807505a6037403a837d04fa3dec15582c502520a7c7c791050b563e247c58f93064e044c85f877c876b3e1415a80511f1204a47c7838b1f0e013c2978195058a01c45c78c0705e22ca2198c18b04e61a3a18bc50909ed0996198891a83cb07940ee826501ba1cd214bc3b10062092a13fce1d00e9090613d82410cba165a13ec1231f0909de25b923884b715fc2d7424f84be1bba121c0970305088e2bf889e83df25a416e8b7283af00b416d82e11425073e4078b7b05da2c1a0aacaff179e0bb45b94145828a2b3417b8b1a828b0bd41788aba81cf203c17a82f11579015e56981d6806f1324518402d85be0b9416c8996802300440168037199a015c0938cf5198a220c2268cec80af00446708037805a177414a8037059a36dc02b81250ee1015e14a85dd006e0b340168db71ae201a4441844b1cc6067c111403780d200b42de85c5006e048c0948dc51abe093c441844b058637240d28222806f01a40168db70b7a171415e819d044500966f78d63004a379a016c011052a00b415586cd006e047c3b885dd059a35c42ef85c10b7a170c2d58e671cae151413b4037852a004401682ab0d9a1774166824d1a8e00dc68e87790cae455c2d591050cfa399c7298e57008b0c9c3be4037852a177401682ab059a0044366825f0e2a376c1fd876f07321dc2016c67d0b5600b4073806b002217042de85c50b860a5c2c0854519861b246678219043a020400d81d1008a0af4395803708ce0fec03a8cfd198a33b467c853708a22fba022c12902423314676868d19a23364660804500fa03a40aa866f0c260c9c1958ce900ae33c201bc06b056a1af41cc8ce0805b039c03581a9005a17042de85c50bc20a5c2c08037039e16ac097804d00ea04340f783f1028a15143648219043a05bc01882bd07621cac6b88d971cce395c72d8e6301da14dc3ca41cf835204ca01bc0e70352004401685df0bba0a5416682b5039e33140968ce510b6334413e85e1049a096c1218cd902de075401b8cc884fb160433241cf81ce17042de8581039e16ac13e85450d9109f608e91051a9e355c2ee85df0b7a170c12f87151a7e0fec349852308c621dc6f98c70839f04742ee829501ce0b3415a824d049e36040e78e7300c603a40aa825b04be1c543378e2d1bde45a403e81d504f209040228613064a16ac1f883b11d5215d474d424f8b8216f42c088830b56151466186c90e2a0fec3b7871683df177c1da40e78022039c66a81ef1c26359c441844d1c1507be0948dfe81cf093407381ef049e09f40948d711246047c0948d4684fb04a468e424f83de039c14a824d049e09f2089c189089a044a13ec5bd0b8a1dc40e7811d057d093e33e81ef0b5616f403485c5044602fc12782c304fa19143ae8882849f16f42e0854b0ee61cec2b041ef81ce00442de85c5052a09343668cc519da32f415f8189124633040908cf5089a044c33a86c30b5619f43bf8cfc839f34bc6c089231aad039e2d585bd0b82152c2e2825f04b607bc00881cf0e2a039c1cc853e839f089466840e7810200b430f85c10b860a5c034804b0e2a0474882803307e20cdc11180a31ece48e201bc6110cde45a4368401184620042012c44d11050046012824f04b219ec2ef85e10b020044365805d07e20da2011c0c70d6100462ef824f1a0a0094011867d002200dc2d58d3507da0fac6988713127900de33e8011015e0a54011824f004a096433d824d0d621adc1dc815b076216ac39980371d460fb474f403787ce0eec7444011804a093c12c867b0bbe3414011861f0b860a5c00885ab006e34ac1d890b907e2039c0cd819f0975039e2e085bd0d3615143b940378b5634d412c85c11a2e16f42ba80371a4e151429b88c9044500de69a861f0b86066c0ce819f1a0e12ec6908d310c4a12bc6474011849a031c3588025049e096433d83b9002234942d5803d1a6a0ec4695832900de192435c877d1a4d00461dc8025049e096433d8023005a)))) (q (q (ReplayFast.packedGroup 6 0x151a3cac09f0b0e3a323c5c4b11665036e06d862e8f1315744a7477f859a04ba3bac8a904d91dbe3b7852a8ee700bc00e810c8ee315a42b98b8e8edf27440ff85328ec707b475047518ea21a0a3aeca2b126e03e45a44751a29619923a4d0c107511d1e07a83ce8e772dac16b8bca8e6b0e4c6e04155859a3c220a2c14502a91c5e44082d905ce24ca389c5eb0bca2bb22fbcaeb0bee2c3237fc291192504260808109006504f60c3813c8cfb131433e40e381c62d421dac5ff07690ac60c382b0827317bc70b40cf8bc204e203ec07d019d1b960e687508d830f8c6d1427f893e1b0206ec0dd04fd075e12681d684a344a412846e3818e1d8a321c2950c851b6605f88448da3122c42a45e38bfe178a157c449055d12ce16284b284ab181c12a41b18b0206c20e3c4c5038d0f7e0b583de8d9f038c382800d16a11b362e785c70a891b2e2c0821e84ab179412a42a5854a390a351cbe917f2137c5fa429f896e0a7a345c05921c904f6064813c8ccb063c3d0408f84a6023a32ec1a1247501161c080448c1b042c08183ce8beb15a46234037806e46ba2b6c4df1b0d159e2508b75136113fe2c0878a8547134c86e4037806e0a8c3328aa2854713fc5398aa50ace2a1c26f803715421a8c15144ff8bea199401bc65d006e272c0e087ee806f1fbc01b8a730ace2a1c27f8a7d0ada137c552456d8ace19742c0850315460fb453180370d9629ca27fc03714e615b42b38a8709b613fc01b8a730ace2a1c17586ff18ce46d45524037806e1834527467989ba361a01bc567150e0564551803708f219e213dc581052a155c0d8403782b22a8c2b3865d150e1f443ea87ef07fe2a9413d85e50d16137453e841f006e030a306c5730beb19cc551459b8bf235844e08dc684f7136455285e504f515b62b38a8708e611c455182a39d4e293a13dc27b05462a8c2b386cd150d0a8e2b68a4f05463a9c51e42a38ada293c1518aa104f60c342fa87490cee166a2facaa50ace2a1c75291b515322f7c164860c8b37159c22384f1150e166c5038a628b371b3c42b456d85462a842b3827b150e2a94238856d15461a8c2fa8447154a159c2cd8a868d47159c54382cb0d461d2475287c115311a8e2b38a8708e21b8a151c56704f62a1c55282a30d462a8c366c4730d991b3e20c87ac8d47159c54385a71d9643441658a0d08d228f44d785f59c2a1d22151c56704f62a1c2e485f514c611ac3678aa30bf22a641518a4f06e220ac19c833f1b222a42151cecb141a2a942b38a871d4e28f44d78747041e1a8c1518a248d9f159c365ca8708d61b322fac5cb0ace2a9454386cb149e11c436789131362289455185f505d60bc417b8a3d08fe2832367c6cf154629d444746cf8ace2a1c366d0cb114d1b2e2b3844709e213142e5849f117643dc1a483b10d9312fc358c1a309ed09ee539827b21aa2a8c3588567150e11f4527847914c6435455186c90aba2a62364d0d5154626fc2b48a908d83042435ec35708811ac63588a3d154a1d041788a248d6309ec2b38a87154a1974345c7e713ed09ee539868b15221ac4551827b0bfe14642cf85448d632a8455286b11532266c3a486771a66159c543846909fd1ac628c859f11251a2e2b28aa08acf1a2c55186b115323b7452785670ae22a82358c5670ab22a8234dc92715a91a4628c89028d1b133c45a468b8ace199233ec8bb0f3e071a332c56f1541159e33285671545199625386648acf1fbc30383fb149e001c2b38a90892f132c24b467b8936144a33cca6321b61fba332c59315320fec2af8a4e8cbb47344c4464da20a04b22c7c58f1962164465b458f8b1a163c657458b996a32ec2c58cb889a3134421e46458a221b7a31dc9630eb106560ca82be8c4b0c14836461185b226aa2cdca73147a289417891b48aaf080c103858123e10e5e86a82cc83730e5c1b0406b8aae06940bf81b900d6167c0418ed1058a0c2a2cccf0b154d165e55482d9170915d659782d914a101ae0dc806b034a0c2c16289f901ae168a2b0c189035d155e26484cf0ed50a9e2eb82a7054a1ffc6c8447f858a33ca057c47f0dca1a4435c868306e602cc05781ae8a7f0fa427e844906e6235423f44e385da0bdc5ca44bb82fe014c0be43ed8b02211a0a9c0ef02a50fae0298dd087bf03bc0cd815287a3014c05143b58926118a1bdcab515910de61488ca086eb010c064815f166e050a111c58104450cce5b08a80863b0164027813084cb0acc10a864710823e7413243178b0e09b215ec0870d350ade04388ae855b315c26f8c80853f068c27942818b96176415e427d852a0c7211ec59f047909ee54c8557154107a603581e884f32d3416c8a6c84eb03fc29e425989a610fc1c9882084870b6c50f42418ad23262110c01d0761044e635824921fa13241214001822600020f4c1dd04c9079e2398479173d07966e08dec81c30fc41d840058aea0902000c0051d5e0384000419583ce0862000c00d0001038603580e0828f142427940018002030a089c0e501be3e0c1198eae818315041ef400980120dca002c0690002037c1da400180023dfc05e81471d5e09f47bd82251f0a3df4094862f1f1e06547bb8f8b0d7e42f40008f7f022600140604195828e3abc0008f7f06fa0e641ca8f8f1f163e2429d876d089a3dda0a3c00101c308ac7bf40c1855a) (ReplayFast.packedGroup 6 0x81c12044bb801a06aa22bc349066d09e62ea86bd0e8d09662ea860d04b1088e2f087451091072e0d281aa817702ec26c88570e2204140e5858904450906365910c844721bc1fd83fd03a6387c12041cb90ae1c4408280bb07f613c41f8800d04f2072c0d1819f017a218c3668215049609bc26482230e7e1dc425d41cb89ee13e406184a5039613aa22ac7a110d109e642b8711017600341ff8727139d06ae1ff80c2817709bc42b871107f606ac082889b0c020aac00683f107fe030c0c2887323320bac75d80bb0b1213242dd854484df209c43b41ab90ae1c441fd83f1001a0ffc06182ab020a226c13c845710de18243988737238219dc22a886d11022264120826f0a0a06ac3ae82d91231115642b8711020a226c1fd83f1001a0ffc06182ab04f2115c0c2886f09c217d422a84df10e917d673b887489c3209c44244578296069a13cc18510e602ee43786070c121cbc3708731238e470422b827909c2387c05d85f51836209461b44e18f72138426f8b5884f309e470f856918a9115e43786090e5e319c44681d31cd639dc5ac87b888ab182439786e10e6247043a680bb84de103c86180bb08aa115c08790bf0089226e1fd83fc913315a462543fd87fa15a444bced31875224e8cc84c0911f24ec6d447f183ae20121fec5691be50416006849307fa1fa41da8dc10846107c06b84f5042a067c3f88071025a0e6c08283a8911b21b44428ebb05e215a45a7488b9d7621ca444c58104d921be2f2886e90ef217c43b48858ad22eba440c569179d21de2b48a3890df17a4436c56918e51f9e46b874e887f14842ea851f021210fa3b8c2670fce09a2388c7110ee121ae89582fc90c7003430e85af2412004488647118ad215cc388485d8c4216ba221c68b0885055e077815690af15a442b43fd801a1fa427683fc89d7130c28984eb07f9216e16284a50961216610a80d690af15bc5b78a9290ab0b8c1738a3890a72f2c171896488431084426478b80d22cc225dc17f09762d92034c78b0ad201a23c5c56916511a6e35184dd09c22faa271c09f09aa05fa258c1c91a7a1a6c34642ed85da2b0c17684e3161d0bb63c582ed09622b72428c55d180110762698b39087e10745de47d594922fd445690d88007000c3ea44278006109a212c00308491d1e00187468fef000c3fb47f180061fc2345c0030d15042600181088edf000c3b7476380061d8a306c0030c19038e00180e28cbb000c32e469b80061a6a153c003054d0ade00182b684cb000c13243cf80060f3a426c0031d9d212e00190cc8c67000c319484980063d62423c00313a1032e00180ca8a03000c28048458006450a1fbc00307ed210e0018c748f1b000c3c6483b8006278a409c003178d1ffe00189f08ffb000c73846ab80061aaa3fcc0030ffd16ce00185b28fbb000c5a047d780062d6a3d3c00324651e66001896a8f27000c49e472780061c9a395c0030e551e060018ad08533000c14c40c38006030a1fec00307f900ce00180328e8b000c5734705800630fa34ec95105ce294a229c45312720b9c5164595949a0b9c4a744b3817a0a7425944af895e0b6c16c897a895f26641728a14892f000c4ca42a185b200da0f2cb2900d30b645254035895e2fa2009cbe717ba3012001c7a700260b2c0098845000600d42ca84a91b11005619383428027204c00983fb00290086051827a802b1e9c00a82c500d1005600a87fd0ade1fe200ac4a5002a13643d3868d092e210a00ac4a50f4e2d4c00a81071b6615bc2b48781117d005625280150e621d1401085eb0c1215742b788cd110a079423788968043239c87182f7107500563d384a516a60054010810d099e03dc382869d0f261f7415082a905ca07ec3cc89df11851e4e8e0869d0f4e2d4c00a8021021a133c07b87050ade22143eb82a105520b9413781fb0f26225c45f88871b0501a62528068908b129c034c7a700d2073409948438f4e008400a810d16a520de2628af68c5b18b40b2863c905f412429d908a8b2f165c7f5478180d2127c3c04317813e0c5a415c5851e91004e00180130926212c3f44829845640c2055c0ab00dd207e4ea86648c4f11bc3134819831a06ba409c0351b1117662cb8fe88ba723e448789848b9b175c2e685d30bb234442a545838b062e02407c5c90b9612744fe48078a3a0774296480593b2278423789da9003013403a425b84b610123eac08311651ee674c87d514f516b63dc85690b5a15cc60147b990021ee460948018aca16b2331c18309923c7a005c2e711e10026331800b00110a3e2ae8800850f0a1c1478a008e2717a438945978b2e114422590868b2f4224226908c8b23162c402856f0b2e16448e448058ade20065bb82d915351bde88281dd0dee08623fbc10908811fd616a8b22868f10ac0238346884f185c2ed8425884e10923f8c3b508422fc2212c42500651bde0ee804f040e146437b47478baa1d1a3f7cba505be2992079c0f30eb108f611e80928fdb0b242fe881887bb0f744ae47e780aa081a3f2c2dd05b2245a3f1c0bd08151f5654684e114d91f4626e84db17e51f3684b9099190d1f1e80e8225206d11ee23d8479138d1ede17382e522c5118620f84608f631134113458fa17e19922c5c58f0b151eae360923f044d1dbe2c2876f03da1ffa3d2c44908963f9a3d0c5cd0bae)) (q (ReplayFast.packedGroup 6 0x67423481e10afa003415382650c06177c29585d50b9e146c7e683b105661dbc3d9840d0dd203bc2d181a501521e9c42e42b38c0618ec3e4831c83c315f41ae8532833b0674038810101e2036c00683f90ede078412a86090e6e19dc19c843505660aec7088b8c886b182439891c12186217c51982d71435109e454826883c3180c2498486833b036c006807107f21dbc017810101e20fc4153857d0bbe14ac2ea85cf0b9206741d881e1084e10d407a87b30586068488b90e9112510d6090811d0735109e038857d0a5617546fd84d9084d07862f285e703c20b7c54f44279c3e21d2206cdfb001a03d418e81a300e6153437b82c30f4e197413443f982021d3a1d5c34b06b200342ef849306ba18ec293883b072a1fa4850812c86bb15f439a852c863b37ec249873302590aee2ae8c3c8567157461841e3857e157416c8a6082030b1403880db01e2078c0068101057503c606d80710afa219c3008e210756003418e80f110860acc3fc88071ac10afe59e8473167d0ace07f812c820b383451940f180e2036c1ae89bf020a03c40f382b3057d0eae37b8d60857f01c44df874c856711e417183f883cf079c5d6846f174103c603880db0afa219c00682a70c02177c28c8359086a07b421389bf020a1d8c1ae831d1c420d2c07882bf081a0acc2c486b2857f212438c872d075503c615f86f7075603c4098443580e2036c1ae874e87f325644aa435d8afa219c1ac8e21001a0a9c16283ff01c609641008301100e21a218ec0db00e215f41c9886685670ce40f481e105be29a43138a7883d3439c0e98731161224ea0f0c94705ce290a06dc0db0c0e115403841959bca09a2079c2eb062618a206dc0f303d2181c0388007032a036a0cdc57b001a14ac2ea851d0fed036e16280e30afa177c0cd819d1b2214b406d81e108762f541fc419d8bae06720cdc57d058a038c25d85330a861d240288130832b01c42be81e9058a038c0cd8607032a12aa10ac00d0a6614b41af8846832b0b142be85df032a07841fc85c70b9210dc6c841958bbe14cc29684350b9e175c0ca419b858a09942eb819a83c715f410a419d8b920fe20cdc1e10a5903ce18e91050c0e01c400381e903c615f423f831d06ba130c0cd80f3001a0d343ff84ab025a330c15985cb0586067421f42b389860b143038071000e07a40f1857d08fe0c741ae819b01e612ac09684750566439c39b86770e6247040d483c507a61ccc25c85050ae6115a079c0f309c1066e261800d00e20c741a6835d0ffe181c0f1857d08fe12ac0f480070a5a1aac2ea84e101ea1934006819b087d1386159825501ee047443f860708ea439c39891c1067212ac1e2895f09e210cc49d88031c3e115a261c00d00e20c741a6835d0ffe07a40f186070afa11fc255800709c2130c2be800d0ffe138406d857d08fe18ec0f684eb026601d437b80bd1e1d13ae10c8f29057513862ef852d0baa173c0cac5c90329130e3038071000e038c0f1857d08fe12ac25dc63b01b704c406d812e81c7362c00680e304f90fe610a82be863b07a40f180710afa14ac2e485d70b9e1754303847f08ea12ac00385df063a12ec1fc807489770654162848b905a114a18ec1e300e215f4411860708fe12ac00381ff0e9e208c162831c88ff00342bd835b0b0614ac28e810888af1f545f041e383d201c430381e308ab001c2b98452887f0fe406142b38ae63eb20f1c1e306ba0d34162857d001a1ffc132cb93042b201c10c41e3858a15f4411852b03c6175c56541e98c0e01c4003857d1c6e38840f4826500ba1464300800d056615ec2a587ff042a088c019874502121c6407a42b380ba18041b1832f095611d46b086f7075623b436982b3026109960388e3703d2180428c854b1c42181c1ad8475095610fa0f4c60100e2146471b8e2100ba15f42ef800d03d215ec20b848b106620ec3ff8ebf034a11520f4c60700e207a430085191c6e388402e80070afa177c0068c6906c60cbc2f191250dee09946a68af50e920804095819f0f321f7413441e9801a177c71b8e210a3201741a687ff08aa0f1488283d703d20944435804083d3146430085df001a34340f48d6088ab180456b8265058510fe37b83ab07a61dea1eec2d705be28821e7c2df1c5d0d261a488128533130c3114071853201c415ac5690aba1cea14cc857001a0ad40808298856b01c415a414b836e13240a58890849300c41244337836e0c7a15ac5690ae6214213cc12f026601346cc407180e20ad41808857058a003413c42b580e20a66162885704fa11fc13fc5690ba509e614c90d30185096600680c283df15a40f742419e9a08c480d4101860206aa038c71110ae0904038800d039502ee020825080e3215c38880bb048201c424f800d07e2038c33e9239020208542a082b504b204cc0978745220a0cdc08441018482003442b8711017606ac0d0849f04b2035c1b283cf020209e2038c307033a127c300800d0a920ad4099812f00e204041e7854484831c4405d88570da2003412089cf042a127c1fd81ab09e2068c20c84c5097e22ec59c827f02021e32120c7110176215c120849f001a0fc433e92390126273c10a854104b21d1422b822284b3127c03883570735090642b8711017612ec05e8455042a127c300800d0a8a175428f843f04b209fc3fb885d07ba) (q (ReplayFast.packedGroup 6 0x86c0f187a701822c2c7a840c18dba44143204037829607b42ef80711c6e388488285cd0e0a00dc2d580c11e1100de0388442805b01a41fd810d00161604038819513ee038c0e089cb0b460c2c0f3864303e2484422b80f3005a226424385eb0c121cc438482d9006e2a5c3918a5a83cf002c086807101c607044e589f70b12160411a86a708ae03cc01684870bd61824398870f05b200dc2bc8a96832b065415a41e3801616042d7419580e201a41fd81950b56079c1fe844303c5079e2ff840c83c7181c03882cd00d2122c1828215073209020cac069001606542c483fb0b02078c0f383fd0bfe07ac2908e2483d7092c3b841e78916222a0f1c60700e20b34005858104ce1a9c40441958b0201c430382cd03c60654245830520b608cc7a641e380e2099c3538548839f35f451d41c585b20b7c58e41958dee1522086c06907fe04320a7c581032a190a086c10d001601a40e281eb03ce01a41fd81e3117a01c4389806900160fec304872f18ce181c1668305001a1dbc01781ed043600640e78ebb0c5620542c484d903c210940a7885d07e21d7a0a7c00d0ede00640f68425005e1e9c1f8814f076213020f3c06907f60714034800b00e207ac0868e37067207bc41381e683df1c4c21a874c83d700343b7801903da160414a83f1014617ca0e2c26f00d2002c08683fb07fa109c0f7410d80d20fec038806900160434006832f0416181c16681ed04360c140e287a7039e40d4114905a839f01c42ae80e6838b01c4034800b041604342c0800d0ede0064182849303d600bc6b983f10146071413440e781ce073a0e2c5df038a135c39f432f83da0afe10b82ba855b17142e6410d801601a4038860704160b34086855d0ad2214a10ac07109161892086c49304b2353421187050fd2006c0cf810d08b1082e2c089f707f60fc42d1849304b211846a684d70b8630e20f4cdf3112d040e2be800d09a617ec1aa82150baa040c42341e1855a137448f41d78ff236420e9c79f0735052e2e782fd220a3642005c00b0295071620f84ef08bd052e2ae832e817b041c24f81308017002c03489bf0389002e03483fb001500b603881e08017002c034802d098615f471b8e2106b2080440382bb0fe100b6005806900e2130c2be8e371c420d6410088070a92162401684eb03ae21cc3e68978801712ec005806900e2003405e81c50afa38dc710825906720d640a58201100e0aec2a4858903a6201416d82e5142e0afc50f8a1d006e203451541d38e261824398872f2382319c0e98b8d0d4a430c62f41d383d2074c4478411081e082c629440d8b56386c2a241c58ad2103451082db130902f605e81c50616212a275c975155a0b6c4c844e1805a075c2ad8978898700b40eb8569130912ee1f8806888c317fc277849308c1122e03885690289121e2b48b7288ff3894382445788d20ff42ff8dc10a95105617482dd12ed09fe24f88ba801701a413f89bf1c6e388419c83590402077415d84570016263c4be841512fd002e00582e711fa1054479445785ca0ba44848919082a241a15dc5ff1ac107862b48afe80d3078415d806908ad0d760ca826680d3181c0038068865f0cbc1ae44578ae61f2a1dec3bd080911562c3879681b7036c4c582db144d07860f08e950ae615bc16c8b2e83c30784034860708a9110e4e0854883c307840348e370c0e001c2be8295115207ac134443784a22102034c57300d1109e2c0800d01c60a54079832103762112206c2d905ca268a111c519001a088c29543f9869a3a2a1b3c3671d210eae01681d7075625e202ac05500b2060a1dec0d904d10eae17082d70ade26a21b3c2df0ade15745e841bd869e06f21aec98705b6288a197c2e505b2269206dc2e50e9501c606d8071051d0a7605e829c863b039414e428f8ade0a3a15dc5730c0e196c2ae8c0a856715bc61942558a321804006852d0a5e1864111c35f069e39a411141bd8a320d7c111407180e20d9c06dc0db07f6036c038857d001a06f4265857b042a09540f682a78e8a0424381421580320d7c153821484ab181c038800704aa15cc3c482e90df90a9e2bd85df001a14ac2ea85cf0b92110a12ac6011c6e388428c805d0c0906f60f0860700e2001c12a857d037a3e6210cc7750a6506f606d840103c2181c038800707ea0954132857d03da086419785df037a18bc62880410e7a42ac40d8839054e122c3a4812c854f2e242b9846f077906f606d800d03c21e9c03883f50afa177c299852d0a8644142e7805b037a206c0964265858a038a12ac0710afa07b471b824b084e01c42d586b283c315cc2574103820620820cec47908de307a078c00d0ff2211c29540db833a036c03880f102030d5473a40f183c204040ce80f100e2036c1f8800d04ca1dbc0178b1310e6078c15982d904aa15745b142558566095415342b384aa18243978c67006e1ee40e987410bda37541788a22854f0b64304872f18ce0b7c69d8e6f0bda2c720f0c19d00e2036c1f8800d054e180c24981e101e20404132c02d188107863b7802f1626108c07f8782833b036c038857d033a066e1aa849f03350676078819d03c2078e0f1847908de157463141e1833a11a4078807101b6003415385df0c06078413283590696149c41d83ab0ede330c21188390dd2069475f426580e2036c1f880f10202) (ReplayFast.packedGroup 6 0x52c0e1802b029a00ca015c4d50b0a177c043841d005614c439f414d829606d40cd809f09aa177c07f8181029a0c1c210909f012639320cdc19b010e02e469e873911420d4c205419b8382066a13dc60f0c4506c62928671051d01560e484cf0362015413d439f8976176217dc44905f504e626f8d7f02710bee1bf82af0d7e18e424142d5896e0eba11dc65905ca1de2035c727010201aa10bc4ad09e103e607c898c841b015410040a7814e1fac0fd898c814f1fac4fa404199fe1c7a018c20d014e00746cc802f0062085c020878d073e0e041874217803a366410682ff04520be2106c031042d029e00e8d990062029c2ba85cf0b8e085c2cf83f30a8e1bd2053c01d1b320bf400e8d990062085c17c80a7041a1412053c01d1b3200c410b82f90b9e171c28391d50496091417d839f05da0b542a5853b052a029c11d89c88a0f00746cc822905fd08362e785c7041a152a282caaf041e2caa280c5190bf227042a544ef8596038a275ca4705b22c9a272c4a10b25108e2118c1c89bb137411982291e5513767a2822b205d136626c8233045640b226ccf4104523c9a26bcd910a360ec2261c06700fe0f8c8ac44c18c1a2082222c1070889098e59282632155003e89d86b908a20fa40078318879312a45fe43c7878e0f2225dc7a50b2d122e182824506e20e7a244d04704563d6a243cb75088109d681c83e9207d044e089817a8337052c13a803383da00cc0ff819a8213042428e8e5c8213052c084858285031ef414085ac81f3277407c88fa83f307ec0fc8980866f0c0419b44858fca28a4173893485b712144c682db145112161728610883f2f6416f8aa6846b2a2c41a8a66833b067411a441d810a020413443b581be18ba140c3b50fd2107c3b5828086930d2428041cf893e041c20e41c5838a073a23fc127024214f223ec4d506da05fc07f8b5c88f700c448241cd839a272a218c3410861090e34c824283cf111c0f34479901e43d223bc61709e20fbc91c90fb012508662c28218829f0a540a744738bde15b21bac18706e911be0bf818301de2d7207ac0f5109d118616c8b3488bf288c16e891088b3006c10d44578c2e348c20c8848818b0b14062444389a638aa189c09306260bf221ac2d9133d090e121898283ef07dc6a1410d8f6e04321b8c37905da0dc407342898346030a143c28717b20a1c144434d869a208a216cb67168e11ac5aa4289851226f2213cb830aca2dc2211c423184910966de8c48811b27940468c2283af211c0eb442388d6308a045c1270252022a210c4d50f29004e19e8012882b31dc626846b1935104684183852109103e2368956881b0e0483343fd8702421a1bdc5390a6e410a1bcc48506f60bdc55a8b1483c307841bc433d867a0ff462442f189122b1c17882f515650ff619d833f184d0cf619e833f18390a6630b829887f32804174897283c3078464584db18f10de60f08c9c85230a441bc86ff09b631fa141c18905050f9e41685071b99022e316808a87bb24ac2108032879f0f3c29c853b20f90f3e81c853720810eae34d86a30fa22ffa1b3c5d50b9611fa19cc35b08050a76191831f053a0c2a085c35f021620da198c2d714050ad638a826c851f16d4218426f8e2a3c92120c5850d0d08d660c8473182d040e0818a5d08e6297a10ac2df1221084e495884c84170b8c16f88fe81e7031c07941e78bd217da047c0c7011d066e0a586aa82f3186c3e1414b8a360fe2089c1a1022505060c8814081e7010c10940db8326139204ec0d1066101a623b89c308f611f44ed405b8b021e72016c01d013a016c7464005800a0a3c002807100d2036c0f3832f03b2066c00685850a321d8c0a5817905662f8c433834b16260ce42b7802d01e6299416c8b4482f303fc0bc40db800a15bc06d419b83ce00140348071001a181c10585850336052c1b3851917c60cbc433876306720d2c58980ff042a0acc2b787ef005a03ca10ac4a503861dfa105c005075503ce87980f283e30f3c71c8e2e83df065473a41eb94de0b7c5d741e7800a215a0f1c1e3164228fa0f1c2d719b5069e1ee8b1b05b228e20cac107220a1b920bcc4a5099e070c28983ef037e05f40d1812d215e277c3054177834a0c2a0a5c56f000a1c5a086c41511d60b6c480410388f211bc53640f585ce0b6449640f398b610b2016c5e90bd62ba2010cc0905ce372a005c8551c0a24fa002c005001603040028069005a008408182b48043001400580210183168c4fb402180d200b40058581033609ba002c069001600b400284d3004217443d640218b021e42002c06907fe0fc4016800b0b0226cc002829503d6006c010400580d20fc4016800b0b0226cc29a824d0b4a01c430382cd09160c1406085ab20e21524353821720b200c40e883b120d60f9c00240c180e2002c016858100d226cc30382cd07e20ffc0608de50b020d742ab86a7009e3c22060c07100160c14016858100d226cc2458607059a416c117901a805b12ec01640378292069a016c10d001601a4038800d005a1dbc0f6803713ee070407f89cb0b460c2c0d082170daa358201bc10d005a00dc03480710c0e0b340a5800b0ef616ac0f6800d0ede0ffc2c082590292092c134817901823644882839302ed03062ea85d701e900de005802d03da01c4034810d001a1dbc30382cd006e))))) (q (q (q (ReplayFast.packedGroup 6 0x45f403e9011007608b41c3902b207a098440d407d8dde0f5c6ff8e01049e0974131902b204609d403e404381da3fec070900d013a3c9402190370012133c1a98dff1c02031c81e84390726206c1ea83610ef6101a063c083018e056c27d835320720e1c371864b0c9e45bc31a81af03b6062c81f90350cba1cac047d023011e40aa076c0e101120024267813681c3070c004409d808640dc1a9811f072a045c09940438086031c06484211e49010e0048043207a3f6408f815b09f63c94288900d0ac201a613c86828087010c7ec40598e4e40d2021c1b5001211a4258815b00b21afc021903880b3056c00484fb217a18d433285611ff605ac8064043864e0dfc02184fb055e0dcc113903f016640ec285900d0ac21c84340824d22de37a4048902b0772094c14b9022801337fc7008059078e0022007c6e3018e1d0a004c00f001240340ba811706a610247008dff0e7e3c22017d13b020d00261a98409013a3ea4007815b051640dc034837d20720c9c004903d023e3c9437186b70c92093435c877d208216ac141902a80130a2c0348059001e0d4c204903902b611a41cd86151fb211340c4800908ca0dbc7fd86650cde44bc3c38015895a48e2004c0151fb2062481c844d009a0a2c81b832700ce02747d480c9008601e40078059010e01a41be8dff1c0203fc011802f0e3603b47fd829f02e2002425d402f83a207cc0eb82072021008e0818234801f01641a9800f07960f42007c28b206e01a41be8fa900463c9408f903d20723f642268117201a003c8088523005e1b7430a800502ce259a017d0110a460c9c7d4804306a610241dc83450d6a1ae43be8377208214d42ce400f80463c941a9801500d240e408f903d1fb211340268059010e0a2c6ff8e01005e102400782b30c2a31f42b2855918e22f8c20a400f8922370474582810f7a0d941b382128013062481c844d207e09d400784fd001219fc14281b2805f01a400a805907e21dcc1d840239f5203cc034802f00da016432080e100d20df400a835308120ee4011824d0c7503ce03680150eb2190204ec0530f0a19b420e40599fb240ec04e903d01e6013402c8640813b01a41be811f1e4a40e404e81f5044e3ea435f8f090c8242f40af8c64813b01a481c83e3023e3c94031807f051640dc1be844708a240fc04e815b0686046e01e800d00c60d4c0668189035a483c32480b70d1e0b4c81a80c305de068c5088ffa813b01a481c83e3023e01fc1be838d0c921ae43b28535079e0b4c81a811b201a0274451902a81e73f6407981b5889a40e2079cfd920760a2c81b806906fa03cc81c82270d761afc8b790bd0cca3fec0da815b02d605bc8068fa90086032470441b580d20df481c82270d7e42f43328ffb051640dc08b900d036a0ee41dd854d1f5106d6034837d044e1afc31c87ab095a00140a98483034606d2079cfd9207601a41be80151e4a03cc1c6864922761994148438d9e4a1b8c784864118ca3ea2079c28b206e00f4034837d02b603cc7d4817302de40347fd881f11c10a2e034837d07260e54118d03d1e4a40e47ec844d0f3e40ec0fa82271f521afc45490bd02bf05bc1c7406980d20d0c1a98069023e3c9406683df206e00f411884951fb2062481c87fb00de13ac3248451016e1a1481f8405077213dc14581a3095a3fec3c386c102be40ec17dc3cb1f5109e68be920e846301a41ef9037002a37fc70084ab0236111c08f900d1e4a3f64066803d046209e40378649227619947fd82fb02b605c40b7873f1f5240ac26f86b685f7001434e427980d2047c79283df0fb508c61a9840a80d30f7c81b903d04623c941c6806904f21e2a034d03d002a09e43f9801507be09e41189037207a3c941c682e505ce01a435b85851f5214cc12f8f0884f30bec671827885f740fc6718607207a0f7c81b8417201a13f417d9038882f045c7928fd9071a112c27542799e7609e21efc3df07aa0f4c20e434382364032194cf2507ae3ea41e2903b071207d2148c87f1ff504ce160813284630d4c40041078cca3f6200ac353002a10141489037046240ec194801508520d4c1be849f207a041c1e88fa900860eec1a186b50d7240e43d88fd8846300541d88417207a047c7928291002a0d4c118901100b2102426b8688882f00541488469117648e2148c01506a610e421d84091bfe380414885a90c450f7e1a98404852318542a483cf0223001444a4015802a40e2058c0050521005600a903d085202c480683df206e134445d837f064e105c29f903f09e606140d18ffb1fb203b422681110cea1954002848087bf0f1481d80b1201a005481e83b908523f641c2844d065614fc11387ab207e1afc25684f5217a068c1c7c6651ff502c600a8e0101620f543cb41f583ea1b8a058d03d206e134445d841701620f7c81f8ffb1fb2112c2c782ae802b0ee421c9037023e3c94214811b201a0e3c066803d00de40e432586310029137e126828289771cfc815428384a6095c1414421822e403220ecdff1c02188a1f9c0ed1fb10d4e07280df1e0e40aa147cf25071240e2141d011136a408a0dac4fd207d066e0078fd8830306247ec417988da363a0a6c5cf0b0a2184295835307ae05341d689e904d105361e280bb812602ec32382fc80670a0c167402b8b0a177c04f802b003e173c0bc852a8057) (ReplayFast.packedGroup 6 0x40e2024d0bd0c9e02b4021920f206d010e0d48009220a04aa017c009005e06a4097403f916247a2017c043207200bc1c09036807b1c547d4402fa07e00bc2848353080a102c2bf83b90086000c81d903908d200247e083d307ae3ea406481650e52195c335914b0092060405a8fd9007a21ec227803f012a1e3a024c3891e49010e81f802f00123f041a9804300923c9401c80cd00de192c8b78509080a0ee41eb807c8093010c01783530581010e0178043019203341378fa88087000c81d903907c60cac01780430a120124340866f00123f04033807f06a606048f48fd901d2043c029808101861c9c0d190351ff60bcc31b405386a6010c0048fc1206e011c001903b20720f8c195802f0a120124325806f1e4a3f64202840b0afe0ee47d483e102ca00f426a8761007d012691e800320760d4c20283b9042e0e9a021d039000640ec00480431f8100be81c8003207600247e0837d072600bc021c447044e010c7ec402f86fa000c81d903907c601fc0048fc106a640dc1cc8f25001a030c0d18ffb1fb2057408d400f8d9213c2001c00f201a01240178002808b018c7ec4043a17e21ea007c049001e3ea41e5864506fa40e4022903700123f041a982b707ee40fc13a8ffb1fb2114407580530631003e0228049024a1fec0048049008a3f041fb8ffb02c604947929037008e021c00783b90085016618c845100a719d43618724808b0114024c05300920bea029c2211d0640dc0048fc100a63fec07580491f5240f41a980a302b61c1c33380b7247212b40a1818f1fb1014e0248fa906a60f2c029815b00b1014e1a980491f520f2c02980598442028a029c0491f52014c81f83cb207a05b480683b109fa00247e08325065a40dc81c842b06fe11240574053879609da025c053207901260248009026101260048079207240f47ec837f20720c9c0048fc1085603a422680491a821db4059823f0cde19d43188655068e154c24040498d7619a40b48706807f00247e0803f06a602440a08058808b0e4c1e280030c8a4032021c0091f823fec0b18f2501d61fec37186490c9602dc8b78043002a050a021c0091f82058c1a98191206a16cc3eb808e807b00247e08165007e3f640748189007600f433580fd00860ee439480b50ca611ac3428ab10d8240e2021cfd9007606a47ec8009025e40e40a88a2e807b00247e0816501920d4c32b86830e5215841dc83bb09f640dc1ca8404807700247e080e902ca00fc43d866f217a19a411d80fa805f0ee41ce83c50796027481b8fa90cae19648a58635007600bc7fd403b80123f0423480eb027a0dd473e8106805f00247e0802f034612dc0a3844710f63f62017d03900123f0481f818d0079000e81c83531bfe3804017803b1e4a0e640a88407080a40fc0018fa900960294108854c807700bc81c80091f8201b4066803b0c92193c35c86350086056c0b28fa9027622a425b87fb033640fa021c35300d240dc0508409008a41042d58181205618cc0248042814313ec28481af031a40fa034c353065a0e4c16a8405207e13ec40c403b819a00247e0803920720e24037402fa07206a40048fc11ff603ac0ae818700763c9401c80cd005e1a0c340917d225e01bc0a180690ff500be0d4903900763c9406680091f8200e47fd818702ba11a41ce8353035e13ec202837d00de0ac43248e7d005d00ee7fd800906a60e640a88405207e143401d8fa9009605f4051407980f240da04ec0091f820ee41e5807d8e523ea203cc32d00a20e543b34069895a427a029c1a9001211a4097404981a20eda001c4fb06a60124001900c809300247e0818d019205940d78683229600f67ec8451047d00ee0048fc1007e01e41f4806709f603ac0c98163007640f4288900d019204f4390870b0d0209348978143040a12b411b83af0492408a01dc0091f8203ac1f4844901b612b484f9037055e3ad4383403588a23f62004d0391fb20124004803b207a00f481b837f089a00d41f784ea806b00ec0248353006a014c7d480a10b0e00246ff8e0121561192029c049007640f401e903706fe00d400484fb07de3f6422684eb08ca13a4276850b02a640340298ffa80933f64024903b07c60d4c01a83d11f5200f481b83bb007640f41bf844d0e4a1eac35f84ad217a19940ab8ffa80930d4c01a83d11f5200ec81e800909f63f64226804904ea142c806805307b23fea029c7510279012601d903d007a40dc1bf800909f6113439286bf0c7200142414043834240d201ed039007640f48828f25070e00ec8828230807700ec81c8009006a047c284903f007a40dc21c8fd908a20ca43a4403d801214448068509207e047c79280cd20720e0c01e806f0336192201dc4a5001100d601d903700863ea40b9900d02de3fec0c3800902b613ec01a8f25019a01a40d74035823e40f401d903700863ea40b78ffb0012133c6ff8e0120720dfc02483cb07de0f6c81d90ab207e12f423284490069012601d9037064e047c81e806700863ea40b9900d02de3fec0c3807b00a6056c00483531bfe3804052807d04c2097c63d90ab2022408c81f804903aa0abc35d83f30c2501f627d8dff1c0240ac06881af0d06455c157903f04c6202201dc0431f5205cc806816f1ff6061c029815b001200ec8828f24807740e427d8dff1c0203340d786830c6a)) (q (ReplayFast.packedGroup 6 0x1334676410987020e246744013800a004a083c1e9084903fe2ef85dd0bc2008c34981fb03d231c2078c54b0f79028e00280a2802300142ee80f100220b6a078c5dd0bbe028e051836a81972e1c5c1858d16fd015e2ee805681470b6421340579c9e014e00280568087014c0218c830fa5014e0218ecb0086014c50c87d280a7028c56d80cb0146303c2f88595008639fc23480a317f6303c02985dd162e29ac5fb82eb0cf1032e21780a3814615642ba40a3808600742aa81e480a7188430c80a30aea159402981e48147010c31086190aee12ba029c9df095d010e0028b30806f00142a88894804f0674211401d806e29d40138ea70596169c2e489ef12c615f429585c7008600741b18e470752346c02980ff025606ec21f406986f620ba029c57d0b5e3b2c02985a2803b0074884857b0296150a01bc4e1004f005c2ef8039004e028c2e785c90a32277c00f85a70592243451a8303021201a2013c0a3002e3b2c86a85850a0600e42788305020e032c01b80f1004e06aa078c585008607b40784037817e00dc3b740cb8b26032a083cecb0952014c065c6f3220a00e41828106814700e43ec406786ba092c00d80a3019100e613280e30596019c4fb8039052a16142ef8007043209744f4862301960f4c71b85a28197161401c810c80cf00e42c2829504d2005c2ef804b029a1be201cc7390ede0ffc0f689f707e2032c321814f00720c2c2d18149055a0d9c3624039807216142ef806704f5032e0f6824a80730a542c285df0c2e0904065810f07fe07b401c410f8b0a177c30b80cb021b005c02589f716be1982084c57d01fe041e08382ed0abe039a083c21d002e435408384c909e212240f0855f0755041e122877a81b7008c00280da8207001416d40ff8a9e0eb429940fd883608e207dcba3218502e605c886680b3016431f40ad868207ec05685b70b721494386843081e730a46118c1d0db63092076c4991cfd03ae66f8cd6806b2bc401a8c8481d30b9421a40e1846620a206dc2d90859032e263816080ff1d4c3e2407b813e06fa02cc00500b212d43d482d70f45018e0d280ca80b3016464180e080b3036c02c80e100c61efc16c881c80c739fc25084a9059619cc03182d900fd018e03186f10d521eec3d7807b0f6901fe03186f10d52204440b880b00f7136c0bc87c10f9d018e03d807f12e22b6443e4059916e018c02c40db81b603863ef82d91079036e2ee80db07822c5c3aa40db877e177458b875a81ab02dc3fe40cd8dee000a064d1f104d9031e00284848183118452b40b986b20d2c3ff85df0a3202441ee40b7836e0c8205ad1df064502ce6a38d490c4502be57581e718fd02b60fd834105521a7c350865f036102ae2388472814b0b9c16c892e81431c9c190409d88d62b1204ac4d502fa0db438a83c90269024e19d8eac8123148442c408f83320422046c005154d00f62df87190c32186c76a820d04be30540d08617234e081c01e860e8117048404540858c02088a040c5e108ad01f62678195088901e616584a7096101be30b8031091d01a62d1885c80cf006414a89cb01aa17ca031c2d90091018603080599a2a016454484ef0485016602c8d15058e01860028a8a80b301642b78a8a80b3090c2b28a830b0a166c2ac8a8480a7140471040518bfa43d2024c00516ce011c024404b852a0ef2024ca1f05be2c62023c2cb0136169a022c08d12b500fe35389c104cd005e2ef857d0532005a01cc24b06b900a64b789610746254a00bc3f507f615f400b849b007200fc296852b00860d8c02280291b164422014c029058a00c2022c01707f6129c00387d8807f005c2e780298afa1b9a00bc03f002e0fec00e80390a26132c01483f5008a1b74432812c808b00fc00b80390a26133c0ff810c80872684296403f8afa00fc29583f5002e00e428984cb07f610042678749066900fe01c83fb0052005c28984cf09960fd42be85430a3a146429383e7025a1ab4060845280530fec00b83f5007215f42ef80290a5a1b742e785d70b92014437d84cb0cf500a61fd804f080201d200bc017092e177c1fa9239034a024c01f401787ea48e42be85df010a005c04080b907f601d4014826b017642aa014c3f52472010c24683fb005215f46e1813f1f3100a600380b9010a053c04080170052080400288ab10f223743f0877703ee1e6a021c0bf09f100fe2be90aa807b05344ef40398afa177c85686cf0bbe15f414c83f50a1e09ea01ac20f000500be0028a40801300141434003a07200bc8068fd9006a000c22681252079000e01a8fd9000640ec81c8009044e00bc8068125070a40f2004c0091f8203a41a986bf217a0c64332889d207e3fec81a80830e4d00d67ec9039000640ec0048fc11e4a00e401e828f006a089a01ecfd92072114481f802f201a067c1a982588077011c39280358d7e1b0c85e8651015608fa017c02f031a000c81d80091f82010c81b8047006a012c01d837d07323c9481c80cd00de45f4261403b806a010c81b8003207600bc1f2818d00fe00ec7d4803f007a3c94030827922b100f601d803c807f0334137403b806a010c81b8003207600bc1f2818d00fe00247e080c90776011401f4035807640e401a802e80773f64021903700123f04017887b00923c9401d8fa90e2a00247e080e9000640ec1f2837d00b2) (q (ReplayFast.packedGroup 6 0x1ec0bb87570162399203dc03d0382015404f86190b9e1c54296861b00f205f408e831f05d63a9c08f82a301ee004c30b85c70ba20cdc0028e611d7e0f345d380f3015a008a03cc03d0382015404f85cf0c3217444f380250e2a3a9c3d6852d00f20b146ee88a500f6395203cc6172362183a02ac61b0c32087c76a817e807b186c0e0803d0382186c30b801302b60c340628321138211bc3b5809f04ba48e402a82cf00660bfc17c83b3074245dc88f8065191a27aa02ac1c10c360c840628323023a267201ec25f007a05fa012c61724720c4a009c07900fa020c03f8025002601fc041807d004a0d8403c80550b5901fe04180390056090403f8097080d020e03c84cf07f6129442d868d000a020c2c289df048225340f68477047a0afc2c5408380f20fec051407b800a0f340fd89cc80ab01b402a8715061d00d62bf803480e3160403840739cfe1d3a000c0011aa101c60008b1680db0004108406380021a2a00fc001003d01760008f0480af000415240538002176a01dc03b06a2394401d849d1cfe236c2e887970b0e1d3a01dc0051376121201ac0010c4500b6263800e804b000426781c90b0e01ec00f809f09c60a640168ed5040e087a007c0eb00ba009473f8469001e00d453a867314d63eac61582eb08e60cca01ac03500ba015c01280530076010c577867315ca024c199403580ae00ec021833b08520ee4012800f00a60704165832300c60d8403682950f82080c10e803503f24072036c05d00ae0ee401d840280c70094029803b008600743e0821d0006083c2b88c8880bb009403c800e80af015c0608025001e014c01d81c1059629ac04a847d053a05bc27140578076009400e8e7f001e014c0e082cb1b161f0410e8203006a07e402b80951c8e047c168405781d2295a01dc02502b20094753802500ae11e4199803b175623dc02e8bb308d604e4012801d00762eec199858d1771017601d802500ae003c6fb85c7105626da02bc0251d4e015c01d80250952164c2aa8bb680af00ec0128ea71769014e7658024809f02746dc403b85ae0b7c50e4025800a091a008c33f0085003e00782d91215003e49482e714390006007803b004a177c00085c30b7a00443ab81230252187c28986f7000a17042ee85e10a96017444a8555020d0046007803b0c3a00942ef8203009e23d408e80110192034c68281230dee00042de85c50e4e0b0c02940258076003c0948011004a39141178dee804b015c0008005001e0e54441802500c639ec2268d7680c7177c2ee85e10856148c624405d9c2617042de85dd1d1e152c08b40578076003c008811d1a7e08bc6a24001801e004430e8057056a000202bc1df001d00060078715001e00ec08e812900ae010c002861f0bba17840c1805d0002018c6d68d0f1bde0594207888280c700142ef85dd014d00060088d3f1a8a095c000405d808616f42ee85e10b86277407c8d5708da118c4f240578076048c0074053801e01cc01d8129002217743bf89d7014100ee007803b00a60e640088e35001e397c44380ff045203346ed405380761774021800f0c3e177c2f0861d1cae0e141c08e5f1ca6047c2558125037202cc2238db71ae20ee4086887b123a1ca201dc03b0bbe17042de85dd01e2003c0088e350dee08bc6ed403b8bbe17742f083fb07ea010c1b0806d1ca5003e007805d0076046c30f83fb07fe018a007c08300e2015c02e861f0b86003c25f849303a5003e08d801100ba0fec2e2800f0076428455c832100a5020e2de85dd0b82003c2a58005112a39b429d8e0280af1714041811b00ba0fec01d800f002216f479d83210586014c02b8ce4810700ec08d805d07f61b640e540718076046c02e808307fe0a22007c05d0076046c1ff83fb017e0a2402e811b07fe003c15e80b5002200ec0d2819f19ca0c840388052801f02d4676801119ba046c02e83fb00760df430f85bf0b8633c4054800f07c60cac0c281a5033e111c1b98ce5199a455c13980d1098502fe30f85bf0106021c05f80a8816b01c42de85c300ae118c249805c80af017408d83fb00760df400884f709e23cec87481a3095a0c840298dbb1b3602d41588e731a96048402b40b58bc2177406d40538bba014a038d1e30c3e00ec08d805d07f60ffc03180110bbe177430e810f04ce003403887930512029c05a8dad1b1a375c6e98ddf06221fd2036c0050679017602181090bbe178402e894b002233741178cd080bb010c036812b002238fc116805d1bcd04ae1c480428077046c2ef85bd0bba17842e1812b0076010c096845d08b60d841fa847507123a3a096c03b0bc2177c09685c30b7a177408d91a306c104b601d812b00da010a01dc12d02560044098803b0466392201dc39306fa048411980111c7638fc6b68d4507d2114401d41318236170c2de845d02620fec095839b0022017407f82331bad04c6095801104663912097c391008504b60958011046638d2095ccf9198a04ac67a844b110504ae67c8cc5032e0824095837d072633b4674845107d21c9435f90bd047e1b1c660412b8bc2046c2ee84ab07ea177c1b0801319d1043e00885df0c3a0774087411b8b3e177c2e085bd0bba15143de41178a762252087c7710405017602e80110bbe178430e820308f623d41b483d70191043672983d71a3901b603681098212) (ReplayFast.packedGroup 6 0x174074403d86b60d54005840701ca036421b80850a520952004c00b006e14641a78031001a00241668859054d002601b8355000e0d6c3b49105069e00c4006849b054e07b4004905d025e3cfa01bc0050aca00f40038031006e001c01880a905d202fc0f784e0807b001c2d64037811a03cc1738013017d00c600380f9000e0274014c5650009005e034805e800f001c020801b0062036a003c00b000e0e4c1ab9105001a0d240488017059a02f200bc0270dde073a003c00700f20012003c017001626fc1ad8a351c42441400380370a9216ac0144037801600340ee89c1037a0c1c42040298a32035c0aa4007801626fc00388a9002e0d6c51a857d1c4214641af9105004e158c10081dd00521e7c114822b0176033c2a484f70b563cc431e8f4b0089002e005811100fa002c1aa8005006e00aa010c0710271002e01e80510726002c01082e30ace155410a40219cfe43d42e385551476008427f8e38801700f402883931cfe00742b3800a80a300f402880031a6e0074155807d00f229d42458bcb05c60b844b284ff13e500f6044803d013a019403e80791949019601e809d00a20aac044839500760e4c6568e7f0b420c240498ca5179a32ac17a8064812739fc1558cad06120aac4c9821d0aaa136465982f517a1014601e80a100a21fb4049809d86aa0ce2028c0a1013a014403e409d803a028c73f849d0139028e050801d0ace082c2aa8acc814302240508b03003a02741c98e7f0ace0082050c03d0112239424e82c700f2028400e873a8143100c1ad8ca481131594044805d06aa156473f873a8113127402e403d81120d5401e80a10aca156454740a187f62a4c2aa8a9a807b0fec3de80ed01423b040768559007902862b280ed05be15545e840938ab2155457e4089811203b42b38092813b01f403c8afa812701f4010408980fa0442040c0e10142136c05140438706010a03ec55f008501e62b5804280e311c4021406b895a0eba007c4c9001d01a6262800e80b7185c0074039869e03f2015c03901f1008e13f800e8037006c01c808c803716941b5801b012a00ac01c80c7005e023401185590221008e0098061016a146401180ad0832436c08580cd1c7a016c1a782f7010202ca011c08d018a004c30b858501a610a403486972382008c03380430fe60cec1e18433011203dc0e08d5a804710a4066802301f501a6214806101a61c0402e8067019a008c70840678b0a02e4197405d8ae2010a02dc0ab0202010a015c039001e161404a808d00560184063802f004a0172015c08b0b62031428b801b805601aa001c0671d96000c10e85ab01be016c1cc81290c5e2022001c0671d96006c038800300f1019610e8068800701941f8860b07f6000c3a78615023a43540018ecb003a048c0bd83050aaa05140f586b1073d01e606f8ecb00ce006c0388615023a000c032871502461f9c14d825a80e3037c1cc812900ea11641e740678b2604a43e0401b800601940f840039d96441406f8e7f073204a402180750c5e1f0400d821b00061f1c1128381203d019602680e3025239fa026c04d0732016e04d90d0809b3b2c882801d01be01d43178715009a22242d580dd00ca121c02d40658a920c140948065079e039a02dc0dd0a924354182805b008610441c583fc80cb010c094840d20d1016e021837906e20bc4375814480b30e6c03e404b813e027420980d0807f027c16c80c4807300bc019c103004f16040138013052a0fd42008066804f009c14a80390b02031c012801f0382327c025840501b20a4c06486951292044a018c26507da01c402d808b004e0734018800f052a0c342c085a5049a44a401f871521720bf417f82f907420c541388065074a45dc019805880e301c41f68079004e0a5400789c50ed6101422a8719225227b438a86ae80e309f44e58119024e01c422a85d10e3901c64e586df004f009c045406b81260b7405a402793ee168c01c80050a2a1ce414a858101aa0fec4fb83f107fe162406180ff00f201c405b81b705d601ac01385ff08ce175401f854a804f003c05880af01d6045406080270cf2029a07fc58107fe0a541f8806681ab16041ff873901860a541f8830101aa019a002c0050799032e00280ca815f001405740f9800a1662022c005008903ce002841e8083001402040f1800a10b2075c00511dd03a600283f881c3001472040db800a2512069c0050fc103460028b54819b001453b40c5800a2962060c005184902fe0028972816b001451440b3800a283a056c00514cd02a60028a00814f001461440a5800a2e1a051c00518fd02860028ca0813f001459d409d800a2b0204bc005107d02560028aaa8127001448b408b800a0a845bf40838832003a03fc0a508bd01f61f3804280f720dc00740538982014a03cc02509fd017e25c800e80ab017c007403d85be2f2a014c0430ae6157c44a851906b600f400b89ef000e0aec2a48e8700520e242d584dc8053010c2b9855f112a15240018f2b1e5a0e1451a8de109ee16ac797808b038e00a201ec35b008600f4201849b1e5e0e14795403d86b6010c1c8840309361da407040258026185c30d800f007a009418b81c1018a0c8419191b10ed648e40be811d0d5d009601e81c100aa027c01281c10c3601e40be803d00aa185c2e385d10026047438a831f1d4e)))) (q (q (ReplayFast.packedGroup 5 0x87417e801f063a3c22001c00b00e60174012811f024a000c06f87e300ea006438a866280bb01ec00e871700ee017203dc00d00fe155407a4077804a002a01ac2fd006900ae16c802a800b3bc4002401d803a001200ac015038901ce504800480e3313c002406f802a069a035c01503c501a600a84e080cf166c0024065802a0e5a031c0150289017e76e800480b3243400240578136001202ac5930009014e251800480a34344002404d8bf20012025c0151739012600a8bc2808f00544a04045802a0412021c015172d010600a8b98807f00545e0403d802a2f1201dc015128500e600a8bd0806f00545024033802a26e2018c01517ad00be00a8bd2805b00545e4402b802a2ab2014c0151639009e03b8004804b12a4002402389420012010c1590009006e7658004802f23dc00ac0470009004e02d802d006900363e080048013001486885cb001a001c004400380060012006c00509a601ca004c005087a188462c84d10882347c73f83eb001200344c980c9129209b2006c0051cfe013402c400b8c2a0012004c00508f200742014005805e040c0048013006e002c020800b008a002c0028013006e005c040800d015e0b6403080b300e2139a005c005002600dc0198014800b004c01d8017001a00cc00580370116040c00d81d9000a145416c80cb0095005e009801701061eb406340178206004c019803700360b6400ac04901a202940658020801b004c0058033001a0b1400a805b0106015c0348601006e100c65f8cad1c62005c02a80ef010e18cc621883119ee328c306831b00a60ae406b4015858a003400980370102085c01f808b0746005483f400d801600cc009803b1262008c34883b5001a07f412580990815003601982c505fa004c1ad803b00161a4430080370062003425984f7004a020483d907700863d52012c08300c601ea011c013007600cc2d6400b8206009c0098025001600a401d85a1006e32fc2c8802300560ec400b4023804a040c0098027001600a401d8039002a00940818027001600a40098355004500ae0098037042e0204045801b00d6425416c83a3013d00a60148402802f020c00b4029811e004a012c0290055004e081801b018e0b64012802f0206004c01585a50092029407880d1019604e2012c02b005200ac16c8103005e025c0128559007a0442022c2d90129010616c80cc807b019c02e4037a1b634dc063403192c61a42006d1090699002e08180098026031a003c00709ca002a003c00700120d5c1af85ac8013001c01b835b06aa1d4c0069105007a101c004878101b209440374009800e00dc1aa80310012132c4ef86ef0886) (ReplayFast.packedGroup 3 0x6603c806e801b003403682e500650036007800505ce011a002c009001a007454b801b0009003600680788003016c0004015803a0022005c5a5001301a40358559002a0024035856500dd00262c2801b00cd001e011800900a2172c003843c800b007c026805900f2007c002805508d2002c00c8025008a018c239803e804b015423482f505be01842398a6e803f003c00a401980320cc401b401985be00aa007c07d001b015c02c400388fe000a005c065000701c40014001801e0002001c00d0016009403980030032100c00e821d003e080c1468f08803f000c10e86408033006402e84d5000600d200cc05d0006)) (q (ReplayFast.packedGroup 2 0x2c00480010032009c007807e8003001c00c8021008a01bc0068017001e01a4000801b003a0104024804f005d00760038021008a005c02a846921861b5c8e086ed003a010c0168dab0079007655f8ad900960e8c018401b800e00640378017001e0d040138040801b003c002805f00a600e402885c70019) (q (ReplayFast.packedGroup 1 0xb7c0038005002e01bc00081fb00160134004805108d2000c013801105ce00ec4388012800701a4005804d0002000c028400b801e001416c80288003) (ReplayFast.packedGroup 0 0x15000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33549 : (runProg 6 (evenMask 217) (s33549,get4 s33549 0) p33549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h76 h84 h87 h90 h93 h99 h103 h104 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4366 u127 127),Z7326,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5310,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2076 104),Z5693,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3059 121),(R Z6412 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4566,(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2266 u12 12),Z5818,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3470,Z6614,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4938 u90 90) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1585,(R Z5499 u117 117),Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),Z6030,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3759,Z6775,Z3759,Z3759⟩⟩,⟨⟨(R Z703 u94 94),(R Z5200 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1821 52),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2813 126),(R Z6218 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4200 u93 93),Z6889,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4394 u93 93),Z7561,(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R Z5334 u90 90) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z6460,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z294,Z4630,Z294,Z294⟩,⟨(R u57 Z1239 57),(R (R Z5412 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),(R Z5852 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3569,Z6664,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z588 76),(R Z4967 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5518 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6066,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,Z6806,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z745 71),(R Z5228 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6266 u99 99),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R (R Z4258 u90 90) u93 93),Z6937,(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4418 u93 93) u127 127),(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨Z1046,(R Z5350 u90 90),Z1046,Z1046⟩,⟨Z2186,Z5772,Z2186,Z2186⟩,⟨Z3328,(R Z6508 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),Z4684,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1392 u75 75),(R Z5429 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2347,Z5958,Z2347,Z2347⟩,⟨Z3649,Z6727,Z3649,Z3649⟩⟩,⟨⟨Z620,Z4986,Z620,Z620⟩,⟨Z1729,(R Z5546 u93 93),Z1729,Z1729⟩,⟨Z2652,Z6120,Z2652,Z2652⟩,⟨Z3880,Z6830,Z3880,Z3880⟩⟩,⟨⟨(R u76 Z796 76),Z5247,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5632,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6324 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4284 u90 90),(R Z7097 u28 28),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4490,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5377 u90 90),Z1118,Z1118⟩,⟨(R Z2238 u75 75),Z5796,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3386,(R Z6556 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),Z4722,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5468,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2413,(R Z5990 u28 28),Z2413,Z2413⟩,⟨Z3716,(R Z6753 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u30 Z655 30),Z5034,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1759,(R (R Z5565 u93 93) u127 127),Z1759,Z1759⟩,⟨(R u52 Z2677 52),(R Z6176 u75 75),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z4076,Z6857,Z4076,Z4076⟩⟩,⟨⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,Z5665,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4308 u90 90),(R Z7224 u75 75),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4374 u93 93),Z7392,(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R Z5318 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5698 u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6420,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4584,(R Z7779 u99 99),Z247⟩,⟨(R u20 Z1195 20),(R Z5400 u90 90),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2271,Z5829,Z2271,Z2271⟩,⟨Z3503,Z6626,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z481 76),(R Z4943 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5503 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u104 Z2485 104),Z6040,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3776,Z6784,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5204 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1828 52),Z5588,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2825,(R Z6232 u75 75),Z2825,Z2825⟩,⟨Z4220,Z6893,Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4400 u93 93),Z7575,(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5338 u90 90) u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2136,(R Z5752 u127 127),Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),Z6470,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4642,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5416 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3575,Z6698,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z592 76),(R Z4971 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),(R Z5526 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6076 u99 99),Z2605,Z2605⟩,⟨Z3835,Z6810,Z3835,Z3835⟩⟩,⟨⟨Z758,(R Z5232 u93 93),Z758,Z758⟩,⟨Z1894,(R Z5616 u127 127),Z1894,Z1894⟩,⟨(R u104 Z2907 104),Z6284,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4263 u90 90),(R Z6961 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,Z7604,(R u1 Z45 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5356 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2194,Z5777,Z2194,Z2194⟩,⟨Z3351,Z6522,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4694 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1430 76),Z5434,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),Z5966,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3665,Z6735,Z3665,Z3665⟩⟩,⟨⟨Z626,Z4994,Z626,Z626⟩,⟨Z1740,(R (R Z5550 u93 93) u127 127),Z1740,Z1740⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6132 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3885,Z6835,Z3885,Z3885⟩⟩,⟨⟨Z800,Z5253,Z800,Z800⟩,⟨(R u104 Z1953 104),(R Z5637 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2955 121),Z6338,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4290 u90 90),(R Z7154 u99 99),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4506,(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5381 u90 90) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨Z3413,(R Z6568 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R Z4732 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5478,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2428,Z5998,Z2428,Z2428⟩,⟨Z3729,(R Z6758 u75 75),Z3729,Z3729⟩⟩,⟨⟨(R u30 Z669 30),(R Z5046 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1763,(R (R Z5571 u93 93) u127 127),Z1763,Z1763⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6184 u75 75),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z4092,(R Z6863 u99 99),Z4092,Z4092⟩⟩,⟨⟨(R u65 Z853 65),Z5287,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z5672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z6376 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4330,(R Z7261 u75 75),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4383 u93 93),(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨Z928,(R (R Z5326 u90 90) u127 127),Z928,Z928⟩,⟨(R u57 Z2089 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z6428,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z269,Z4596,(R Z7822 u99 99),Z269⟩,⟨Z1206,(R (R Z5404 u90 90) u117 117),Z1206,Z1206⟩,⟨Z2276,(R Z5836 u127 127),Z2276,Z2276⟩,⟨Z3522,(R Z6640 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z515 u12 12),(R Z4947 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,(R Z5510 u93 93),Z1614,Z1614⟩,⟨(R u104 Z2498 104),Z6048,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3805,Z6790,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1838 52),Z5593,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2836,Z6244,Z2836,Z2836⟩,⟨(R Z4240 u117 117),Z6898,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4405 u93 93) u117 117),Z7584,(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5342 u90 90),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z6484,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z310 7),Z4650,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1365 u28 28),(R Z5420 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5866,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,(R Z6714 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z4975 u93 93) u117 117),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u65 Z1695 65),(R Z5530 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6090,Z2611,Z2611⟩,⟨Z3859,Z6815,Z3859,Z3859⟩⟩,⟨⟨Z782,Z5236,Z782,Z782⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5624 u127 127),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6300,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4271 u90 90),(R Z7037 u75 75),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4452,(R Z7615 u99 99),(R u65 Z65 65)⟩,⟨(R u30 Z1078 30),(R Z5360 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2207,(R Z5788 u127 127),Z2207,Z2207⟩,⟨Z3359,(R Z6536 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1450 30),(R Z5439 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2391 126),Z5974,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3672,(R Z6741 u99 99),Z3672,Z3672⟩⟩,⟨⟨(R Z646 u93 93),Z5000,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1749,(R Z5554 u93 93),Z1749,Z1749⟩,⟨(R u52 Z2667 52),(R Z6142 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3967,(R (R Z6841 u28 28) u99 99),Z3967,Z3967⟩⟩,⟨⟨Z811,(R Z5257 u127 127),Z811,Z811⟩,⟨Z1957,Z5644,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6352,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R Z7175 u75 75),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4530,(R Z7740 u28 28),(R u76 Z182 76)⟩,⟨(R u7 Z1135 7),(R Z5385 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z5805,Z2247,Z2247⟩,⟨Z3425,Z6580,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z5482,Z1557,Z1557⟩,⟨(R (R Z2448 u103 103) u127 127),Z6006,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3737,Z6764,Z3737,Z3737⟩⟩,⟨⟨Z685,(R (R Z5053 u117 117) u127 127),Z685,Z685⟩,⟨Z1773,(R Z5575 u93 93),Z1773,Z1773⟩,⟨(R u52 (R u20 Z2685 20) 52),(R (R Z6194 u28 28) u75 75),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,⟨Z4102,Z6870,Z4102,Z4102⟩⟩,⟨⟨Z864,Z5296,Z864,Z864⟩,⟨(R u104 Z2068 104),Z5678,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3031 57),Z6390,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4348,Z7294,Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4388 u93 93),(R Z7512 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5330 u90 90) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5710,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z6446,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z289,Z4614,Z289,Z289⟩,⟨Z1228,(R (R Z5408 u90 90) u117 117),Z1228,Z1228⟩,⟨Z2280,(R Z5842 u127 127),Z2280,Z2280⟩,⟨Z3546,(R Z6652 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4951 u90 90) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1649,(R Z5514 u93 93),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3820,(R Z6796 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u7 Z725 7),(R Z5223 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1862 104),Z5603,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2849,(R Z6256 u28 28),Z2849,Z2849⟩,⟨Z4246,Z6920,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4412 u93 93),(R (R Z7590 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z1027,(R Z5346 u90 90),Z1027,Z1027⟩,⟨Z2177,Z5766,Z2177,Z2177⟩,⟨Z3323,Z6500,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z318 71),Z4668,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R Z5424 u93 93),Z1378,Z1378⟩,⟨Z2342,(R (R Z5871 u117 117) u127 127),Z2342,Z2342⟩,⟨Z3642,Z6720,Z3642,Z3642⟩⟩,⟨⟨Z605,Z4979,Z605,Z605⟩,⟨Z1712,(R (R Z5538 u93 93) u117 117),Z1712,Z1712⟩,⟨(R u52 Z2620 52),(R Z6104 u75 75),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3864,(R Z6822 u99 99),Z3864,Z3864⟩⟩,⟨⟨Z788,Z5242,Z788,Z788⟩,⟨Z1924,(R Z5628 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6312 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4278 u90 90),Z7059,(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R Z7643 u28 28),(R u65 Z69 65)⟩,⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨Z2216,(R Z5792 u117 117),Z2216,Z2216⟩,⟨Z3376,(R (R Z6544 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4708 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5447,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2401,Z5982,Z2401,Z2401⟩,⟨Z3708,(R Z6748 u75 75),Z3708,Z3708⟩⟩,⟨⟨(R Z651 u93 93),Z5022,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1754,(R Z5559 u93 93),Z1754,Z1754⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6160,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z4062,Z6852,Z4062,Z4062⟩⟩,⟨⟨(R u1 Z825 1),Z5268,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1965 104),Z5650,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4303 u90 90),(R (R Z7217 u28 28) u75 75),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4548,(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5389 u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z5810 u127 127),Z2254,Z2254⟩,⟨Z3443,Z6600,Z3443,Z3443⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨Z1574,Z5489,Z1574,Z1574⟩,⟨(R (R Z2453 u103 103) u127 127),Z6018,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3754,Z6768,Z3754,Z3754⟩⟩,⟨⟨Z696,(R Z5195 u90 90),Z696,Z696⟩,⟨Z1790,(R Z5579 u93 93),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6204 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4191 u90 90),Z6885,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u20 Z877 20),Z5305,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z2072 104),(R Z5686 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3046 121),Z6402,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4358,Z7320,Z4358,Z4358⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4370 u93 93),Z7329,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5313 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5695,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z3060 121),Z6414,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4570,(R Z7769 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨(R Z2267 u12 12),(R Z5819 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3471,Z6616,Z3471,Z3471⟩⟩,⟨⟨Z473,(R Z4939 u90 90),Z473,Z473⟩,⟨(R (R Z1600 u87 87) u93 93),Z5500,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6032,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3760,Z6776,Z3760,Z3760⟩⟩,⟨⟨(R Z704 u94 94),(R Z5201 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1822,(R Z5584 u93 93),Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R Z6220 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4206,Z6890,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4396 u93 93),(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z5335 u90 90) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6462,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z295,Z4632,Z295,Z295⟩,⟨(R u57 Z1248 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,(R Z5853 u117 117),Z2285,Z2285⟩,⟨Z3570,Z6670,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z589 76),(R Z4968 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5519 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u52 Z2576 52),Z6068,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3825,Z6807,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z746 71),(R Z5229 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z5613 u117 117),Z1879,Z1879⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6268 u99 99),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z6939 u99 99),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4420 u93 93) u127 127),(R Z7598 u99 99),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5351 u90 90) u127 127),Z1047,Z1047⟩,⟨Z2187,(R Z5773 u127 127),Z2187,Z2187⟩,⟨Z3337,Z6512,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4686,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1393 u75 75),Z5431,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2377 126),Z5960,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3651,Z6728,Z3651,Z3651⟩⟩,⟨⟨Z621,(R Z4987 u117 117),Z621,Z621⟩,⟨Z1734,(R (R Z5547 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2657,Z6124,Z2657,Z2657⟩,⟨Z3881,Z6831,Z3881,Z3881⟩⟩,⟨⟨(R u76 Z797 76),Z5248,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5633,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6328,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4286 u90 90),(R Z7133 u28 28),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4494,(R Z7714 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5378 u90 90) u117 117),Z1121,Z1121⟩,⟨(R (R Z2239 u75 75) u99 99),Z5797,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3388,(R Z6558 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4724,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5472 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2417,(R Z5992 u28 28),Z2417,Z2417⟩,⟨Z3719,(R Z6755 u75 75),Z3719,Z3719⟩⟩,⟨⟨Z657,(R Z5035 u127 127),Z657,Z657⟩,⟨Z1760,(R Z5567 u93 93),Z1760,Z1760⟩,⟨(R u52 Z2678 52),(R Z6178 u75 75),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z4082,Z6859,Z4082,Z4082⟩⟩,⟨⟨(R u65 Z847 65),Z5280,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z5666,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6370,Z3018,Z3018⟩,⟨(R (R Z4310 u90 90) u127 127),(R (R Z7251 u28 28) u75 75),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4375 u93 93),Z7412,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5322 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5699,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3107,(R Z6422 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z261,Z4590,(R Z7781 u99 99),Z261⟩,⟨Z1197,(R Z5401 u90 90),Z1197,Z1197⟩,⟨(R u76 Z2272 76),(R Z5831 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3517,Z6628,Z3517,Z3517⟩⟩,⟨⟨Z484,(R Z4944 u90 90),Z484,Z484⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5505 u117 117) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u104 Z2489 104),Z6042,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3780,Z6785,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z713 7),(R Z5205 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1832 52),Z5590,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2826,Z6236,Z2826,Z2826⟩,⟨Z4224,(R Z6894 u99 99),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4402 u93 93),(R Z7578 u28 28),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2151,Z5753,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),Z6472,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4644,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R (R Z5417 u90 90) u127 127),Z1341,Z1341⟩,⟨Z2289,(R Z5861 u127 127),Z2289,Z2289⟩,⟨Z3579,Z6700,Z3579,Z3579⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z4972 u93 93),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u1 Z1672 1),(R Z5527 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6078,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3837,(R Z6811 u99 99),Z3837,Z3837⟩⟩,⟨⟨Z774,(R Z5233 u93 93),Z774,Z774⟩,⟨Z1895,Z5617,Z1895,Z1895⟩,⟨(R u104 Z2914 104),Z6292,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4264 u90 90),(R Z6964 u99 99),(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4442,(R Z7605 u99 99),(R u65 Z62 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5357 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2196,(R Z5778 u127 127),Z2196,Z2196⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R Z4696 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),Z5435,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),Z5968,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3666,Z6737,Z3666,Z3666⟩⟩,⟨⟨Z629,Z4995,Z629,Z629⟩,⟨Z1741,(R Z5551 u93 93),Z1741,Z1741⟩,⟨(R (R Z2663 u99 99) u116 116),Z6134,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3886,Z6836,Z3886,Z3886⟩⟩,⟨⟨(R u76 Z802 76),(R Z5254 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u104 Z1954 104),Z5638,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2956 121),Z6340,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4291 u90 90),(R Z7155 u99 99),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4508,(R Z7735 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5382 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,(R Z5801 u127 127),Z2243,Z2243⟩,⟨Z3415,Z6572,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨Z2431,Z6000,Z2431,Z2431⟩,⟨Z3732,(R Z6760 u75 75),Z3732,Z3732⟩⟩,⟨⟨Z679,(R Z5047 u117 117),Z679,Z679⟩,⟨Z1764,(R Z5572 u93 93),Z1764,Z1764⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6188 u75 75),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z4094,(R Z6865 u99 99),Z4094,Z4094⟩⟩,⟨⟨(R u65 Z854 65),(R Z5288 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z5673,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6378,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4334,(R Z7262 u75 75),Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4384 u93 93),(R Z7494 u99 99),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5327 u90 90) u93 93),Z943,Z943⟩,⟨(R u57 Z2095 57),Z5705,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3121 u116 116),Z6434,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z270,Z4598,(R Z7827 u99 99),Z270⟩,⟨Z1222,(R Z5405 u90 90),Z1222,Z1222⟩,⟨(R u76 Z2277 76),(R Z5837 u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3524,(R Z6642 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4948 u90 90) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨(R Z2503 u128 128),Z6050,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3806,Z6792,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z720 7),Z5216,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1855 104),Z5596,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2839,Z6248,Z2839,Z2839⟩,⟨Z4242,Z6900,Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4406 u93 93) u117 117),Z7585,(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5343 u90 90),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5758,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3320,Z6492,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,(R Z5421 u93 93),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5867 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,Z6715,Z3620,Z3620⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z4976 u93 93),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u65 Z1703 65),(R (R Z5531 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z6092,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3860,Z6817,Z3860,Z3860⟩⟩,⟨⟨(R Z783 u12 12),Z5237,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5625,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z2940 57),Z6304,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4274 u90 90),(R Z7050 u75 75),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,Z7622,(R u65 Z66 65)⟩,⟨Z1079,(R Z5361 u90 90),Z1079,Z1079⟩,⟨Z2209,Z5789,Z2209,Z2209⟩,⟨Z3372,(R Z6538 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1455 30),Z5441,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2393 126),Z5976,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3675,Z6742,Z3675,Z3675⟩⟩,⟨⟨Z647,Z5010,Z647,Z647⟩,⟨Z1750,(R (R Z5555 u93 93) u117 117),Z1750,Z1750⟩,⟨(R u52 Z2668 52),Z6146,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨(R Z4058 u90 90),(R Z6844 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1961 104),(R Z5646 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2960 121),Z6354,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7179 u75 75),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4531,(R (R Z7741 u28 28) u99 99),(R u76 Z185 76)⟩,⟨(R u7 Z1137 7),(R (R Z5386 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z5806 u127 127),Z2248,Z2248⟩,⟨Z3427,Z6586,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),Z4928,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,Z5483,Z1558,Z1558⟩,⟨(R Z2449 u103 103),Z6008,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3738,Z6765,Z3738,Z3738⟩⟩,⟨⟨Z689,Z5054,Z689,Z689⟩,⟨Z1787,(R (R Z5576 u93 93) u127 127),Z1787,Z1787⟩,⟨(R u52 (R u20 Z2686 20) 52),(R (R Z6196 u28 28) u75 75),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z4104,Z6871,Z4104,Z4104⟩⟩,⟨⟨(R u20 Z866 20),Z5298,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u104 Z2069 104),(R Z5679 u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3032 57),Z6392,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4350,Z7295,Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4390 u93 93),(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5331 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z5711,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6448,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z290,Z4616,Z290,Z290⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5409 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2281 76),Z5845,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3550,Z6658,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z585 76),(R Z4952 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1653 u94 94),(R Z5515 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3821,Z6797,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z733 71),(R Z5225 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5606,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2850,Z6258,Z2850,Z2850⟩,⟨Z4248,Z6923,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u93 93),(R Z7591 u28 28),(R u1 Z38 1)⟩,⟨Z1032,(R Z5347 u90 90),Z1032,Z1032⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨Z3324,Z6502,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z319 71),(R Z4670 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1388 u75 75),(R Z5425 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2344,(R Z5872 u127 127),Z2344,Z2344⟩,⟨Z3644,Z6723,Z3644,Z3644⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨Z1723,(R Z5540 u93 93),Z1723,Z1723⟩,⟨(R u52 Z2623 52),Z6108,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3866,Z6823,Z3866,Z3866⟩⟩,⟨⟨(R u76 Z790 76),(R Z5243 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1931,Z5629,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6314,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4279 u90 90),Z7070,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4478,(R Z7688 u28 28),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5372 u90 90) u127 127),Z1105,Z1105⟩,⟨Z2221,Z5793,Z2221,Z2221⟩,⟨Z3382,(R Z6546 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z365 71),(R Z4712 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5449,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2402,Z5984,Z2402,Z2402⟩,⟨Z3710,(R Z6749 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨Z1755,(R Z5561 u93 93),Z1755,Z1755⟩,⟨(R u52 Z2674 52),Z6168,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨(R Z4067 u93 93),Z6853,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R u1 Z827 1),Z5270,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1966 104),(R Z5652 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2964 121),(R Z6362 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4304 u90 90),(R Z7218 u75 75),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4554,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5390 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R (R Z5813 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3445,(R Z6602 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z461 u12 12),Z4935,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1577,Z5494,Z1577,Z1577⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3756,Z6770,Z3756,Z3756⟩⟩,⟨⟨(R Z699 u94 94),(R Z5196 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,(R (R Z5580 u93 93) u127 127),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6206 u75 75) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4192 u90 90),Z6886,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u20 Z879 20),(R Z5307 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z2073 104),Z5688,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z3047 121),Z6404,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4360,(R Z7322 u28 28),Z4360,Z4360⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4371 u93 93),Z7367,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5314 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5696,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R Z3069 u127 127),Z6416,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4578,Z7772,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1187 20),(R Z5398 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2269,Z5823,Z2269,Z2269⟩,⟨Z3472,Z6618,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),(R Z4940 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5501,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6036 u75 75),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3762,Z6780,Z3762,Z3762⟩⟩,⟨⟨Z705,(R Z5202 u90 90),Z705,Z705⟩,⟨(R u52 Z1826 52),(R (R Z5585 u93 93) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2816 126),(R Z6222 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4211,(R Z6891 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4398 u93 93),Z7569,(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6464,Z3231,Z3231⟩⟩,⟨⟨Z296,(R Z4633 u117 117),Z296,Z296⟩,⟨(R u121 Z1276 121),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),Z5854,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3572,Z6672,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z590 76),(R Z4969 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,(R (R Z5520 u93 93) u127 127),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z6070,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3830,(R Z6808 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z751 71),(R Z5230 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,Z5614,Z1885,Z1885⟩,⟨Z2878,Z6272,Z2878,Z2878⟩,⟨(R (R Z4260 u90 90) u93 93),Z6953,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,Z7599,(R u1 Z43 1)⟩,⟨Z1049,(R Z5353 u90 90),Z1049,Z1049⟩,⟨Z2188,Z5774,Z2188,Z2188⟩,⟨Z3339,Z6518,Z3339,Z3339⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨(R u76 Z1426 76),Z5432,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2380 126),(R Z5962 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3661,(R Z6731 u75 75),Z3661,Z3661⟩⟩,⟨⟨Z623,Z4989,Z623,Z623⟩,⟨Z1735,(R Z5548 u93 93),Z1735,Z1735⟩,⟨(R (R Z2660 u99 99) u116 116),Z6126,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3882,(R Z6832 u99 99),Z3882,Z3882⟩⟩,⟨⟨Z798,Z5250,Z798,Z798⟩,⟨(R u104 Z1951 104),(R Z5634 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6334,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4287 u90 90),(R Z7145 u99 99),(R Z4287 u90 90),(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4496,Z7727,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5379 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z5798 u117 117),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3390,(R Z6560 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4728 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5473,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2423,Z5994,Z2423,Z2423⟩,⟨Z3725,(R Z6756 u75 75),Z3725,Z3725⟩⟩,⟨⟨Z663,Z5042,Z663,Z663⟩,⟨Z1761,(R (R Z5568 u93 93) u117 117),Z1761,Z1761⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6180 u75 75),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨Z4086,Z6860,Z4086,Z4086⟩⟩,⟨⟨(R u65 Z849 65),Z5283,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z5667,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6372,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4316 u93 93),(R (R Z7254 u28 28) u75 75),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4376 u93 93),(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5323 u90 90) u117 117),Z917,Z917⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6424 u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z267,Z4592,Z7791,Z267⟩,⟨(R u20 Z1199 20),(R (R Z5402 u90 90) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2274,(R Z5832 u117 117),Z2274,Z2274⟩,⟨Z3519,(R Z6632 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R Z491 u90 90),(R Z4945 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z5508 u127 127),Z1606,Z1606⟩,⟨(R u104 Z2491 104),Z6044,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3782,(R Z6786 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z714 7),(R Z5206 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨Z2827,Z6238,Z2827,Z2827⟩,⟨Z4231,Z6895,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4403 u93 93),Z7579,(R u65 Z31 65)⟩,⟨(R u20 Z982 20),(R Z5340 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5754,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,Z6478,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),(R Z4646 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,(R Z5418 u93 93),Z1358,Z1358⟩,⟨Z2295,(R Z5863 u117 117),Z2295,Z2295⟩,⟨Z3609,Z6708,Z3609,Z3609⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4973 u93 93),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u65 Z1692 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6080,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3854,Z6812,Z3854,Z3854⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5234 u93 93) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1897,Z5618,Z1897,Z1897⟩,⟨(R u104 Z2920 104),Z6294,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4266 u90 90),(R Z7009 u99 99),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4448,(R Z7612 u99 99),(R u65 Z63 65)⟩,⟨Z1076,(R Z5358 u90 90),Z1076,Z1076⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨Z3353,Z6532,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),Z4698,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5437,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z5970,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3668,(R Z6738 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z632,Z4996,Z632,Z632⟩,⟨Z1744,(R Z5552 u93 93),Z1744,Z1744⟩,⟨(R (R Z2664 u99 99) u116 116),Z6136,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3931,(R Z6839 u28 28),Z3931,Z3931⟩⟩,⟨⟨(R u76 Z803 76),Z5255,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1955,Z5640,Z1955,Z1955⟩,⟨(R u121 Z2957 121),Z6348,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4294 u90 90),Z7167,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4510 u127 127),(R Z7737 u28 28),Z141⟩,⟨(R Z1128 u94 94),(R Z5383 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2244,Z5802,Z2244,Z2244⟩,⟨Z3422,(R Z6574 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R Z4923 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z5480 u127 127),Z1554,Z1554⟩,⟨Z2434,(R Z6002 u99 99),Z2434,Z2434⟩,⟨Z3733,(R Z6761 u75 75),Z3733,Z3733⟩⟩,⟨⟨Z680,(R Z5051 u117 117),Z680,Z680⟩,⟨Z1767,(R (R Z5573 u93 93) u117 117),Z1767,Z1767⟩,⟨(R u52 Z2683 52),(R Z6190 u75 75),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z4098,(R Z6866 u99 99),Z4098,Z4098⟩⟩,⟨⟨(R u65 Z856 65),Z5289,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z5674,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6380,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4340,(R (R Z7265 u75 75) u99 99),Z4340,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4386 u93 93),Z7497,(R u65 Z19 65)⟩,⟨Z958,(R (R Z5328 u90 90) u93 93),Z958,Z958⟩,⟨(R u57 Z2099 57),(R Z5707 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6436,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z271,Z4602,Z7841,Z271⟩,⟨Z1223,(R Z5406 u90 90),Z1223,Z1223⟩,⟨(R u76 Z2278 76),Z5838,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3525,(R Z6644 u99 99),Z3525,Z3525⟩⟩,⟨⟨Z519,(R Z4949 u90 90),Z519,Z519⟩,⟨Z1638,(R Z5512 u93 93),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3808,Z6793,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z722 7),Z5217,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1857 104),(R Z5597 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2840,Z6252,Z2840,Z2840⟩,⟨Z4243,(R Z6901 u75 75),Z4243,Z4243⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4407 u93 93) u117 117),(R Z7588 u28 28),Z35⟩,⟨Z1023,(R Z5344 u90 90),Z1023,Z1023⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨Z3321,(R Z6494 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),Z4666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R Z5422 u93 93),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3632,Z6716,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z598 76),(R Z4977 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1704 65),(R Z5534 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6098,Z2613,Z2613⟩,⟨Z3861,Z6820,Z3861,Z3861⟩⟩,⟨⟨(R u76 Z785 76),Z5238,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1922 u117 117),Z5626,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),Z6308,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4275 u90 90),Z7055,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4466 u127 127),Z7627,(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5362 u90 90) u127 127),Z1082,Z1082⟩,⟨Z2210,Z5790,Z2210,Z2210⟩,⟨Z3373,(R Z6540 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z4706 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z5442 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z5978,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3677,Z6744,Z3677,Z3677⟩⟩,⟨⟨(R Z649 u93 93),Z5014,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1752,(R Z5557 u93 93),Z1752,Z1752⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6148,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨(R Z4059 u90 90),(R Z6845 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1962 104),(R Z5648 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7185 u75 75),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4543,(R Z7744 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5387 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R Z5807 u117 117),Z2250,Z2250⟩,⟨Z3430,Z6588,Z3430,Z3430⟩⟩,⟨⟨(R Z436 u75 75),Z4929,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1560,(R Z5484 u117 117),Z1560,Z1560⟩,⟨(R (R Z2451 u103 103) u127 127),Z6014,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3739,Z6766,Z3739,Z3739⟩⟩,⟨⟨Z691,(R Z5193 u90 90),Z691,Z691⟩,⟨Z1788,(R (R Z5577 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2735,(R Z6200 u75 75),Z2735,Z2735⟩,⟨Z4114,Z6878,Z4114,Z4114⟩⟩,⟨⟨(R u20 Z868 20),Z5301,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u104 Z2070 104),Z5680,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3033 57),Z6398,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4352,Z7298,Z4352,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4391 u93 93),(R Z7523 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5332 u90 90) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z6452,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z292,(R Z4618 u127 127),Z292,Z292⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5410 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2282,(R Z5846 u127 127),Z2282,Z2282⟩,⟨Z3564,Z6660,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z586 76),Z4961,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5516 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6062 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3822,(R Z6799 u99 99),Z3822,Z3822⟩⟩,⟨⟨(R u71 Z739 71),(R Z5226 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z5607 u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6260,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨(R Z4254 u90 90),(R Z6925 u99 99),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u93 93),(R Z7593 u28 28),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5348 u90 90) u117 117),Z1038,Z1038⟩,⟨Z2183,Z5769,Z2183,Z2183⟩,⟨Z3325,Z6504,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z320 71),Z4674,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u75 75),(R Z5426 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨Z3645,(R Z6724 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z609,Z4983,Z609,Z609⟩,⟨Z1724,(R Z5542 u93 93),Z1724,Z1724⟩,⟨Z2625,Z6112,Z2625,Z2625⟩,⟨Z3868,Z6826,Z3868,Z3868⟩⟩,⟨⟨(R u76 Z791 76),Z5245,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5630,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6316,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4282 u90 90),Z7073,(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4484,(R Z7693 u28 28),(R u65 Z71 65)⟩,⟨Z1108,(R Z5373 u90 90),Z1108,Z1108⟩,⟨(R Z2236 u99 99),Z5794,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3384,(R Z6548 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5453 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3712,(R Z6750 u75 75),Z3712,Z3712⟩⟩,⟨⟨Z653,Z5029,Z653,Z653⟩,⟨Z1757,(R (R Z5562 u93 93) u117 117),Z1757,Z1757⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6172 u75 75),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨(R Z4068 u93 93),Z6855,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4306 u90 90),(R (R Z7220 u75 75) u99 99),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4555,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z5814,Z2259,Z2259⟩,⟨Z3446,(R Z6604 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z462 u12 12),(R Z4936 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1578,Z5496,Z1578,Z1578⟩,⟨Z2461,Z6026,Z2461,Z2461⟩,⟨Z3757,(R Z6772 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R Z701 u94 94),(R Z5198 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1818,(R (R Z5581 u93 93) u117 117),Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R (R Z6208 u75 75) u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4198 u93 93),Z6887,(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩,⟨⟨Z897,(R Z5308 u117 117),Z897,Z897⟩,⟨(R u104 Z2074 104),Z5691,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3048 121),Z6408,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4362,Z7323,Z4362,Z4362⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4372 u93 93),(R Z7370 u99 99),(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5317 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5697 u127 127),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3071,Z6418,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R Z7778 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5399 u90 90) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2270,(R Z5828 u117 117),Z2270,Z2270⟩,⟨Z3500,Z6620,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z479 76),(R Z4942 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5502 u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u104 Z2482 104),Z6038,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3763,Z6782,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R Z5203 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R (R Z5586 u93 93) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R Z6224 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4216,Z6892,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4399 u93 93),Z7572,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R (R Z5337 u90 90) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6468 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z297,(R Z4636 u117 117),Z297,Z297⟩,⟨(R u121 Z1277 121),(R Z5415 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z5855,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3574,Z6692,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z591 76),(R Z4970 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1663 1),(R Z5523 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z6074 u99 99),Z2596,Z2596⟩,⟨Z3833,Z6809,Z3833,Z3833⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5231 u93 93) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨(R u52 Z2885 52),Z6280,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4262 u90 90),Z6960,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4434,Z7602,(R u1 Z44 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5354 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2189,(R Z5775 u117 117),Z2189,Z2189⟩,⟨Z3341,Z6520,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),(R Z4692 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨(R u126 Z2382 126),(R Z5964 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3663,Z6733,Z3663,Z3663⟩⟩,⟨⟨Z625,(R Z4990 u127 127),Z625,Z625⟩,⟨Z1736,(R Z5549 u93 93),Z1736,Z1736⟩,⟨(R Z2661 u116 116),(R Z6130 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3883,Z6833,Z3883,Z3883⟩⟩,⟨⟨Z799,Z5251,Z799,Z799⟩,⟨(R u104 Z1952 104),Z5636,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2954 121),Z6336,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4288 u90 90),Z7148,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4504,(R Z7733 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5380 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5799,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3412,(R Z6566 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z387,(R Z4730 u127 127),Z387,Z387⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5474,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2427,Z5996,Z2427,Z2427⟩,⟨Z3727,(R (R Z6757 u75 75) u99 99),Z3727,Z3727⟩⟩,⟨⟨(R u30 Z666 30),Z5045,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1762,(R Z5570 u93 93),Z1762,Z1762⟩,⟨(R u52 Z2680 52),(R Z6182 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z4090,Z6862,Z4090,Z4090⟩⟩,⟨⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z5670,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z6374 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4322,(R (R Z7258 u75 75) u99 99),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4382 u93 93),(R Z7416 u99 99),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z5325 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u57 Z2086 57),(R Z5701 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6426,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z268,Z4594,(R Z7799 u99 99),Z268⟩,⟨(R u20 Z1200 20),(R Z5403 u90 90),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u76 Z2275 76),(R (R Z5834 u117 117) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3521,(R Z6638 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R Z514 u12 12),(R Z4946 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1609 30),(R Z5509 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u104 Z2495 104),Z6046,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3803,Z6787,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1834 52),Z5592,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2830,Z6240,Z2830,Z2830⟩,⟨Z4236,Z6897,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4404 u93 93),(R Z7581 u99 99),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5341 u90 90),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5755,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z6480,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),(R Z4648 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R Z5419 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z5864 u117 117),Z2310,Z2310⟩,⟨Z3610,Z6713,Z3610,Z3610⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z4974 u93 93),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u65 Z1694 65),(R Z5529 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6086,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3858,Z6814,Z3858,Z3858⟩⟩,⟨⟨(R Z780 u12 12),Z5235,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1919 u103 103),Z5619,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6296,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4267 u90 90),Z7031,(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4450,(R Z7614 u99 99),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5359 u90 90) u117 117),Z1077,Z1077⟩,⟨Z2204,(R (R Z5785 u117 117) u127 127),Z2204,Z2204⟩,⟨Z3355,(R Z6534 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),Z4700,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1449 30),Z5438,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2390 126),Z5972,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3670,Z6740,Z3670,Z3670⟩⟩,⟨⟨Z638,Z4997,Z638,Z638⟩,⟨Z1746,(R Z5553 u93 93),Z1746,Z1746⟩,⟨(R Z2665 u99 99),Z6138,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3935,(R Z6840 u28 28),Z3935,Z3935⟩⟩,⟨⟨Z808,Z5256,Z808,Z808⟩,⟨Z1956,(R Z5642 u127 127),Z1956,Z1956⟩,⟨(R u121 Z2958 121),Z6350,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4295 u90 90),(R Z7173 u75 75),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4514,(R Z7738 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5384 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5804,Z2245,Z2245⟩,⟨Z3424,(R Z6576 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),Z4924,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,Z5481,Z1555,Z1555⟩,⟨Z2440,(R Z6004 u99 99),Z2440,Z2440⟩,⟨Z3735,(R Z6763 u75 75),Z3735,Z3735⟩⟩,⟨⟨Z683,(R Z5052 u117 117),Z683,Z683⟩,⟨Z1770,(R Z5574 u93 93),Z1770,Z1770⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6192 u75 75),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,⟨Z4100,(R Z6868 u99 99),Z4100,Z4100⟩⟩,⟨⟨Z859,Z5290,Z859,Z859⟩,⟨(R u104 Z2067 104),Z5675,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3030 57),Z6386,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4342,(R Z7287 u75 75),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4387 u93 93),Z7501,(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5329 u90 90) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2112 121),Z5708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6440,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,Z4610,Z287,Z287⟩,⟨Z1224,(R (R Z5407 u90 90) u127 127),Z1224,Z1224⟩,⟨Z2279,Z5841,Z2279,Z2279⟩,⟨Z3545,(R Z6650 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z583 76),(R Z4950 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1640,(R Z5513 u93 93),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3818,Z6794,Z3818,Z3818⟩⟩,⟨⟨(R u7 Z723 7),(R Z5222 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1859,Z5601,Z1859,Z1859⟩,⟨Z2848,(R Z6254 u28 28),Z2848,Z2848⟩,⟨Z4244,Z6919,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4408 u93 93) u117 117),(R Z7589 u28 28),(R u1 Z36 1)⟩,⟨Z1025,(R Z5345 u90 90),Z1025,Z1025⟩,⟨Z2173,Z5761,Z2173,Z2173⟩,⟨Z3322,(R Z6496 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z4667,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨Z2336,(R Z5869 u117 117),Z2336,Z2336⟩,⟨Z3633,Z6718,Z3633,Z3633⟩⟩,⟨⟨Z599,(R (R Z4978 u93 93) u127 127),Z599,Z599⟩,⟨(R Z1706 u99 99),(R Z5537 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2619 52),Z6100,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3863,Z6821,Z3863,Z3863⟩⟩,⟨⟨Z787,Z5239,Z787,Z787⟩,⟨(R (R Z1923 u103 103) u117 117),Z5627,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6310 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4276 u90 90),Z7056,(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,Z7631,(R u65 Z68 65)⟩,⟨Z1088,(R Z5365 u90 90),Z1088,Z1088⟩,⟨Z2212,Z5791,Z2212,Z2212⟩,⟨Z3375,(R (R Z6542 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5445,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2396,Z5980,Z2396,Z2396⟩,⟨Z3707,Z6745,Z3707,Z3707⟩⟩,⟨⟨(R Z650 u93 93),Z5019,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1753,(R (R Z5558 u93 93) u127 127),Z1753,Z1753⟩,⟨(R u52 Z2671 52),Z6154,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨(R Z4060 u90 90),Z6850,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1963 104),(R (R Z5649 u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2962 121),Z6358,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4302 u90 90),(R Z7202 u75 75),(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4546,(R Z7745 u28 28),Z194⟩,⟨(R u7 Z1141 7),(R Z5388 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z5809,Z2253,Z2253⟩,⟨Z3441,Z6592,Z3441,Z3441⟩⟩,⟨⟨Z440,Z4930,Z440,Z440⟩,⟨Z1566,(R Z5487 u127 127),Z1566,Z1566⟩,⟨(R (R Z2452 u103 103) u127 127),Z6016,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3752,Z6767,Z3752,Z3752⟩⟩,⟨⟨Z693,(R (R Z5194 u90 90) u93 93),Z693,Z693⟩,⟨Z1789,(R Z5578 u93 93),Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6202 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4116,(R Z6884 u75 75),Z4116,Z4116⟩⟩,⟨⟨(R u20 Z875 20),(R Z5303 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z2071 104),Z5682,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3034 57),Z6400,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4356 u117 117),(R Z7300 u99 99),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4392 u93 93),(R (R Z7524 u28 28) u99 99),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R (R Z5333 u90 90) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),(R Z6456 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z293,(R Z4620 u127 127),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5411 u90 90) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2283 76),(R Z5847 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3568,Z6662,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z587 76),(R Z4966 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5517 u93 93) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6064 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,Z6800,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z740 71),(R Z5227 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1874,Z5608,Z1874,Z1874⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6264,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4256 u90 90),Z6934,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R Z7594 u28 28),(R u1 Z40 1)⟩,⟨Z1044,(R Z5349 u90 90),Z1044,Z1044⟩,⟨Z2185,Z5771,Z2185,Z2185⟩,⟨Z3326,(R Z6506 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z324 71),Z4682,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1391 u75 75),(R (R Z5427 u93 93) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2346,Z5956,Z2346,Z2346⟩,⟨Z3647,Z6725,Z3647,Z3647⟩⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨Z1726,(R Z5544 u93 93),Z1726,Z1726⟩,⟨Z2632,Z6114,Z2632,Z2632⟩,⟨Z3875,(R Z6829 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u76 Z795 76),(R Z5246 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5631 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6320,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4283 u90 90),Z7096,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4486,(R Z7705 u99 99),Z88⟩,⟨Z1114,(R Z5375 u90 90),Z1114,Z1114⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z5795 u127 127),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3385,(R Z6554 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4720 u117 117) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5463 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2407,Z5988,Z2407,Z2407⟩,⟨Z3713,(R Z6752 u75 75),Z3713,Z3713⟩⟩,⟨⟨Z654,(R Z5032 u117 117),Z654,Z654⟩,⟨Z1758,(R Z5564 u93 93),Z1758,Z1758⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6174 u75 75),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z4074,(R Z6856 u99 99),Z4074,Z4074⟩⟩,⟨⟨(R u65 Z843 65),Z5277,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6366,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4307 u90 90),(R Z7223 u75 75),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R Z7756 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5395 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u12 12),(R Z5816 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3469,Z6608,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z467 76),(R Z4937 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1579,(R Z5498 u127 127),Z1579,Z1579⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6028,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3758,Z6773,Z3758,Z3758⟩⟩,⟨⟨(R Z702 u94 94),(R Z5199 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1820,(R (R Z5582 u93 93) u117 117),Z1820,Z1820⟩,⟨(R u126 Z2812 126),(R Z6212 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4199 u93 93),Z6888,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z909,(R (R Z5309 u117 117) u127 127),Z909,Z909⟩,⟨(R u104 Z2075 104),(R Z5692 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z3058 121),(R Z6410 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4364,(R Z7325 u99 99),Z4364,Z4364⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33549 ok33549)
