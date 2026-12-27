import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580441292858) (lf 972886382974910512) (lf 90117)) (node (lf 101166882275464) (lf 8265096193911231774748) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 8412697192288196706376) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7674512144379207122956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 1026943869403299936) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 7822338316140471222316) (lf 11879702701) (lf 11879702701)) (node (lf 118761551708308) (lf 9371954915616207143002) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195139) (lf 720660612706942996) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 900822184887795736) (lf 10403094675) (lf 10403094675)) (node (lf 532528) (lf 1117004865827602486) (lf 532528) (lf 532528)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927)) (node (lf 3162443) (lf 855785094336987158) (lf 3162443) (lf 3162443))) (node (node (lf 88521223348365) (lf 1117019159478976536) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912455614661) (lf 9371972912422530613306) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 972870987127537672) (lf 66527500755045) (lf 66527500755045)) (node (lf 837755301658050588) (lf 909831589071503422) (lf 837755301658050588) (lf 837755301658050588)))) (node (node (node (lf 1335431) (lf 116557561364544) (lf 107764488405060) (lf 1335431)) (node (lf 8633913991695816810634) (lf 9150593952646429409308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 9371972920119112007752) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 693631315408535564) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1117019160485757030) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266595197074) (lf 8486511174787770613804) (lf 102266595197074) (lf 102266595197074)) (node (lf 16577716375) (lf 9150666047623862812768) (lf 16577716375) (lf 16577716375)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))) (node (node (lf 5704458261) (lf 126450682822680) (lf 5704458261) (lf 5704458261)) (node (lf 46734412161093) (lf 1144034160575987766) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 7010456377123196321800) (lf 123709957996704) (lf 123709957996704)) (node (lf 3228009) (lf 882793498230161434) (lf 3228009) (lf 3228009))) (node (node (lf 15033704592) (lf 8633850931400998748188) (lf 15033704592) (lf 15033704592)) (node (lf 50032947060803) (lf 954875276826345536) (lf 50032947060803) (lf 50032947060803)) (node (lf 60480320978986) (lf 936849886690279432) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116978478823964700) (lf 130856380530798) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630618117) (lf 139646432968715) (lf 891817186803892286) (lf 4630618117)) (node (lf 11879686285) (lf 918828887084285996) (lf 11879686285) (lf 11879686285)) (node (lf 123709085556881) (lf 9150593979034708475980) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 8191120057635816423436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 981870486713761816) (lf 1187975) (lf 1187975)) (node (lf 32438948806682) (lf 981886979388424246) (lf 32438948806682) (lf 32438948806682)) (node (lf 136903762026697) (lf 9372063014101892137072) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 936849887495585812) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907571875973) (lf 1080992560946430006) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 936836692550746120) (lf 1876069) (lf 1876069)) (node (lf 85770966892568) (lf 7674728324857902694426) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 3020202019) (lf 837755296893321244) (lf 3020202019) (lf 3020202019)) (node (lf 8634004080183119200394) (lf 1008926169741606976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 972885280778911752) (lf 69826572574767) (lf 69826572574767)) (node (lf 1080958477897957420) (lf 118759605174308) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 972891882009526342) (lf 319495)) (node (lf 12819243183) (lf 954857684640202796) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 9371954912317672259668) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 7674737324360576057356) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1116987273641295896) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244535) (lf 918844280247222326) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 630578721601978376) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 1053962166686400536) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503794375) (lf 8855337977568157040698) (lf 15503794375) (lf 15503794375)) (node (lf 61029808136231) (lf 7010510420318724866056) (lf 61029808136231) (lf 61029808136231)) (node (lf 123154631229464) (lf 118758397181990) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 15503515811) (lf 8043681221830785957916) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1080992560946430016) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 936823496263729160) (lf 140203907735727) (lf 140203907735727)) (node (lf 125353654517814) (lf 972886382303821862) (lf 125353654517814) (lf 125353654517814))))) (node (node (node (node (lf 155659) (lf 1035930178205564986) (lf 972891880533131312) (lf 155659)) (node (lf 58827831894059) (lf 8855392004271011168284) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 9150566955237920948296) (lf 16040730831) (lf 16040730831)) (node (lf 62129789599792) (lf 8781316788803793485836) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 8043735273822407524396) (lf 16174686381) (lf 16174686381)) (node (lf 14967054547) (lf 9371972930014716657754) (lf 14967054547) (lf 14967054547)) (node (lf 3293443) (lf 747685509006147604) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 1026922976333217816) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 1026937269984591926) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 7453160220494521352200) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 118759605059606) (lf 3342667) (lf 3342667))) (node (node (lf 720662262378037388) (lf 1117024657037197336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502125705) (lf 9150666026733141884986) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755017) (lf 828759097586614280) (lf 66527500755017) (lf 66527500755017)) (node (lf 954848891969896476) (lf 891820489096872004) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597579) (lf 123151745286155) (lf 118760813297738) (lf 1597579)) (node (lf 26941055131685) (lf 8855464061865049227292) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 9371981927318366765128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 855771899526365196) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 1117021359777448042) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 294932) (lf 8486529189186280128556) (lf 294932) (lf 294932)) (node (lf 1108007568621060246) (lf 9150621013826612281444) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162383) (lf 7674584206371291693076) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 918844280247222296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412128261) (lf 1080987063388209206) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181475939) (lf 7674539163777948139528) (lf 7181475939) (lf 7181475939)) (node (lf 3244399) (lf 87971265839130) (lf 3244399) (lf 3244399))) (node (node (lf 2886000675) (lf 85766202376220) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1035940071326974016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 1071957875511640072) (lf 131407411765419) (lf 131407411765419)) (node (lf 837764092583575563) (lf 7305658340891777351716) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 10000343173) (lf 954873081494143048) (lf 118760007335998) (lf 10000343173)) (node (lf 3288719403) (lf 1026915279751790636) (lf 3288719403) (lf 3288719403)) (node (lf 132505178546321) (lf 9150666036628746534988) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114783975) (lf 7674638245168773726220) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 1053928081825431576) (lf 1695883) (lf 1695883)) (node (lf 12550824107) (lf 1080966172666970166) (lf 12550824107) (lf 12550824107)) (node (lf 52232909905995) (lf 720652915320127496) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326235) (lf 7453367392674450538516) (lf 3326235) (lf 3326235))) (node (node (lf 13745439023113) (lf 1117004865827602456) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 900822184887844922) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531914428452) (lf 6125057697579801018376) (lf 55531914428452) (lf 55531914428452)) (node (lf 9060139032) (lf 972891879056736282) (lf 9060139032) (lf 9060139032))) (node (node (lf 15369281699) (lf 8264979100320919928860) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 1080983764853276736) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7453376393276635529224) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 102258474139659) (lf 891802893152731172) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 1368199) (lf 981901276328181844) (lf 118760544206918) (lf 1368199)) (node (lf 16040452267) (lf 1035922479140831276) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 9371972926716181774420) (lf 1728659) (lf 1728659)) (node (lf 69826907979838) (lf 909804097522712588) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10805715081) (lf 109955995058200) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956079) (lf 1026930672914726966) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 6124985639985762959368) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 720660612841160726) (lf 3211569) (lf 3211569))) (node (node (lf 981886983751221386) (lf 1026943867054456856) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1646665) (lf 8265096210403906191418) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 7674593206973476683784) (lf 127008828350631) (lf 127008828350631)) (node (lf 126453166161944) (lf 891809493980594224) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 12416508069) (lf 8633977032190565351452) (lf 12416508069) (lf 12416508069)) (node (lf 112713499443340) (lf 1144050653250650176) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485231) (lf 5534689831825006821388) (lf 140203773485231) (lf 140203773485231)) (node (lf 131948911968267) (lf 118758396723238) (lf 131948911968267) (lf 131948911968267))))) (node (node (node (node (lf 548899) (lf 1116994971498381370) (lf 882809992917844030) (lf 548899)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 8634085142770878251080) (lf 14966972615) (lf 14966972615)) (node (lf 16175186096) (lf 6272586616372495335436) (lf 16175186096) (lf 16175186096))) (node (node (lf 42333143932933) (lf 1035953267949748324) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 8634031084182186917932) (lf 1466419) (lf 1466419)) (node (lf 16577716441) (lf 9372063002007264231514) (lf 16577716441) (lf 16577716441)) (node (lf 3178761) (lf 855771900063236116) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 1116994970222805016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 1117009263874179126) (lf 13624729795) (lf 13624729795)) (node (lf 6510329936) (lf 675614717875765256) (lf 6510329936) (lf 6510329936)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 774704902110019612) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013001) (lf 981894675969933376) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 7674638242969750470664) (lf 66528037642313) (lf 66528037642313)) (node (lf 1008892087766876188) (lf 107762877792324) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161984) (lf 122060287705182) (lf 7158066364012550996100)) (node (lf 26391299309604) (lf 8855473069064303984668) (lf 26391299309604) (lf 26391299309604)) (node (lf 123709085573325) (lf 9150666034429723279432) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 118757994364940) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1144050653854679160) (lf 647185) (lf 647185)) (node (lf 531458844581576742) (lf 9150620983040286703660) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101272277) (lf 9371999957110039068772) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 972868788909555732) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 1026930672914726936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747289283) (lf 1053967664244621366) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 747685508200841224) (lf 15369789635) (lf 15369789635)) (node (lf 3342703) (lf 972874286870429722) (lf 3342703) (lf 3342703))) (node (node (lf 15235063971) (lf 981870486713974812) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 981901273039798336) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857655943338) (lf 7674701293364533772296) (lf 130857655943338) (lf 130857655943338)) (node (lf 918828887084204043) (lf 765702103586127908) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 11074117765) (lf 1026930675532202056) (lf 891820485338775620) (lf 11074117765)) (node (lf 3154468903) (lf 1116987273641377836) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 8855419056655101018196) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121139304) (lf 855785093665898508) (lf 8121139304) (lf 8121139304))) (node (node (lf 927837190414745734) (lf 94561624227864) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015911211163) (lf 116553870213174) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083866) (lf 6493884492663606050824) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 972886381095862292) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 1026937269984591896) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1026922976333267002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781412) (lf 7010501413119470108680) (lf 15369781412) (lf 15369781412)) (node (lf 9328656408) (lf 1071975468905644058) (lf 9328656408) (lf 9328656408))) (node (node (lf 1026915284114751620) (lf 9371783744745506291740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1080987063388209216) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 891787499989942280) (lf 132507192090855) (lf 132507192090855)) (node (lf 109955995058183) (lf 909828290939273254) (lf 109955995058183) (lf 109955995058183)))) (node (node (node (lf 9740205138888510980100) (lf 1117009264881107028) (lf 936859780147445834) (lf 9740205138888510980100)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 5704925252) (lf 9150666041026793046100) (lf 5704925252) (lf 5704925252)) (node (lf 140203773386943) (lf 8781587004781436207116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14027071633) (lf 123151745204248) (lf 14027071633) (lf 14027071633)) (node (lf 140200551866543) (lf 1117002666804314166) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932668928030) (lf 972858892499451912) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3350935) (lf 747685509140365334) (lf 3350935) (lf 3350935))) (node (node (lf 1946370060) (lf 1117015860944044056) (lf 1946370060) (lf 1946370060)) (node (lf 57729796874311) (lf 8634058113476532584506) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 8781397851398063046664) (lf 135805189808295) (lf 135805189808295)) (node (lf 136348770959384) (lf 107764488863812) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 12416508041) (lf 8265060165114212745244) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 8043735289215570313288) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 6124985642184786214924) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 139646432886795) (lf 792726999885283370) (lf 139646432886795) (lf 139646432886795))))) (node (node (node (node (lf 1204357) (lf 109960491499584) (lf 104465953521726) (lf 1204357)) (node (lf 129205167055019) (lf 9371927859933582409756) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412365) (lf 8486529204579442917448) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 1144039658134208523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 417811) (lf 8412697176895033917484) (lf 417811) (lf 417811)) (node (lf 16577667223) (lf 9150621011627589025888) (lf 16577667223) (lf 16577667223)) (node (lf 3293449) (lf 936836693356052500) (lf 3293449) (lf 3293449))) (node (node (lf 5704425491) (lf 116553870213144) (lf 5704425491) (lf 5704425491)) (node (lf 15235375299) (lf 1035947767908483126) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 6125012661583527231496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 936831192845123606) (lf 3318163) (lf 3318163))) (node (node (lf 10805805200) (lf 8043555121041219354652) (lf 10805805200) (lf 10805805200)) (node (lf 972891882211819656) (lf 1053952271081603136) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13282196226605860028488) (lf 855785093397463048) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035913683047514123) (lf 108862389420102) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 2483101701) (lf 131950724382784) (lf 7305793463174249873470) (lf 2483101701)) (node (lf 97318390292645) (lf 9371999917527620468764) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 8634031101774372962380) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 7453223273088327909388) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 837755296490422296) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 9150666019036560490540) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 9150666050922397696102) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 7674638249566820237332) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747780) (lf 1117002666804314136) (lf 116558702747780) (lf 116558702747780)) (node (lf 125907840344261) (lf 1053968763756265526) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 855771899257929736) (lf 15504007331) (lf 15504007331)) (node (lf 9059893259) (lf 7305766421785276301338) (lf 9059893259) (lf 9059893259))) (node (node (lf 12013887651) (lf 1053928081825644572) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 1053958868151468096) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 8781505937789120135176) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026915279751708683) (lf 792723701350400036) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 13221798021) (lf 1080973871060746312) (lf 936856481612562500) (lf 13221798021)) (node (lf 7449468967) (lf 8264979109117012951084) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 7453340366678639755276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 954857684640038936) (lf 5435957261) (lf 5435957261)) (node (lf 1532061) (lf 126450682822710) (lf 1532061) (lf 1532061)) (node (lf 122610245001371) (lf 7453115184498247565320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 972888580119150612) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 7822320309438543102010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 8781388844198808289288) (lf 1892455) (lf 1892455)) (node (lf 116557292929048) (lf 118758262964260) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 10846928735012479320070) (lf 1008892084880932892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43985633050636) (lf 1117018059967332416) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203907735783) (lf 8191264170624869285896) (lf 140203907735783) (lf 140203907735783)) (node (lf 116553870131207) (lf 972881984257245222) (lf 116553870131207) (lf 116553870131207)))) (node (node (node (lf 1138699) (lf 1053962168901124186) (lf 999913473465630800) (lf 1138699)) (node (lf 62125695672337) (lf 8486403088396713525292) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 8486511200076538052698) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203706269886) (lf 720658413683654676) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1812111379) (lf 131948911968280) (lf 1812111379) (lf 1812111379)) (node (lf 17047216302) (lf 1026932871938015286) (lf 17047216302) (lf 17047216302)) (node (lf 140202833862875) (lf 720658412878348296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227975) (lf 891800697216483350) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 1080989262411497496) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 9150593969139103825978) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 7231889363602151653384) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 774704900767711243) (lf 14497022112) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 12416589961) (lf 8855355975473992138780) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 8855392028460266979400) (lf 6375989323) (lf 6375989323)) (node (lf 9372022478413690945710) (lf 7010429357724455305228) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 900822189384204346) (lf 7674737340853250474026) (lf 900822189384204346) (lf 900822189384204346)))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 891809490222497840) (lf 155653)) (node (lf 101166882259080) (lf 8412670146501176623132) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027448523) (lf 8486484168583169130568) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 972858892767887372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 132503030849709) (lf 8043699245025388494892) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 8486529214475047567450) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 7674539170375017906196) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 954865381221548056) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1144026463994478646) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 7010438362724686807048) (lf 17114587355) (lf 17114587355)) (node (lf 3195211) (lf 891813891356016662) (lf 3195211) (lf 3195211))) (node (node (lf 10805813397) (lf 1144040757645852696) (lf 10805813397) (lf 10805813397)) (node (lf 119310502125765) (lf 9150620990736868098106) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 8191120055436793167880) (lf 57731273498697) (lf 57731273498697)) (node (lf 837755301926486044) (lf 118760007794750) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1597575) (lf 119855827861568) (lf 936857586492899398) (lf 1597575)) (node (lf 8633913990596238000266) (lf 9371954881531346681884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395921) (lf 8634112164368642523208) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 8781343810401557757964) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 1117019160754192486) (lf 112710479093893) (lf 112710479093893)) (node (lf 409636) (lf 8634085127377715462188) (lf 409636) (lf 409636)) (node (lf 16577519767) (lf 9372026976508780085344) (lf 16577519767) (lf 16577519767)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 1946329093) (lf 128649974513688) (lf 1946329093) (lf 1946329093)) (node (lf 55530505183301) (lf 1026943867054456886) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709555343520) (lf 7231817306008113594376) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309929) (lf 891800697484918810) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 981896874993221696) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830449360938) (lf 118759604944904) (lf 58830449360938) (lf 58830449360938)) (node (lf 1144000076588236828) (lf 122056528953438) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 2483200005) (lf 139647305891904) (lf 8781560010671462629438) (lf 2483200005)) (node (lf 11611185293) (lf 954857684640120876) (lf 11611185293) (lf 11611185293)) (node (lf 132505178579089) (lf 9371981929517390020684) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114800375) (lf 765688909446594572) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 1008892084880637976) (lf 1433745) (lf 1433745)) (node (lf 12819325107) (lf 1008908577555300406) (lf 12819325107) (lf 12819325107)) (node (lf 136904298930377) (lf 5460866824533992112136) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 118759605043220) (lf 3244315) (lf 3244315))) (node (node (lf 10256524826167014998022) (lf 1035940071326973976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377247941) (lf 1117021358502264886) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 118757994332168) (lf 57731139018789) (lf 57731139018789)) (node (lf 85771235328024) (lf 882790196339834906) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 6778363941) (lf 7379535384781250838556) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478226456714) (lf 1026940568519524416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 8191237149027105013768) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116987274648551468) (lf 101166076461092) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 581639) (lf 1026932874555457612) (lf 8191291226307494019142) (lf 581639)) (node (lf 16040468655) (lf 981879282807078956) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 972886380558991372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715085) (lf 1144008871808172056) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244511) (lf 954873077803057206) (lf 35738356244511) (lf 35738356244511)) (node (lf 120410617757850) (lf 8781280757807751200776) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 118757188763668) (lf 3260715) (lf 3260715))) (node (node (lf 837755303000948874) (lf 1080983764853276696) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15503777987) (lf 9150485882748046737466) (lf 15503777987) (lf 15503777987)) (node (lf 65427854647335) (lf 7231871349203642138632) (lf 65427854647335) (lf 65427854647335)) (node (lf 125353386082328) (lf 91270203375654) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 15503581351) (lf 8265042150715703230492) (lf 15503581351) (lf 15503581351)) (node (lf 114362968260804) (lf 1117021358502264896) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773485287) (lf 999917873659625480) (lf 140203773485287) (lf 140203773485287)) (node (lf 126452897726518) (lf 8191246172719034187814) (lf 126452897726518) (lf 126452897726518))))) (node (node (node (node (lf 286731) (lf 1080966172666970123) (lf 118759067811888) (lf 286731)) (node (lf 58827831861283) (lf 9150539909450900865052) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 9371927884122838220872) (lf 13893198023) (lf 13893198023)) (node (lf 62129386946608) (lf 972859992279531532) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1155085) (lf 1144037459715145824) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 8265096202707324796972) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564352199) (lf 8855473103149164445786) (lf 14564352199) (lf 14564352199)) (node (lf 3318163) (lf 765699907515662356) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1035930175722176536) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1035944469373550646) (lf 13624713411) (lf 13624713411)) (node (lf 6510329936) (lf 7674521149379438624776) (lf 6510329936) (lf 6510329936)) (node (lf 3178833) (lf 101165136936982) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 1144046255204073496) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013061) (lf 9372062984415078187066) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642341) (lf 7010555456314998652936) (lf 66528037642341) (lf 66528037642341)) (node (lf 954848892238331932) (lf 909834887606386756) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1335443) (lf 125353386082368) (lf 111063023288394) (lf 1335443)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 8855491107652069310536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 882793497290637324) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 1117024658043895920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 8855464070661142249516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004269683425430) (lf 9371981942711529554020) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211535) (lf 738671709728833556) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 954873077803057176) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681079912863791333380) (lf 1117015860944044086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 972862191034384392) (lf 7181492323) (lf 7181492323)) (node (lf 3260783) (lf 7010510430214329516058) (lf 3260783) (lf 3260783))) (node (node (lf 11208532131) (lf 900805692213346332) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1080976068271767616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207851638955) (lf 7231979435594699227144) (lf 129207851638955) (lf 129207851638955)) (node (lf 837764098019508268) (lf 747687705076613156) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 11074084997) (lf 981894678989979720) (lf 1071975471321563198) (lf 11074084997)) (node (lf 3288719399) (lf 1035922479140749356) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 9372026965513663807564) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089207) (lf 972874285930905612) (lf 2089207) (lf 2089207))) (node (node (lf 1433735) (lf 1080949679992307736) (lf 1433735) (lf 1433735)) (node (lf 12550824091) (lf 1116994970222805046) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 1677901844) (lf 1144026463994478616) (lf 1677901844) (lf 1677901844)) (node (lf 8412670172896167502018) (lf 954865381221597242) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57181383196708) (lf 6272631650169745866760) (lf 57181383196708) (lf 57181383196708)) (node (lf 9328574488) (lf 8191291202118238208026) (lf 9328574488) (lf 9328574488))) (node (node (lf 125905692565667) (lf 8486340029205837201436) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1117012562409111616) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 7674737322161552801800) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 102263909990454) (lf 936838889426518052) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 1630343) (lf 1026937272601968724) (lf 999907975907491910) (lf 1630343)) (node (lf 12819226791) (lf 1080958476085624876) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 69826371108926) (lf 8781559983183671934988) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 11879456905) (lf 112155286749208) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956063) (lf 1035937872303685686) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 7305577260705321746440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 1035951066443415576) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 8855392020763685584954) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 972868788104249352) (lf 135805726941383) (lf 135805726941383)) (node (lf 128652189450264) (lf 118759068270640) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 11208532105) (lf 8855337961075482624028) (lf 11208532105) (lf 11208532105)) (node (lf 114362968211596) (lf 7822338331533634011208) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773452495) (lf 5682263784414951669772) (lf 140203773452495) (lf 140203773452495)) (node (lf 131950724382774) (lf 999890383721447462) (lf 131950724382774) (lf 131950724382774))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144016568389681163) (lf 891817192172601406) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 8634058096983858167836) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 8855446071655795523656) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 6493947545257412608012) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42334217805837) (lf 1080989264223535204) (lf 42334217805837) (lf 42334217805837)) (node (lf 450611) (lf 9150539918246993887276) (lf 450611) (lf 450611)) (node (lf 14967054487) (lf 8486529217773582450784) (lf 14967054487) (lf 14967054487)) (node (lf 3211529) (lf 882793497827508244) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 1144016568389681176) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 1144030862041055286) (lf 14161600707) (lf 14161600707)) (node (lf 794704) (lf 8781325793804024987656) (lf 794704) (lf 794704)) (node (lf 3211615) (lf 972886381230080022) (lf 3211615) (lf 3211615))) (node (node (lf 6375596055) (lf 7379472334386467536924) (lf 6375596055) (lf 6375596055)) (node (lf 972891882211819716) (lf 1008916274136809536) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196226605860044900) (lf 972874285662470152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1026906483658555403) (lf 936857584882286662) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1089541) (lf 128652189450304) (lf 14497022056) (lf 1089541)) (node (lf 26391299309580) (lf 9150620974244193681436) (lf 26391299309580) (lf 26391299309580)) (node (lf 132505178595533) (lf 9372026963314640552008) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 87970326315020) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385035) (lf 1144050654123114616) (lf 385035) (lf 385035)) (node (lf 531458844581576726) (lf 9371981911925203976236) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14564368585) (lf 9150666049822886068324) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 747678908983590932) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747794) (lf 1035937872303685656) (lf 116558702747794) (lf 116558702747794)) (node (lf 125907840311491) (lf 1080989262411497526) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 765699906710355976) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 8191147086930162090010) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 1008892084880850972) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 1008922871206674496) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 972881982243979272) (lf 129207784521898) (lf 129207784521898)) (node (lf 954857688331354156) (lf 828759099465662500) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 7674755369545411149892) (lf 13221601413)) (node (lf 4228243499) (lf 1144008871808253996) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906933904) (lf 9150566961834990714964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121139304) (lf 891813890684928012) (lf 8121139304) (lf 8121139304))) (node (node (lf 1187857) (lf 94562295316504) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 119852807749686) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154018330) (lf 828739306377019400) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211559) (lf 8191246162823429537812) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1035944469373550616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172895966150788) (lf 1035930175722225722) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 7305649318299359805448) (lf 125909249589412) (lf 125909249589412)) (node (lf 109960223064088) (lf 8781650062872800903194) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 1368103) (lf 900805692213428252) (lf 1368103) (lf 1368103)) (node (lf 43985633099844) (lf 1117015860944044096) (lf 43985633099844) (lf 43985633099844)) (node (lf 140203907735787) (lf 8781541966586139164680) (lf 140203907735787) (lf 140203907735787)) (node (lf 109960223064118) (lf 118759605190694) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 9731907717) (lf 1117009265149542484) (lf 1071975472126869578) (lf 9731907717)) (node (lf 35737416622125) (lf 8043681230626878980140) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704925204) (lf 9372026969911710318676) (lf 5704925204) (lf 5704925204)) (node (lf 140204243271902) (lf 118756651892748) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14027202705) (lf 125351036895256) (lf 14027202705) (lf 14027202705)) (node (lf 12819316910) (lf 1144024264971190326) (lf 12819316910) (lf 12819316910)) (node (lf 12913288357382577569822) (lf 8191020976244990836744) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342661) (lf 792721505414152214) (lf 3342661) (lf 3342661))) (node (node (lf 15944663597068) (lf 1144037459110920216) (lf 15944663597068) (lf 15944663597068)) (node (lf 44535120453641) (lf 8855419042361449857082) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 6494019600652427411464) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 139646432641031) (lf 108864000491590) (lf 139646432641031) (lf 139646432641031))) (node (node (lf 12416589989) (lf 8412634117704157593628) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 8265096218100487585864) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 102258876825611) (lf 118759605223466) (lf 102258876825611) (lf 102258876825611))))) (node (node (node (node (lf 1335429) (lf 112155286831115) (lf 891820490707484740) (lf 1335429)) (node (lf 129205167022243) (lf 8412724189696705167388) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412361) (lf 8634103157169387765832) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 7674539165976971395084) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 1053968765970890854) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 8486484153190006341676) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 9371981940512506298464) (lf 14967005383) (lf 14967005383)) (node (lf 3326217) (lf 118757994430484) (lf 3326217) (lf 3326217))) (node (node (lf 1946361877) (lf 119852807749656) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 1053962166686400566) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 6272586614173472079880) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342687) (lf 118757322981398) (lf 3342687) (lf 3342687))) (node (node (lf 123156108116112) (lf 8264916049926136627228) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 1080973869248479296) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227)) (node (lf 1035913685531148316) (lf 118760813101130) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 4630585349) (lf 136348502523968) (lf 882809987549134910) (lf 4630585349)) (node (lf 11611234469) (lf 9372062967922403770396) (lf 11611234469) (lf 11611234469)) (node (lf 123709085556937) (lf 9150539935839179931724) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 738667311682322444) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 85766202163224) (lf 647215) (lf 647215)) (node (lf 34088820293674) (lf 9372062976718496792620) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711885001) (lf 9372063008604333998182) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 972874286467776532) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 1144024264971190296) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 1080990361923141686) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442819) (lf 882793497022201864) (lf 15772442819) (lf 15772442819)) (node (lf 116557292929035) (lf 7453340374375221149722) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 15235113123) (lf 1080949679992520732) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 1080980466318344256) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 7305793433487435923464) (lf 69826572574827) (lf 69826572574827)) (node (lf 1026915282369413164) (lf 855785095276511268) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1105927) (lf 1117002667811340360) (lf 999906876395864132) (lf 1105927)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 8634085149367948017748) (lf 5704933443) (lf 5704933443)) (node (lf 16712122584) (lf 7674701295563557027852) (lf 16712122584) (lf 16712122584))) (node (node (lf 3288473609) (lf 981879282806915096) (lf 3288473609) (lf 3288473609)) (node (lf 1417373) (lf 128649974513718) (lf 1417373) (lf 1417373)) (node (lf 120410684874907) (lf 7674476113383164837896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 972891878654083092) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 1144030862041055256) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736542807803314182) (lf 8043681238323460374586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 6272640657369000624136) (lf 61029942616135) (lf 61029942616135)) (node (lf 116557561364504) (lf 882796797167697958) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 10847144907794593103878) (lf 1026906483658850332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1144039658134208576) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058063) (lf 909801898499457032) (lf 132507192058063) (lf 132507192058063)) (node (lf 125351036895239) (lf 855775195645329446) (lf 125351036895239) (lf 125351036895239)))) (node (node (node (lf 106507) (lf 1080983766665396314) (lf 122060287049822) (lf 106507)) (node (lf 11215908654132681342992) (lf 8855337969871575646252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 8634085152666482901082) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148553160883421374) (lf 7674521155976508391444) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1812127763) (lf 136347495350296) (lf 1812127763) (lf 1812127763)) (node (lf 139650796044462) (lf 1035940071326974006) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321423) (lf 6124994647185017716744) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 936836693490270230) (lf 3260743) (lf 3260743))) (node (node (lf 10805813403) (lf 1117018059967332376) (lf 10805813403) (lf 10805813403)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 7305676339897124077576) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 774704907143184412) (lf 122058140024926) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 101166882275492) (lf 9150503880653881835548) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 9150539933640156676168) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385)) (node (lf 954865381221548039) (lf 891806191687614506) (lf 954865381221548039) (lf 954865381221548039)))))) (node (node (node (node (node (lf 286725) (lf 1026922978950807610) (lf 8781541988576371720240) (lf 286725)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 8634058121173113978952) (lf 14027448519) (lf 14027448519)) (node (lf 62129789796432) (lf 8191020978444014092300) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1269899) (lf 1080987064931844192) (lf 1269899) (lf 1269899)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 117112082825364) (lf 8855464095949909688410) (lf 117112082825364) (lf 117112082825364)) (node (lf 3252619) (lf 972862191839690772) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 981886979388424216) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 981901273039798326) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 7231799291609604079624) (lf 17114587343) (lf 17114587343)) (node (lf 3260747) (lf 909828289865531414) (lf 3260747) (lf 3260747))) (node (node (lf 10805813389) (lf 1117021358502264856) (lf 10805813389) (lf 10805813389)) (node (lf 110514274869385) (lf 9371981919621785370682) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 765686710423339016) (lf 66528037642343) (lf 66528037642343)) (node (lf 85771235622940) (lf 999903581619077182) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1204363) (lf 119852807749643) (lf 118760544862278) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8486529180390187106332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 8855473093253559795784) (lf 62128917192777) (lf 62128917192777)) (node (lf 64877763379250) (lf 738678309214519308) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 6346382602072256233604) (lf 1144040758250029158) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 409620) (lf 9150593961442522431532) (lf 409620) (lf 409620)) (node (lf 1108007568621060294) (lf 9372063005305799114848) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453))) (node (node (lf 5704491029) (lf 136347495432216) (lf 5704491029) (lf 5704491029)) (node (lf 55531042054213) (lf 1035951066443415606) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 7305604282303086018568) (lf 1859683) (lf 1859683)) (node (lf 3342697) (lf 909815095994433562) (lf 3342697) (lf 3342697))) (node (node (lf 2617548835) (lf 9371720694350722990108) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1008918473160097856) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 999900281473581064) (lf 131407411962059) (lf 131407411962059)) (node (lf 94561624227851) (lf 130852622024808) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 4630683653) (lf 918844284475113544) (lf 972891881472655422) (lf 4630683653)) (node (lf 792728653582860428) (lf 981879282806997036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353737) (lf 9150639015030982262860) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 8781415867995595816972) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1026906483658555416) (lf 1695889) (lf 1695889)) (node (lf 12819325099) (lf 1026922976333217846) (lf 12819325099) (lf 12819325099)) (node (lf 1117015867454554312) (lf 5534653800828964536328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 7674701299961603538964) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856606773254) (lf 1053954470104891416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 1144046255204073526) (lf 117111747289221) (lf 117111747289221)) (node (lf 57181383442500) (lf 999887087334047752) (lf 57181383442500) (lf 57181383442500)) (node (lf 94567060045848) (lf 972886381498515482) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 6778298373) (lf 7822257242551085383708) (lf 6778298373) (lf 6778298373)) (node (lf 8634058123378647646346) (lf 1035947767908483136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 882780300735184904) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116987274916986924) (lf 882795693897973796) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1122439) (lf 1080976070084001868) (lf 936857581124190278) (lf 1122439)) (node (lf 11745452199) (lf 1008900880973955116) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 8634103163766457532500) (lf 1794259) (lf 1794259)) (node (lf 69826908110942) (lf 891789699013197836) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 11879456909) (lf 102258474139672) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 981894675969933366) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 5682263782215928414216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 1071975468502990868) (lf 3309867) (lf 3309867))) (node (node (lf 981870491076804746) (lf 1117012562409111576) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15503843527) (lf 9371846811632964010042) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599)) (node (lf 125353654517784) (lf 891806195445710890) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 1035923583015338118) (lf 8412616103305648078876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 1117024657037197376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 118756383457288) (lf 131407411994831) (lf 131407411994831)) (node (lf 126453166161974) (lf 891803992664358950) (lf 126453166161974) (lf 126453166161974))))) (node (node (node (node (lf 548875) (lf 1080966174479351866) (lf 1071975470382039088) (lf 548875)) (node (lf 90067113590792198824411146) (lf 9371900838335818137628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8412724213885960978504) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 720660612170072076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 24740957921293) (lf 1144037459110920203) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 8412670155297269645356) (lf 16174686353) (lf 16174686353)) (node (lf 14564352151) (lf 9150639022727563657306) (lf 14564352151) (lf 14564352151)) (node (lf 3326211) (lf 792721505279934484) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 1053944574500093976) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 1053958868151468086) (lf 14161584323) (lf 14161584323)) (node (lf 794718) (lf 972859992011096072) (lf 794718) (lf 794718)) (node (lf 3244369) (lf 972881983183503382) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 1144050653250650136) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 918844280247222336) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 7305703361494888349704) (lf 62129454227529) (lf 62129454227529)) (node (lf 981870489734168604) (lf 936856485370658884) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 1597587) (lf 125353654517824) (lf 118761215950928) (lf 1597587)) (node (lf 24741897609229) (lf 9371972895929856196636) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 9150639012831959007304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 891800696545394700) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 1117024658312331376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568620961942) (lf 8855491123045232099428) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244303) (lf 6494001592850987663380) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 981894675969933336) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853827) (lf 1144037459110920246) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 8191047997842755108872) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 972870988335497242) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 918820090991263772) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1117004865827602496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 7305766411889671651336) (lf 130857656139978) (lf 130857656139978)) (node (lf 94567328645164) (lf 7010528450110397169700) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 13221568645) (lf 981894679258415176) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 4228259887) (lf 1053936877918666796) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966728) (lf 9372062994310682837068) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023655) (lf 8191147079233580695564) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 1116978477548142616) (lf 1695879) (lf 1695879)) (node (lf 12550758555) (lf 1144016568389681206) (lf 12550758555) (lf 12550758555)) (node (lf 50033349713947) (lf 6124949611188743929864) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 972885281584218132) (lf 3227941) (lf 3227941))) (node (node (lf 1677885448) (lf 981901273039798296) (lf 1677885448) (lf 1677885448)) (node (lf 7822338331541218279556) (lf 981886979388473402) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 6493992579054663139336) (lf 125909316706469) (lf 125909316706469)) (node (lf 102263909990424) (lf 936833391868379162) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 15369347237) (lf 8855274910680699322396) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 1144034160575987776) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 972886380290555912) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 4295409675) (lf 8781442903887011250214) (lf 4295409675) (lf 4295409675)))) (node (node (node (lf 1122313) (lf 1035944471588290644) (lf 8781650087062056714310) (lf 1122313)) (node (lf 16040452263) (lf 1116987273641459756) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9371981933915436531796) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 972891878117212172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14026940553) (lf 116553870131224) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705591) (lf 1053952271081603126) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 7453151213295266594824) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 972862191973908502) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 1053965465221333016) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 9150539925943575281722) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351)) (node (lf 131950724382744) (lf 96767761514544) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 12416589991) (lf 9150485866255372320796) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 720657313635139596) (lf 140203773452463) (lf 140203773452463)) (node (lf 136348502523958) (lf 8781650069469870669862) (lf 136348502523958) (lf 136348502523958))))) (node (node (node (node (lf 1106053) (lf 1144016569262653498) (lf 909831590682116158) (lf 1106053)) (node (lf 129205167038635) (lf 8855419025868775440412) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 7010456379322219577356) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 80999653353768227677749252) (lf 1117018060974129252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 483379) (lf 9371900847131911159852) (lf 483379) (lf 483379)) (node (lf 16577667271) (lf 9150612004428334268512) (lf 16577667271) (lf 16577667271)) (node (lf 3227913) (lf 891800697082265620) (lf 3227913) (lf 3227913))) (node (node (lf 1677893651) (lf 109955995140120) (lf 1677893651) (lf 1677893651)) (node (lf 15235342531) (lf 1008926169741606966) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 720660611901636616) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244383) (lf 891795196571336726) (lf 3244383) (lf 3244383))) (node (node (lf 6375858207) (lf 7527046286976412385308) (lf 6375858207) (lf 6375858207)) (node (lf 936859236700815496) (lf 1026930672914726976) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 8191147077034557440008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1026906486276390940) (lf 118760544665670) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 872488965) (lf 131950455947328) (lf 130856380727406) (lf 872488965)) (node (lf 24741830492172) (lf 9371981903129110954012) (lf 24741830492172) (lf 24741830492172)) (node (lf 123709085573321) (lf 9372062992111659581512) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 1071944681640542220) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 774704900767711256) (lf 647179) (lf 647179)) (node (lf 2031801) (lf 9150638997438796218412) (lf 2031801) (lf 2031801)) (node (lf 16711885013) (lf 9372063007504822370404) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 6494019607249497178132) (lf 3195157) (lf 3195157))) (node (node (lf 116558232961156) (lf 1053952271081603096) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182403) (lf 1117018059967332406) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 792721504474628104) (lf 15772475619) (lf 15772475619)) (node (lf 3187075) (lf 118759605092378) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 1026906483658768412) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1026937269984591936) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 8191210127429340741640) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 981879282806915083) (lf 7010555471708161441828) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 11074183301) (lf 1035937874786959432) (lf 909834883848290372) (lf 11074183301)) (node (lf 7449468971) (lf 7379535393577343860780) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609772716176) (lf 9371927890719907987540) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 991350) (lf 118759604977676) (lf 991350) (lf 991350))) (node (node (lf 1140957193) (lf 900814488306286616) (lf 1140957193) (lf 1140957193)) (node (lf 855786745484361882) (lf 123151745286198) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 7010393326728413020168) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 891794097059708948) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1053958868151468056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172896167501956) (lf 1080966172667019322) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 7453223270889304653832) (lf 125909249589412) (lf 125909249589412)) (node (lf 109960491499544) (lf 101166076919844) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 56628540137507) (lf 954848888547180572) (lf 56628540137507) (lf 56628540137507)) (node (lf 43985633099788) (lf 1144037459110920256) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507192090831) (lf 7674755336560062316552) (lf 132507192090831) (lf 132507192090831)) (node (lf 109955995058187) (lf 101166210678822) (lf 109955995058187) (lf 109955995058187)))) (node (node (node (lf 13490069641) (lf 1026940570868416602) (lf 118761215295568) (lf 13490069641)) (node (lf 35737416605713) (lf 8265042159511796252716) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734747664404) (lf 9372062998708729348180) (lf 46734747664404) (lf 46734747664404)) (node (lf 140204243271870) (lf 999876090070286348) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 126450682740760) (lf 1204243) (lf 1204243)) (node (lf 17047216314) (lf 954875276826345526) (lf 17047216314) (lf 17047216314)) (node (lf 15101321435) (lf 666607518621007880) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 101165808402454) (lf 3162439) (lf 3162439))) (node (node (lf 1946320908) (lf 1035953265466703896) (lf 1946320908) (lf 1946320908)) (node (lf 57729259986953) (lf 9150566947541339553850) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 828755799051681800) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 139647037456408) (lf 111063023747146) (lf 139647037456408) (lf 139647037456408))) (node (node (lf 11879620745) (lf 8486421093999130017820) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 8412670170690432434248) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 6493920523659648335884) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 102263910039610) (lf 101166479114282) (lf 102263910039610) (lf 102263910039610))))) (node (node (node (node (lf 1597573) (lf 112159514787904) (lf 936856486981271620) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8634085118581622439964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 8855464086054305038408) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 972862191302819852) (lf 974899) (lf 974899))) (node (node (lf 112709673787525) (lf 1080990363466727526) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824099) (lf 8634058105779951190060) (lf 12550824099) (lf 12550824099)) (node (lf 16577716423) (lf 9150639026026098540640) (lf 16577716423) (lf 16577716423)) (node (lf 3178765) (lf 999887088139354132) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 123151745286168) (lf 46731190542357) (lf 46731190542357)) (node (lf 42336097181763) (lf 1080983764853276726) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709958062288) (lf 6493947543058389352456) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178857) (lf 765699907918315546) (lf 3178857) (lf 3178857))) (node (node (lf 15033704604) (lf 8412490002516081475612) (lf 15033704604) (lf 15033704604)) (node (lf 50033081294923) (lf 1117002666804314176) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 891813890416492552) (lf 61030076604459) (lf 61030076604459)) (node (lf 1053928081825431563) (lf 114359947558992) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1409392645) (lf 136348770959424) (lf 7674737351848366751806) (lf 1409392645)) (node (lf 11611234445) (lf 94562295398444) (lf 11611234445) (lf 11611234445)) (node (lf 132505178579145) (lf 9371900864724097204300) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800679) (lf 7010528436916257636364) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 900805692213133336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34088820293658) (lf 900822184887795766) (lf 34088820293658) (lf 34088820293658)) (node (lf 123709622493385) (lf 9150666053121420951658) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 792714905257377812) (lf 3277079) (lf 3277079))) (node (node (lf 30238247673875) (lf 954875276826345496) (lf 30238247673875) (lf 30238247673875)) (node (lf 125908377215173) (lf 1117019159478976566) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 891800696276959240) (lf 15772442787) (lf 15772442787)) (node (lf 131950724382727) (lf 972881983451938842) (lf 131950724382727) (lf 131950724382727))) (node (node (lf 8338730055520019054755) (lf 1116978477548355612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 1117009263874179136) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 7453367386077380771848) (lf 62129856929871) (lf 62129856929871)) (node (lf 1035922481624170540) (lf 882806693040783396) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 73735) (lf 1117002668079775816) (lf 972888583474593862) (lf 73735)) (node (lf 11879702699) (lf 900814488306450476) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 8855446078252865290324) (lf 1745107) (lf 1745107)) (node (lf 16712122552) (lf 972881982512414732) (lf 16712122552) (lf 16712122552))) (node (node (lf 5435957257) (lf 1008900880973791256) (lf 5435957257) (lf 5435957257)) (node (lf 12483657884) (lf 131948912050230) (lf 12483657884) (lf 12483657884)) (node (lf 122060489244874) (lf 972854494452875272) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162411) (lf 8191291198819703324692) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 1008926169741606936) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106405347334) (lf 8412616119798322495546) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 6494001586253917896712) (lf 61029942616103) (lf 61029942616103)) (node (lf 119855827861528) (lf 891803996422455334) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 10847144912193109417990) (lf 1116978477548437532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 1117019159478976576) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 972891877848776712) (lf 132507192058031) (lf 132507192058031)) (node (lf 125353386082358) (lf 7453376409769309945894) (lf 125353386082358) (lf 125353386082358)))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 130856380121192) (lf 221195)) (node (lf 11216124826914795126800) (lf 9150485875051465343020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 8855446081551400173658) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 972859992816402452) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 139646432886808) (lf 5570224147) (lf 5570224147)) (node (lf 4362584112) (lf 1053954470104891446) (lf 4362584112) (lf 4362584112)) (node (lf 17114603743) (lf 6272568599774962565128) (lf 17114603743) (lf 17114603743)) (node (lf 3293511) (lf 118757994446870) (lf 3293511) (lf 3293511))) (node (node (lf 10537361557) (lf 1144039658134208536) (lf 10537361557) (lf 10537361557)) (node (lf 57729796874249) (lf 8486529196882861523002) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 7453250292487068925960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85765531074571) (lf 12349341800) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 96768164659336) (lf 9371864809538799108124) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 9371900862525073948744) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 7305577262904345001996) (lf 62129856913489) (lf 62129856913489)) (node (lf 954865381221548043) (lf 8781505959779352690736) (lf 954865381221548043) (lf 954865381221548043)))))) (node (node (node (node (node (lf 548869) (lf 1035930175722176523) (lf 972888581998198832) (lf 548869)) (node (lf 58827831877675) (lf 8634031075386093895708) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 8855419050058031251528) (lf 14966989007) (lf 14966989007)) (node (lf 62129789796400) (lf 666609717644263436) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 118761551593620) (lf 9150612001129799385178) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260675) (lf 693635713455046676) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 1008908577555300376) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1008922871206674486) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479630) (lf 7305586267904576503816) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293515) (lf 936849887629803542) (lf 3293515) (lf 3293515))) (node (node (lf 10537312397) (lf 1144042956669141016) (lf 10537312397) (lf 10537312397)) (node (lf 119311039013063) (lf 9150639005135377612858) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129454243913) (lf 8781415865796572561416) (lf 62129454243913) (lf 62129454243913)) (node (lf 900805696709787676) (lf 104464342908990) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1335435) (lf 119856096297024) (lf 108864000032838) (lf 1335435)) (node (lf 1417261) (lf 8634103132980131954716) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 9150620998433449492552) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 765699906978791436) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 1144040758518464614) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3355738132) (lf 9371954890327439704108) (lf 3355738132) (lf 3355738132)) (node (lf 999917878626533526) (lf 8855473108646722584676) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3326221) (lf 7453223277486374420500) (lf 3326221) (lf 3326221))) (node (node (lf 5704425477) (lf 139646432968728) (lf 5704425477) (lf 5704425477)) (node (lf 55531042086981) (lf 1053965465221333046) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7453178234893030866952) (lf 6913040483) (lf 6913040483)) (node (lf 3162479) (lf 118757994479642) (lf 3162479) (lf 3162479))) (node (node (lf 2885984291) (lf 837755296490635292) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1026932871938015296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 101164197412872) (lf 131407411962027) (lf 131407411962027)) (node (lf 94567328563244) (lf 828753601907441700) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 9463472261) (lf 954873081225707592) (lf 936853183077679166) (lf 9463472261)) (node (lf 1433647) (lf 1008900880973873196) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 9371999943915899535436) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 7010555458514021908492) (lf 2040055) (lf 2040055))) (node (node (lf 1433739) (lf 1035913683047514136) (lf 1433739) (lf 1433739)) (node (lf 12819325083) (lf 1035930175722176566) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 972881983049285652) (lf 3293467) (lf 3293467))) (node (node (lf 10134634630) (lf 1080976068271767576) (lf 10134634630) (lf 10134634630)) (node (lf 125907840311429) (lf 1144050653250650166) (lf 125907840311429) (lf 125907840311429)) (node (lf 57181383442468) (lf 87970057879560) (lf 57181383442468) (lf 57181383442468)) (node (lf 94567328481304) (lf 972888580521803802) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 10773348923200854310916) (lf 8043618171436002656284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 1053962166686400576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567834670) (lf 8781532959386884407304) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 1144008871808172043) (lf 7674737337554715590692) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 999917877820375110) (lf 1237127)) (node (lf 12819226795) (lf 1026915279751872556) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 9150611997831264501844) (lf 1728707) (lf 1728707)) (node (lf 69826908110910) (lf 7674755338759085572108) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14026940557) (lf 4295409688) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956087) (lf 1008916274136809526) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 720657313366704136) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 999880488116797460) (lf 3178801) (lf 3178801))) (node (node (lf 981886983818403978) (lf 1144034160575987736) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8486430125394151096454) (lf 9150503897146556252218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567)) (node (lf 126452897726488) (lf 118758665617450) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 11879637157) (lf 8486403079600620503068) (lf 11879637157) (lf 11879637157)) (node (lf 114362968260748) (lf 1144046255204073536) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485263) (lf 999873891047030792) (lf 140203773485263) (lf 140203773485263)) (node (lf 131950455947318) (lf 8781559997477323096102) (lf 131950455947318) (lf 131950455947318))))) (node (node (node (node (lf 286739) (lf 1116994970222805003) (lf 1071953475720249392) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8265123215508996046876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 8486511190180933402696) (lf 16040714443) (lf 16040714443)) (node (lf 16175186128) (lf 6125012663782550487052) (lf 16175186128) (lf 16175186128))) (node (node (lf 42333143965709) (lf 1035953267681312868) (lf 42333143965709) (lf 42333143965709)) (node (lf 1080961229026328720) (lf 8486457131592242069548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967054535) (lf 9150666044325327929434) (lf 14967054535) (lf 14967054535)) (node (lf 3350935) (lf 101165808386068) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1080966172666970136) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 1080980466318344246) (lf 15235326147) (lf 15235326147)) (node (lf 6510329936) (lf 8191029983444245594120) (lf 6510329936) (lf 6510329936)) (node (lf 3293521) (lf 8191210135125922136086) (lf 3293521) (lf 3293521))) (node (node (lf 6375596059) (lf 774704901438930972) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 954873077803057216) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 7453277314084833198088) (lf 66527500738633) (lf 66527500738633)) (node (lf 981870490002604060) (lf 118760410447940) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1597603) (lf 126452897726528) (lf 114361558171728) (lf 1597603)) (node (lf 26941055082509) (lf 8634112140179386712092) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 9371999941716876279880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 909815095054909452) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1144046255204073483) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 9371972904725949218860) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568218308758) (lf 9150639028225121796196) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260687) (lf 7674593213570546450452) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 1008916274136809496) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571876035) (lf 1035953265466703926) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 693629116385280008) (lf 15772459235) (lf 15772459235)) (node (lf 3309935) (lf 7674638252865355120666) (lf 3309935) (lf 3309935))) (node (node (lf 12013838499) (lf 954848888547098652) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1144026463994478656) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139946) (lf 7453340364479616499720) (lf 130857656139946) (lf 130857656139946)) (node (lf 900814492802809900) (lf 7453250307880231714852) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 10000375941) (lf 1008916276754251848) (lf 972886384317087812) (lf 10000375941)) (node (lf 7449485359) (lf 1080958476085542956) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 8265123246295321624660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 792710507210866700) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1144000075715018776) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 109955995140150) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083914) (lf 6272523563778688778248) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309861) (lf 7674737328758622568468) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 1008922871206674456) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1008908577555349562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369781444) (lf 828752500516749320) (lf 15369781444) (lf 15369781444)) (node (lf 9060220952) (lf 8781587012478017601562) (lf 9060220952) (lf 9060220952))) (node (node (lf 15369281669) (lf 9150422815860589019164) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1026943867054456896) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 8191246156226359771144) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 9328656438) (lf 855785095410728998) (lf 9328656438) (lf 9328656438)))) (node (node (node (lf 9739988966106397196292) (lf 1080980468130512980) (lf 972891882277961802) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 1144008871808335916) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9150639019429028773972) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 8191291194421656813580) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879587985) (lf 119852807667736) (lf 11879587985) (lf 11879587985)) (node (lf 96114251522628260181950494) (lf 1080973869248479286) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 7674512142180183867400) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 8191048005539336503318) (lf 3277119) (lf 3277119))) (node (node (lf 1946370068) (lf 1080987063388209176) (lf 1946370068) (lf 1946370068)) (node (lf 40136939708425) (lf 9371900854828492554298) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 747672311913824264) (lf 131407143297191) (lf 131407143297191)) (node (lf 136348502523928) (lf 104465953980478) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 11879637129) (lf 9371846795140289593372) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 9371864833728054919240) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017742) (lf 6051198665889813790732) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 136348770959414) (lf 7010555475006696325162) (lf 136348770959414) (lf 136348770959414))))) (node (node (node (node (lf 1138821) (lf 109960223064128) (lf 118760007991358) (lf 1138821)) (node (lf 102816082649251) (lf 9150566931048665137180) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 9371954905720602493000) (lf 1712209) (lf 1712209)) (node (lf 16174940336) (lf 7305604284502109274124) (lf 16174940336) (lf 16174940336))) (node (node (lf 81000833945388945089052676) (lf 1117018061242564708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417827) (lf 8265123224305089069100) (lf 417827) (lf 417827)) (node (lf 14564253847) (lf 9371972933313251541088) (lf 14564253847) (lf 14564253847)) (node (lf 3260681) (lf 909815095591780372) (lf 3260681) (lf 3260681))) (node (node (lf 1946329107) (lf 112155286831128) (lf 1946329107) (lf 1946329107)) (node (lf 14161633475) (lf 1026940568519524406) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 6051225685288554807304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277151) (lf 972891878788300822) (lf 3277151) (lf 3277151))) (node (node (lf 123705863938193) (lf 7822194192156302082076) (lf 123705863938193) (lf 123705863938193)) (node (lf 972888033719779464) (lf 1035937872303685696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860044872) (lf 8781442887394336833544) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1035913685262712860) (lf 999907979665588294) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1409359877) (lf 131948912050187) (lf 122058139566174) (lf 1409359877)) (node (lf 26391299260428) (lf 9150638988642703196188) (lf 26391299260428) (lf 26391299260428)) (node (lf 132505178595529) (lf 8486457149184428113996) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523817079) (lf 7010501415318493364236) (lf 8523817079) (lf 8523817079))) (node (node (lf 385031) (lf 85765531074584) (lf 385031) (lf 385031)) (node (lf 1531963) (lf 9371999926323713490988) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 9150639029324633423974) (lf 15101272265) (lf 15101272265)) (node (lf 3162391) (lf 7674611227969055965204) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 1080973869248479256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747322053) (lf 1144039658134208566) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 101165808287752) (lf 15504007363) (lf 15504007363)) (node (lf 3219847) (lf 101165405372442) (lf 3219847) (lf 3219847))) (node (node (lf 15235080355) (lf 1035913683047727132) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1035944469373550656) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 855758702970912776) (lf 1957999) (lf 1957999)) (node (lf 981879286095626284) (lf 7453277329477995986980) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13221666949) (lf 1053952273028038728) (lf 8191291225207982391364) (lf 13221666949)) (node (lf 4228243495) (lf 8043618180232095678508) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 991336) (lf 101164465848332) (lf 991336) (lf 991336))) (node (node (lf 3288473613) (lf 918828887084204056) (lf 3288473613) (lf 3288473613)) (node (lf 1532077) (lf 125351036977206) (lf 1532077) (lf 1532077)) (node (lf 122610245066907) (lf 7305541231908302716936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7674755343157132083220) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 1080980466318344216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027628456416746422278) (lf 1116994970222854202) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369535652) (lf 8191093033839028895752) (lf 15369535652) (lf 15369535652)) (node (lf 112159514787864) (lf 891802896910827556) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 56628540203047) (lf 981870486714056732) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336164282380) (lf 1035953265466703936) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192090799) (lf 972888579313844232) (lf 132507192090799) (lf 132507192090799)) (node (lf 109960491499574) (lf 7305766428382346068006) (lf 109960491499574) (lf 109960491499574)))) (node (node (node (lf 900799099506311300) (lf 1026940571136852058) (lf 1071975472529522768) (lf 900799099506311300)) (node (lf 62126769446957) (lf 8412616112101741101100) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704810516) (lf 8412724223781565628506) (lf 5704810516) (lf 5704810516)) (node (lf 140204243140798) (lf 8781650055176219508748) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1543675923) (lf 128649974431768) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044462) (lf 1008918473160097846) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025195727) (lf 5682272789415183171592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 855771900197453846) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 1053967664244621336) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874309) (lf 8412724206189379584058) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 7010528434717234380808) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 139647305891864) (lf 114361558630480) (lf 139647305891864) (lf 139647305891864))) (node (node (lf 12416491657) (lf 8633995046589074866204) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 8486457146985404858440) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762097385646) (lf 828743704692031500) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 900822189115768890) (lf 7453340383171314171946) (lf 900822189115768890) (lf 900822189115768890))))) (node (node (node (node (lf 1204359) (lf 116557292929088) (lf 118760410644548) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 9150611991234194735176) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 1080990363735162982) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824083) (lf 9150566939844758159404) (lf 12550824083) (lf 12550824083)) (node (lf 14966907031) (lf 9371999954911015813216) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 87970863185940) (lf 3195149) (lf 3195149))) (node (node (lf 1677893637) (lf 125351036977176) (lf 1677893637) (lf 1677893637)) (node (lf 46734412128323) (lf 1117012562409111606) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709958062240) (lf 828747002958528520) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211625) (lf 855771900465889306) (lf 3211625) (lf 3211625))) (node (node (lf 123156108116112) (lf 8486276978811053899804) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829174317131) (lf 1144024264971190336) (lf 58829174317131) (lf 58829174317131)) (node (lf 60480320979018) (lf 909828288926007304) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080949681804935196) (lf 14496825448) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 2483134469) (lf 139647037456448) (lf 972886383914434622) (lf 2483134469)) (node (lf 97318390243469) (lf 900814488306368556) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 9150566957436944203852) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 954848888546885656) (lf 1187979) (lf 1187979)) (node (lf 34088820228122) (lf 954865381221548086) (lf 34088820228122) (lf 34088820228122)) (node (lf 136904298930389) (lf 9372063010803357253738) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 855785094202769428) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 1008918473160097816) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111478853765) (lf 1144040757645852726) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 909815094786473992) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 136348770959367) (lf 8191210137324945391642) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 1351717) (lf 1144000075715231772) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1144030862041055296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 7674728314962298044424) (lf 69826572574823) (lf 69826572574823)) (node (lf 1053936880133685292) (lf 891813892295540772) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 188423) (lf 1144024265575612488) (lf 8781560015069509140550) (lf 188423)) (node (lf 11879702695) (lf 918828887084367916) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9150593983432754987092) (lf 14698586323) (lf 14698586323)) (node (lf 16711876792) (lf 8191210129628363997196) (lf 16711876792) (lf 16711876792))) (node (node (lf 5436219409) (lf 1026915279751708696) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 136347495432246) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 8190984947447971807240) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 936830093333495828) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 1026940568519524376) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736546106338197510) (lf 8486403096093294919738) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 828753600028393480) (lf 57731273252903) (lf 57731273252903)) (node (lf 119856096296984) (lf 936839992696242214) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 88859811120685952352403462) (lf 7822320292945868685340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1144040757645852736) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 8191291192222633558024) (lf 140203907735759) (lf 140203907735759)) (node (lf 125351036895243) (lf 7674737338654227218470) (lf 125351036895243) (lf 125351036895243)))) (node (node (node (lf 352267) (lf 1144034160575987719) (lf 1071978764487688286) (lf 352267)) (node (lf 11216124835161333678096) (lf 9371846803936382615596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708356) (lf 9150593986731289870426) (lf 118761551708356) (lf 118761551708356)) (node (lf 3187075) (lf 675621314945531924) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 102258876825624) (lf 10134659219) (lf 10134659219)) (node (lf 532542) (lf 1080976068271767606) (lf 532542) (lf 532542)) (node (lf 140202833862863) (lf 6493929528659879837704) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342663) (lf 87970997403670) (lf 3342663) (lf 3342663))) (node (node (lf 10537361549) (lf 1080990361923141656) (lf 10537361549) (lf 10537361549)) (node (lf 468414498119122952) (lf 9150611983537613340730) (lf 468414498119122952) (lf 468414498119122952)) (node (lf 62129454243941) (lf 7674611221371986198536) (lf 62129454243941) (lf 62129454243941)) (node (lf 85771235541020) (lf 891817190561988670) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 101166211170440) (lf 8043735265026314502172) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 8265123239698251857992) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 7453151215494289850380) (lf 62129856913457) (lf 62129856913457)) (node (lf 981886982677020730) (lf 7674737344151785357360) (lf 981886982677020730) (lf 981886982677020730)))))))
set_option maxRecDepth 524288 in
private def p32690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6436746cb8e5a1c5a340c7370d011a3639b86ca80271a3400946898d12004a343c68700251a0e34180128d031a04009467d8cfa004a887c061221d44063229100a1cf021c87350e3810e438a872c08721c9436e02a90da8477021c11d43bf81120efa056c083015902a604180a8a12b01a484a43c181120f021e2c0890789079603481e4844b021c112421d810e087210fc087043d08860438220a12f021c84b4223810e088a1b3c06b06cd01de0328076814f020c05340a581060292055c08301554246042909082cb02140b24163810a058a8e1c6450cb542ce02690b2a10b01a484251c184de45828dfc6410c4946f6676816d19b14476033911ca37714ec018515581b645528dcc0e30106090c05251b7897642fa8dace2f02da3a5a8d9c51b08a546c628b819aa35f141c8d6c46509c53f462e986789e0b3f441568f048e131bc4384516b887a0f8a36cc01322d61b628a4c085235144261b891488dbf1b7c1085099810e426284fc04d213d02f605e86012211076e03081da8d5f1abc05e51ab81e6101406851a981e6469e20380d0a29f453c04c51a5850a03428d1c4450c2d46861839128a33f01fc342519d8dea1a428cdc6c10ded45ee183917aa26344c405e510f84a2443a8ccc6f70e071cdc3815193810e097406843c381120f0a354c05d017a1aa439a869100e20014889428b8516034237cc37d10891ab605e86a90d5a1cd439986910df2464c1ab43c781120f1a8cbc06904be03428cac43f0c2d46460c6807d2321464e0038070a2370ab488d519181f6463e1568684a31b00d404c46e18d2a1b828c5c0db07ee45e28c3c3ef00ba0c1c8c3518980ba461e1b98358a30b036c1fe855f22f1460e385842a8d671acc05e51818cc613ca8bfc66305dd45f605e86a90e6a1a44038517b8b3a0eb28bcc375229701748a551778d5202f2884d10904fd444e88981daa2eb0154097513d80ba00e4037511b80ba44f438c86d903b2003c002911aa27b017434c86bf227944c689881dc8ddf1cb43775123802602f489186808dcb1c64372517384c617e28b8c0cf08a51bfe37886fea29f453c05e46ab8d5602f2892c2b9017a44940a950a9817a10bc85486a8a2df098c307420d857208328b6c07f0419454e17282fc8d4b1b9438c86a492ab020c072823f22a51a2e34587109193232408d8121140d23264aa8125119145ae38c8688a2d3116423946b18d6202f28b3c2950549459621f8614a2c70a6c17682bca2c31024068515f882a141a4cfc0e1133d051e0338146a2bb0a5415146df817a448c36f46dd8e6a1b728adc51509551b5639986d48d2b1ccc34a515580c24552342c05f0d09456607886bb8a360682342c0bd0d5a1a1435d81448dd31b7c374827ca2af01248655155806e01ba34fc7370d3d442e885827ca2a7014405251518e6e1b7a898d1310da945060309140a29f1aa439a869ca25f035c117827c933f020c02380a48da3267c0e18a248d1f1bfc345c0bd0d1e1aca33fc6d10db219fc34586910dfa44ba8a6c6ad0179452e05e86a90d5a19fc34286910df244be8978070a29302f41ac86ad228f1ccc37c51458a0e12928a1c6d90e321bf28a0c1a903b544fe183835ea27b01bc0018140a2771a7c374c7370dd144e6044913788060342899d133017944d639986baa2671aec898c7330d591bb634586eca25f001c1ac46b78e6a1ada890c05f22411b1639686c4a25b0e041a75119a2321b42895c7350da11b0639b86c08deb1cd437a5129817a1ab434286f906ad449e05e91258d82448e39b86aa82cf02140b3512181f6447e05e86ad0d0a1aec0a1511d81fe051a35ec6bd0e5a1b5a88dc14100de1adc88cc7350d211ad639b86b4a223021c88850c18112430288bc68b0db14456294859ea2271b6405e868b0d6144461338220a21f06a40ec510d84f6442e05e91098dce1cd435451078c7a199a0b4c08502d1441631b8652a207176433a41b7866e11fa0dac1b5036e18ca880c4c10cb543fe1468610a1fb18e42c48650a1f705440b750f98c6e19a287bc0f1033d43d68618030a1e7116426850f18c7e19a2877c4170c1d43b63218674a1d7043c0868632a1d300ac016853ea1cf06ec134821ea1cb099c10e50e384ca087a22ac34307c5113622680c508a9438631f82e70561437e00c802d069908ee0d6823b0439437624f849b0221436e081812ea14f0c4485350d98112102c18883c6a1af03fc09750d59bba0dc46e650d384fa434636887350dcd433e062819aa19b01ac3268366a19701940748076a1931bec863c72d0d79431606480cd0061430e0d781b10c65129e32684a700d6102c1b350c1881a0f1a85fc6470cb542f603280f1072201da85dc0e9033142e6307861704c642de20a80d0a16b189c31684a8a16703a4032838f00ed42c6060819ea15f29b416b8b56a15b101c22950ab81de0a3a854c7350e15429e044840b077d12b62568629094d429625484a70c9a428a84ec08906164272851c40500d60e041848366a14314642038506a13f0194076838d00ed42761ed8403077d426e1d184cea13309a411050978366087284ac56f2109424e21a844701a142460878164a11f18ec32a508d88c2118c018508b8caa1874151508984ee182a843c29b05c20aea842c1b304ca0792841c2770461420620f84251881) (ReplayFast.packedGroup 6 0x6548a6531981ae332298bc2d102c54c5607780d0a627097411c9311835a0872987c04b00ed4c362c1854a984b163c2c58c24a61716142c4858118394be603392f8a61314a42a453078c5a15e2982c63b0ca14c0e1e683cb1bf54c0613b82fca5ff068497ec64725cd4bee293852b16614be603584aca5ef104c339519d81e2038c7004e7187e20dcc735d19d06b9399e7358e7107f6399a97ac48f062a19cc2b28366a5e7167437452f1891e15ca976c22b25d939ae1f78e6aa5df015409a52ed812a1a948b652e98ade079296ec62b25d2068406192dca5d7062c07d8152a5d30ad4973c4b90cb5486606a803524221464227816b24314b962ce85caa5c7021c13380d0a5c316bc86c52df821a0b3c0b4850305e94b7616182f2a5b704340b4511f80be447a96cc22b035245b296bc1a7045a45b2107c249034e08a410752d587fe156c1ac52d3813244ec13e52d18c0209fa1aac40b06a94b3e168826705e54b3625884b70699171607280a889df13bc2e28664a597149c2a341398202058a099c139003204ca964c5bb0ccd4b1e19c854ea58b117c23f52c384d208ea960c4b525614afe073845086ab0c441b3434b869600741aa52bd81ce02a295dc05307be4ae6185834ca56f196c3138550a56b0a4c15152b389d61432958c45f09014abe19383d6a55b187c23852ab88be1212954c2e5057d08ce03d807f04654a9e1a18484890711742414487867a121a952c29305ce0aca951c62d0aa2153c02c830d06994a860e48030a53f1174240529d8686155294dc52f0b594a661dc84dca52f14c42a752958a6600c2949c4eb09a54a4631b8654a51f099c17b528d88e64a2e30d8654a51318642a25287825a1212942c5330a6200c2941c45f09b94a060af927f88ca137a145c4fd0a410a0e141828aa4fb17842ef80d1032e112c290527b8bc2034293cc4b10a3d065e0cb80d0846709dc119527784de17ca93ac64b0ced201e10a85ae8f3349c43cc8806a4e714bc2a8527180fa01fc160526f8a0619da936c5d30c1d0b0614a82c0a4d706b410f5269810201fc932526780fa01ec0b8479980fa01ec16c81710f31499629485a2a4c7099c16882faa4c3192c33d525f80c21bf48a39117229a002c0ed525d81020fec393525b8106038c0684f3f80a6029a177c2b905dd3c3e1e183c706160faa777ceef03163c3a777ceef1dd6064c79f4eef832206340ca8eeea42303c49084f0f831e06347875259860e0dd492bc359233b46740384f8b9f16362c12d8d96a34f03c48d350c980be1ccc8648144a4ab00ec06d837b00e1494e29a85ac9f17093c1268db89c5f38bc1e88f8aa4a3041c0a3524f8a02493623284dca497041c0b152498bfa156c2e452478c9619d2922c633218600c429881d0828306441568140a487119427a84dca48304040bb81628dd308a40d386e8a47f18348fbc5f723ee17d28ddc53d237548f62b2856b0c6548ee29f8632a24b13f428e4313862a0c4c319511980fe094c89246df80fe094c15c86dea02b44640ed4f059e0a405291cd1c7069948de2028366a46b117423f52338bbe19ca918c6270cb939ae1fa8e6aa45f1a441f98726a45b0984179522b8a320682914c64b09fa19da913c5e70ce534fe69f922585b20662911c52f0a9d48862e985b0a43f1834147521d84a206a403f80610d621b948f2521b80ce034290cc3c9012d485e2938548a42b03bc0cc5213819e113a908c519033d483e15c818d02a5483613091a8a41717dc2fa92098a6a16ca903c4b308ba06da902c5d501a1480e37886daa40301641a651ff80ce47028fed1c706a147ee125855d0bfe172285bc26f216d47e629785b2a3ef14d42bc51f5852a0aea8e4c22b23911a1e0a190c70d0d47ce202844ea3e30c241a651ef805e0d3a8f6c00706ad434e125855d0bfe434c0ed51838e4e460a8f5c02b03a1477e8ef82f2a3d306840cc91e785b20bd417982b504de190c33985170cb547968e88210a3c7430c0e851e188260c241b351df84de19ca8eec64b0ce5476e0c580fb0285476613791d7882603428eac43d0c2d1ba612486e9041d474e338826f05f1474615b82f2a39f1a5403751cd81ce0f8405451cb86120d42370c6e100dd472604a86a5041d471e187830d0c6547160c28198a373192c27e8672a3571a4435b8142a32303c4227518da26a05128c5c6d7218e05128c4c051030a46e28c2c1850149450e0ee914306b1460607d8144a29f01ec8a7511380c2444a898c061226145ee040918aa2ef092c8c2467f80c619fa253c4a70951083603f820ca27f02048bd47378802460239ac25723211cce1fc913e8e6301ac8d5472f87e24622396c07b231901c602e807080df0174037415380fa054a0ecc06103b1026603d8098841f01fc107415580fa05520acc07d02b10d6e031835a86b3018c1ac409580f602521d4c08107510d5e031835686bf018c1af435d80c60d720abc07d02ad077e03081de83bb01840ee414580be05120a1c05f0285050602f8140874f02041d343ab81020eaa04bc07b012d026e03d809a842301fc10843ad81020eb2341c7330d051c8639987208d9b1ccc36647278e6a45da33ec7350cf91c9639a87268e031cd438046f18de21cc2391c6f10e491c6e378871a8e231bc438846f38de21bca38cc7190e5d1c5e38c87228d9f)) (q (ReplayFast.packedGroup 6 0x50bca19837b286f50dc7d18f94a86f502c0359413286b3e8c7c4543380d63e8c7cc542f86de0dd4a1794319f463e42a17c37528520da4a0594131f463e7aa14d429285b0dd4a15cfa31d3d504618383f7019a15649fa8507098e50441af542980d615ee7d18e948aef15ec3138576a84f40941ba9032a847508c1bd836f204d508e80d83752041505e006835e9e473c8c0b68e2ca78350541bc941706d2502c03594231f464f04a098f88a847508ca0a837d282e01ac033942702923c52a13d417282a0df40358ed4a84b01ac0338ef902923a52a11d41506fa502c32b876ea54f117495354218c9a4faaa0fc6370cc950761dc85aca837068469e468f8d1e0d7aa0cc1a527cd505e1b994159f465002a09c47d09894fd632493f4a82346641d3540f860e0e9a890c18b22414fe600f93f902c934566738cc9999205b468a540d8386152a009c0130dfe0d7aa05d0bf0e9212eca02850d109d501606081a12809502603580651b3a0dc46d3540780d60194a035405a80a5002a03ccf506e233aa92bc011000a495a688c06b00ce019468883711a0d5016035837d28070dcc7cc540180d601946a383711a794ffe09f813d22454ff634886f506ad4fde1b983711bcd4f0e0908476a78301ac1b98f9483af44f434881d70e4d4bb603580650731462e323906c8e93191c3a4865a9f2f033403580671f2e141a83fc0691ec141b6035806708ba12aa7cbc465095535160338d3900ca34da69cce8f02923bd23a4c7491a8a12ec7d184b500d6019c69c8f9702923be477f83750242211a7cbcd450e9212ec25a8fa31fd634e40358e951d3e0dd47cb4d399fd63e8c0328ce71f46032c035806900ce01940108d311a8e34f467c855f01ee4f0416d82d9043a0bdc6998d3904a206a40c882ad1fdb462c0ef4feb803e005409a4fe382923c1a7d1c0c103411dd63ba8feb1fc6156c7f647758eea41ac2ae906c8eeb157c2b0907e8e9335143ba874f0e923e3617390f09a8b3e34060864303420334035806900ca34c46a38d411a7a157c6a287e327ea46dc2294d458c8603040d08f8d00ca35140358d3d1a8e01a4698855f00ce33e41568d390ce215ec9fb4f8d9f1a12ec7cbc511109d3e3625a80c10c8606847c693f706d2007c00a8135019a0304035806900ce4bb42278f971dfe3e647d18f631d3e15840a48fa50e9219c41568f869f2f007c00a813500d6019c1ba837b1df23e5c74a8f890a0605249e183e127f706249fcc2d902d14bb6035806925da3e4c2af8f9c9f1b0da406680c1004600549f593f506a2114c7c6837b1f394fde2888882a7eb01ac03485d90af54fce1ba8f18a7e34fac3b153efa7824f0a9f6c6430cb94fae035806927d314b42bc53e78496444a33fc67f03b54f9611282d7043d4f8e0d280e184b2076a023c04701c201da9f0d0c506cd4f7e2098366a7bb14d42da52ed9eba0dcc7af46c786160efa26bc4d702d11a8e1d485c90e321c1a04ac2b9045602540a98003001e4bb204ac6c70d8a1b94351820d000a02528bfc4cb02b1096e0ca825b22fd4bb612492eca303062c8c053db80be064c35853d988ce0c6431953d784a2077a9eac19102894f4e1a480550aa94f4631d922915ba4f3e16f82fea79b12dc28e92f921254f2e08e8472a793103c2d2831907814dd62588fb5223a4dd29e3d3c5118a048450153c5823604944a853c38e8204943ac53c1823604843c453bf82a213429dec6430cb54eee2ec93b98c9219ca9dbc6390ca106de26081b6a76b0c9423a861f0a914ece2948544a763119426e8355095d4ebe191858f0a894eb69cf861f0b3d4b0e29791f9258616b29d5c3b907d14ea6296854ea74f160c9d2c5270a894ae62a8854f00b24ae29d1c09307b14e86018908d090204ac0cc539f89d6133a9cec5b9273714ac2cf5399865e0d04018539785ce0bfa9cac05301594826044808724114e4e06a8035229d4e461b08578a02b4054038538f89ce143a312c6410a561892881c64922054e3616f8674a717160c2a2538985360bb499553878c8e19729c2c6410a4e18929c1c62d095d4e06044808509c14dfe1288726a6fb191432e537b8842143a9bcc32108e14dde25c865ea6eb117427e864b09514dce2c58652a6e310ec291536f8ba218429b6c12105494dae16f9228a6d30734122536785264d9608d82a4a6c70a4c1524fb589624a7a1d0c3fb0b9a1c64358439d873a0e848914e47845a08a47234e379c6e08ac7da53618112020c21f83e6a6bf14a42a3535d8112021427c84e0a69b021c9a6935d02da3a2a9aec083010e389a9adc3a30b3d4d46044808526a11e2e3c5811b024a1d6a3c5c74302421e2a763cec7055a3ac29acd33910f94d5e10383a31f5d4d5622c9353824211ca9a8c45f09c54d3e0128146a69b021c0428f1ca4b30fdc92c534b8a5a18ca9a4c52b268f081c2d05345811202149a1c4650a0613929a0c089010e488299fc083010a4cee99d8f1ea67b3b1c0b68e5ca6773a440b68e28a673022404291aca66f0b9487c533585c20bfa999c4fd0a3d4cc60b68e30899b13342928624a65f014c054532d8b86441a995c20705754ca60dc81bb0c654c9e03f82490d614c9695e82db014d4c8e1fb830706be46641d6467d80c2069433e532187f60c1c2b0835ea63f49fc1e3531d81020fe4393531b84ae) (ReplayFast.packedGroup 6 0xda401180150dc21ad4827834d069e1204316874583e61542370c0c10d6a066416d806b1dc6032c060828f087e3e8a35ac24100d6032c060806700423e8c0cc851b05b20b6c10e81f30dc20df47888fc71cc21ad47fc46e180d6019c78a8fc91ff6399435ac149045a1d1218ecee307c2413a120c0c1238904a66e6856300d63dcc96c8f690252090403580c1002a02a4a218f98825301ac0338ef901ee01a47ae8113284a00dc1b4805b00460054716807b01aa1b847b286a1012e0f240f98f57227a069434986810d6a0c740948f8908de0d327b2c06b1c5a03540899425239d1b860358e2d01aa019c77c80691eba044ca12803702d63c8c3708f7f0322446a370c01f02c60adc03593171eca1b8411681f31ead1b86034806b1eba06a412880d50dc245b296cc56300d6019c77c80f700d23d740898dcd284a007c8aa824b0d221b7435b81411efe50f40b594451c5a3c8c98b81631eca0adc96c54458ac63734035943d02d6019c77c80f7022650940348f5d22aa1a4435b81410d321bb412580db01820054052822705fe09eaa21c37d06f63e4c1f08f88a87b01ac0338ef901ee044ca1280691eba455434986b50d3e036c01b8369025211bca1e8f9328863e241bd8f98a88701ac0118015069a0f241f080971c5950f6035837d1f3150c6788837d1e29473e01b91ce9b9b01ac03285631b3a373469e4fe980fe06a43404dcd9f4601ac0328dcd0a36019c68385171b9e064c7f482b4a85f007c0bd82c702c53fa6032806b1b96145c6e783f300d235941b480cb0182016c0118015004212fca19834d079206640b5818505b20b6c66b821d00f600f406c80971af64dfc34e457b8c5a12122b1c06b00ca3fa42b1857b286250bca1e8ceb1fd6510625a82b4a87b0194a1e8fa31a7550f6032836d287950fea1c84c4a85f15ec2b1806b00ca50baa19c06b00ca50d4a198dbaa86b50a46e2836b1bc150c62bd85631fd201ac03294311b7634f428d94339b960ddc6e8543180ca50c469d851b28523712a18c06506da50c428d8d46a8630db41b580651bc150be6cd8d9ca85b01ac034942b8c9a15e2a14c371288133b61b58dc48af733b41bd857b1fd250a4a15851b00d63e62a15cced06f615eca19542999da0dec1bc857b2889501e117809899db15ec2b1806b19da4b36826837d20a133b603585630af633b4a1a4cf585b20bca676c06b0ac615ec7f4851b1f1133962c4858f0ece4ea43b1457b86ea0dcc1b7856320b23fa41b7856306ea15ec28d8f908af70dd41b794310ac73fa41b480cd0182008c00a857b0ac60d3423e8ced06e60dd46728ede99db01941b48023002a0d3423e80cd0182501c6778ce5a59a113a2b1cfe91b8215ec7f494290ac633941ba8edf0a363a7a672c06519de146c6734563a852158c2bd942d00ca0f241fe806900b633bc67483db19da0c1c67a855f0e661bdc38183a7098e132c9fc8ce4a85315ec032837306e233d2345c68b085915ee03580650af650a4767944319d550a66e08fe8a827081c843541180d6019c3168627095d15ee7f4857b1b8201ac28d8e948af73fa40358dc10af5447e318862b095d3fa62b18f9789ce4be2769c0db04961c9c88f8691000601ba6f1c01f002a378a6d3c1a92225158e7698da71f2e158c7f483751f3d4f060e182a8a0d30dd41b990748ac7369c7cb806b1dc6158c6d3906900d614647ca51418aba4f8a836c251228141a603590669f2f369c7cb806b00ca43546f24fe9803e00540c1812e9f2f158c6d392f900ca14646a14de385b604ba6d3ced31b4e158a6e0c47d1fd5369e2588fea8ac7158c7cb8ed3285e502c0329413287e366e6d3836d1b35158e7cb93c11b8241a41ba8de300d2158c7f450699b824f04a05888700ca41b444185891bc9378e83688828ac7502c44385630ca137067cb80652852378c6e0836d1bc9378e9e0940b110e0194a148de31f2e0da40358023002a0d3483490d50cad41a61e48065019a030422983db1bae01a40328d6b1bca50442af8882a0c30dd432b4f9780d601947cb906128563734827d04f06f641a2a15d40b06d21312830ced320c250bca15544580d64192a15d3c12816221c035806528563742830d2351f2f3b4c7cb8417281601ac032906128270da4a094f97a782502c1b49445098a0da4a05888700d641a47cb8589110551169e08ed32816221ca22806b08fa0d0c440858f20d1511e30e82a4a88b0da406680c1089e008c00a834d08fa01ac03290619b9a3b8e830837d20d13b4e03580651dc633ac7698ecf28870df476a4ed39dc64f04769543988ba1212769c06b1da63b5476885152816221ca15c58928853b8ea1c837306ea3b8c76f8ee70a2a50aaa1cd43925fa502aa1cc065287233caa21c58f11065084440543980ca33c4a1c8515288550e60328cf12872510ea038ceea8730da406680c1089e0f242298065098a4a9c22e848507b633b4032806919d201ac6758cf52822157ca1c88a0a78314249e08510a8830db46df543fa8160ad29f8c76f0caa43f432b86350ece163c9f8543d9f46351aa1dc52d0aa150e62c4858f111d50de31686270955446e12b911aa0db1934836542fa85e0da4a05941328660dbca18542f86d20dec1ba942e9f2f0334060806b20ce418422993f50c9a3e5aa17c06b286d50a6a14836900d6))) (q (q (ReplayFast.packedGroup 6 0x30c112802b02c5462e3218676a30b0a2430b517f8802453a8aac473227f188c15246a387f61a8a04ac24d0129446e24a92f4a233035c8e450e7831a446236fc18d0dbd391e2c093b69c6f391c71b50e386464e9a86ac0df25a14326030931a9ce3037473850b183264322177c25305dd42a61ff92489e2b18bc78a4d85882e361284bc03f280d3fa60308fe8a0f70dd4a1450698b764eb2833c18f22fd30962c08c24a0c3098498a420d84a6083282ec3f7227d1cde0ca87368e67018c399504f81b64c62801c57f2595400613692e89fff039c992472d81aa1cb27fdc5610f3108ee133823a9ff312d48c54fe58b4e439a7f1c265212d3f861e183c108be3f7e18584849fab158433f4fc7896648d27cbcf97015202b40628f6507853e5e00e804f25560f127bdc52b0b453da625e851c9ecb057c6724f57a5e2196a78dc4f51e3312dc28e4f1585aa0b5c8734f1381c64612788c62f0af13c2e06d867e9e07103c13485a90be519fe92b867e9deb06a49eb4ee38a0649fa5bec58b0b0a2df2731c3272611394e99e8f3c9c5b4cc47934dcd92f2251c19389569b3716342c38591195136161b986e09ad335a486a4d819ad237926b7cbf5024a27926b4d0691dc5353e2bf858d0b16309a6a2cc1f2616306226bc10f09ad34460d2825703b134064ca899d064e265a672c45f09bd338606c83f5229d1d8e31991c70ebb14e401847598366438a366c10f09b605a2350c40d09b2141a2f8c53b076e16b22f7c64d0ae5158e0d581e4848317bc06785f08283093406f8603215104a602980a481c301f407d818b224500f62b080e08043019c0948021007a05041ba8f1a8283019c0328d0c807b00f47d1806700ca00840948cf900ce0dcc1ba8f1906ea019c7168efe807b0084094803d02820dd428d80671dfd050601e851b00ce01940108cf8807b019c0108065007a344468540f78d421b340e3403d82520084033837327e50086094803d06de0dcc1ba802120b203dc716803d02520dd41b780211f2100f601080f70ac604a4032803d02821d6420b851b04811d660109432848309041b68d3a8283044c1b4943f00ca12d4a05943509ce105ca08942d0eb900f601080f70ac60da401e8759098a502c0a084e728211d6608994388283019425a942d0eb21d9c2a78763064a160c6e2403d81ee00f425c876e807b008467286568043008407b81410252158c01e814906d25104011801506a250843aec06900ca09043ae855f1ad238b4698475d824221b2120c0651bc238b46a3403d81ee4fc425a814101ee4fc432c831b00d6019c3ac84b92816139c257845708e100860108129007a04a41b8837300ca090467040978da6076a01ec37328010086a028563025203dc01081131f69008601e836906e6008c00a834d282a0f2406c807b06e20fc406580c100d2019402d8021280235bc28b93f7032606640b582db05b2025c10e869d26fe36123a4c5d10aed08ee162823a8e0345b437293268d6b122431940f78d6a158c07b814902520dbc0898f970e023ed427a87590eba1ce622c84708e0304a41ba907a8d6b3e5c35a80f70ac60524a05876e8d6b04a483080f6863b4c1c25540f7825201942b18d43063a3774060819902d60fc403280f70196016c010818502f60b6c16c8cdd1a56087406c818b1b0244641798db2863b39847d141418ac601940a0831d0d6a05246d146b5863a019c784431d8ac6044c0a08d4500ca04a4033831d1a020dcc7168fe2863b01940a085630292044c6a28e2d0d690506032831d02821ad6a048da08283019418e81291b36158c0328067063a340407b80691abe04a43808cd3007a1ce41e483db1b3e0fdc1838d370e921ae40a086b51b32062ca178d1e8e9301ec03480651abe032c02d80210e061a7c3408fe9075206946ba859b1a9e087c11382390132035c6c446b5863a01942b180670d6a340239cc56302260da406680c1004600542278fb506991c06060801507c24c9218ec12906d20334060806b06e60dd418e80d52846509c8178e571efa0f8428d844e8d9f1b3c0e3431d8ac600dc037812906ea0dcc2b1803706d2033406580c100d601a4033805b00421a4434987010d3e508ca138fd51e1640bc18e851b01ee113c1e483db07c240ac72b83f7060e0ea404c8fe90b36089c10f8ff4863b1ce418e8f788e7304a41b98f768d6b03dc0a1431d80ce04a41b986b51dea0c74273874927e11ad603385151dea0c762b186910d6e03dc7bd8193028504a60358dcd063a508c35a8dcd0ac6019c035831d1e060524094803706d20334060902706fa408c28d844f07920f8472980d500de1a4c34f809702d642c235acdcd00d6509c18ec1291b9a158c03586b50e72400439c8f110252158c6e68e6300d6030400a831d264a3b8a731cf1302260da40358ee31cc63d5c0a480db019a0304035806900b63f8482e824b22aa1a44349869f24323c548334f57804600541ed909d25620d3278ac19326393c4e03580671e251ce62b18dcd025238b435a806b00d23c540a480f70e723e8c28b8f5706fa3f7c7ff906322aa064c8d54f57829201ac034805b1fca4194801906b049603748aa8193245d3c56035806728613c460948dcd00d6413c71686e09ccb09dc1804e618a324be2716c51b1f451b86966837906f6419235ac06b0226) (ReplayFast.packedGroup 6 0x315c2c78bf28e431c848a6516f951e28d620b851293d345bc30b445793d228d422b5173a2e6185a51ac99505ae0224a4493072695115e4f482d908ae28d4948839b146e52cc519943b037e4ad44de4a35947628d4a68d43b299f06fc84554cb887e532c290530785b24c1aa65d4cb033153363a2865ca99703bc30b54c98a4a06fc2a84457824a05bc22b8472a6971194323927f028e4ec4165934aa8f3049423984770c460c6ca4d82a6a60f0ce421e83eb0a9e267c317930700d651e2950c347254151e619c83eb0a9e155c316862700a2491261bc39b151d27a6a5d899505ae30dca64947905b227a2a3cc2d929920e6c4c881c3222a16dc58094792611532616c89da986f52ec4ca82d7186e531494089e99342070c731831b064a27a421e91d507d609c40458236a98b0b645134c37a97653141cd8c369327264c0e19309151e0c9421e82a9298f048445e4993a22a16dc4c9832508ee048445a54c5a50228b49cb89b493272c044c954c3851a0342a5cc30104e2185a547c529151e183aa58c0e50c25527e0e192cca55f04945809363255e28faa4bc43f0a414c765808a7d255f0c9423b51a5851a469261bd1150b6e51643084b01887a183a4cec43f0c1d265616b82d9292626544ce8997135e530450149f78c8619ca4cec2d7133a524c4ca89f715fb2a4458694c118c927de1cd89f7176a2984a4b8ba093ef0e6c4fb8afd222a16dc3398643162253045494afda7760e6c6318c3718cd27de9dd89f7222a16dc33c82df293e0bf24fbcc6316022c224cac2d7133a0b649dd8afd132a27dc4d08a2f144e0c9c90bc1c3242d26561cd82d927764abc9dd931d2962530c4ca531d944a30dc51552afa55e52c4a628994a55f28944da8b018c82195257ec2d7160204941cd8c3915fa4d8c5268093255d2bf69b18afc98734d8c5984b0185ae26741cd9481024a30e4a5891150b6e19cc3219363160130e60928c39263a024c0ba54b78c8652a6261865aa63b4d8c5244c39a6c62be261bc52b0c8619cc547c5b70b3d267616c899d151e2834503947b073652cc5028c37140650c41e08403081e52fa61bc39b140e52cc502947b222a16dc2bb81d313aa53244d74a8fa9260b5c4ce8a8f152230e4049839b18ca070c11b94a907a92a3ea49899d05ae0e6ca6594c7073652cc54794b7038644542db8c3701260f5498e8236986f51ec61b94b9187552dea3d8c6718c62ed4a4883c1063250046808b08951f51ec1cd8a8d15262a3c88a86450b6e183ca5b8572a9974a44a6350ef8b6e43baa64c29321c1531e61e8a9518d2525e04981c3222a0f5411b92ad8b6e4c72877c2710c25267616c82d7297626744fb89a121de524c51350ef83860c9c731d2ad0a912676a49899c946b28d44f9c6390ca9267616b82d92976525c4ce947b073627cc7318a2d13b628aca599491144a0f0432283190ae626d4680c5b728a127cea3d839b13f627cc4fe9491222a52cc1e085b713ea0c64a00499d873626544ce8d0121dd525e16c9496a98b27cca61c9ad2983070c95a4e63864e49941eb822d1cc552fea1d857703ce184aa5ec1bf2875115e22b814f09bd52ee0929154a973500430794b78632521aa49d431292552d6326934aa96714ac2e1859ea9630c9c877d1150b6e43bc1e954af8cba52b60f68610a9571114307531d84e24c72a54c271290947168e2821e846b024c11a54a781260f5aa52c09302e1528e149948ca94316dca4fc2710c2152762db91dca93706fc2ab5499854a188c23a54978caa186c31b8657211611c42a18a2ca92b0c6429f544585fe16dca22549387825246201948f881e183aa46c1bf0545522ea1883c0a64b100c992548988da058426f548788060f02a42c4170c2d520e2228392a9030494946547f883a144aa3ec58f220951ee188840b078151e64ed832513a551de58282e718a951d60458170a8e70f6c201847f08c2117c1e354718c9618ca2bec6450af951be8b382a505262b12a36c089211a11fc240830b28d704ac01854698b16163c4f55467878e100c1f54fdf811200c40978fdea8cb162c2c68c2ca50f0d149435241a482147aa2fc33728be0404242546387b6184aa30c02110b5205e010881690af008442b545f866e04bc242545d805600b411280cf078d516e016801d0269513e011944ea8b309c41805457887e1472a2ac62d0bdd514e31182a2a8a318fc1738666a89f03341e3544d86320f1aa25c64d0af9512632384a4a88b0b7c9305443824a459aa20c3c728630c64a1851c584ba4712a1ec339275150d60788452a86728dc84789b8a8630c2c2a7542f881e17d2a14c58b0cad509ea238650a84b103c9ecd3d9078d508e234942181fe12baa0ac52d2801502622c8527280f0a4c8df5405a73e3012a00c6450ae54fce3238632a7e3049409088cea73f11649cf53d780620a7c9d6c4690c654e9e32192329b0313142524d699ad236029bfc125024222ea8c1c0df23054cf621f8f0ea66310cc992c40f0c294c7620b8614a637032c0185319824a11ca98bc12526c54c1e21e833907294bd631082a4a5e306fc15452e9824a0a9296cc121024a230a968c5250b454b3609282a8a59707342ab525793da162c4f55249839a1542917c2690c2548660928476a39f0d842bb48478042211a8e4c4250a2547161348610a357)) (q (ReplayFast.packedGroup 6 0x117c1a18afd890a2abe0898a67a88e1952352d4930131048e29981cb0aa1026609b8f6505ae117c26f8a671d4a2bf463294cb013228844d189ed0386322498483770a2502661cd8f6508be137ca6583c9029e0adc04c8aa50386117c5574099a22a499412a817102de044c09184850636144c98480d903864b5c352809895fb3a9429481371eca0b5c22f948914ce0e6c6318afd13f628844d181c3255a4c241e8851295fb04dc22f8f652912318c75282d714ce0e6c57e8bad1c4a29b257ec13708be3d94a448c631d4a0b5c533839b15fa2a946208e258386024c1eb831b1f2e12140ce812f151a389257ec45f09be053c57e944522293a9609b8a671eca28ac22f84df029e05bc08d897a975f19343194aafa6122ff41544a6785ae04dc5338aaf026e3d945d74bd783c214e40de4aaf88be3d9426f8c65155e2f5c1cd91150b6e281c75294d90b1e4a445cf4ea594de51f452e4bd7972a43f45eb93bb25222f6a557c39b155e44542db8a072522422c32b81c30b1e29fa557c45f09be053c32a908f155e18e49dd8b2e955f4a4432a8aaf0c3205c42d1822b0601299e09b8f6505ae299c5d7cbaf134b391c948908b03861b449dd89a4975f4a4432a908b145a18e49dd86d094cf0b5c1cd813708be137c0a78f6529123a945338529222a16dc8b78baf0ce630de31a8654975f12cc9488baf275e2e7a533cba714ce024c61b4ea5826e117c26f814f07363a9488a85b71e2545be23f92b100ae04ba789c16f0602044c1388fe10806184a752c45f09be053c17f817102de0b7c18081131fc2103c948908b0cf208bc5574c65866e517c21e8485009e0faa631cc63078200bc011801d1fbd318e06284030332148261bc3d702e62ff618d811309092bf60b7811b0a1a26344bd91150cc60bfa548d08f166d2a3622f845780b2096e02a8484826f115ca69813704b6319416b94b91521265617382fc84b7115ca6982d7132a096c16c813708ae43641cd9491078e0c6454694010b6e4454501d16f14052a36a4883c7062e0c641cd8a8d0b6e2bf432182c323152bf688a8c69176a318c58482e726592a36a488f1316020e6c57e860f087e52cc5468bb695fb31a454a8c6d17fa2a3e0e18a1d8b064d7a509c62b0af1096e22b94d304b604dc22b93bb143a1cac2db93068e575244789425b88ae534c12d44e9a8620f1212dc25b08ae188c61b8a1284b704dc22b8a1304b62efc9488bbc84b7535412d8c5318ea317c2758f8d1621096e2fd82b707362a3c57e8c37087a096c630934b2209096e29485a3222a095494885590caa186c12d84cf09d2173212dc72b0dde186c31d84cf04b60bfa57ed29118a92a3e723929118d9284e09b8c692522319a09bc45729a604dc22b8a130c86462c9d383c7062e0c64161c2c30c65284e22b81372776284c5478afd196e2d0ca048c8c95fb284c16c928d024a50ca547ccaf29025312509ca1308ae534a509c13727760e6c509864305b219cc2db911515fa04942cf93630a562cba509c457026e3a9450993bb07363c4c2db82d9222a2bf40929481151d3c4e1e3830b289e022433c82f101a2110c30a80e507d53a9609b8457143b0f0c509c64b2465264e38c86fc826f115c54d8457132604dc1cd8ea505b228749cf8a129d4b0b6451c4a9b85ae2a6a50dc32708e128461928470932704dc22b82d729a62a6c1cd94d505b2264c50d8a2d273e2842311c4030c4532264d194d9145530e602c83509823170c551c63d0cc92a860e1908a953b0484946413788ae534c09b4a9ba9222a84311c43f078504de0b58a9b0736115c16b8125191252441e383c3005e00b400e830b03a204dc311843f087a30e454e81c31d4a0c94a028c108c4704941cd8aa118722a740e182a70c4611ca550d49115420f0a54eca9d273e2a8a644ccb127822ada54dc45729a652044ca82d708ae322454d843f15431484a4883c71e264cf254dc12507364abc88a85b70b864f0486c839b263a52441e3831928022a849cf8a9aa55f43641cd92af29220f1c18c94b329ba16dc97a859ea9bb5004641939f19254abe64a939f190d32264ca82d7024a115c6448125073644542db860f087a4abc0e19309054e0c941498af2a9b710cc30754d983864d7a644d16919113c4e00e8f12a9af18ac3178572a9ab52441e154d3a86252441e352ad846e0f54956859ea93b527488a539b8e2e1bf2983c39b222a4e6c6314457a60e115a9e2c31b08ed4c1e32592a19dc64916163867695fb4e6c5124a8fa6c62cd2503c6790ce618a416384de8f130a3430b4457932a522416b845715fa281c16c8a0d260e1e241d883b501124a5492292a0940f2bf422b8995076202241cd93c505b2281c5018a8f087a110c16c87892912191c0688285028e18442ee93b0a78b115c57e9281141a4c1e9488a0aa5434a54307861713d225542fc83eb0c8a0d1c018846521852bf657e845701120b5c4ca9489260e211c1da9295254249161ed854f0c5a18bc31381cf24894a86423929502d6185c4aa92a107d54a562ab8551068e4a5257ec457132a0e6c57e843f02d645bc54788c926c62c328b7d3c526c62c2257ec45705ae0e6c5468bb9176a45bc5d94a8d951a2bf2a5cc1c3256a2c32546ca8d2972070c95a8a8f082e144c58354b998ae144c20b94b8951b2a348b78a8aa697) (q (ReplayFast.packedGroup 6 0x55465c582e1168d3606313862d1b01553e17282feaa9b14bc94d85b3035a54ca8a2c0cf06ce4512aa5d23727be184aaa4c4690221551e818866320695516236815d2a865024271554389ba137c1e0815d218954ae30b952b0c2139c601c8e70aa8345745b64adfaa2e2b7aa9fc2e515791a8e81a90331fe6409481483070ab61674351553d85ca54ee14a932aaa73030c17b5537997e081c5c5506ba0d64fdc83c55358912124486155338b66175c10e5527aa4e10540ae8506aa63491432a51cd80a64732a97c499091a18caa96c0c3018a17e2a95c409089d54a6203844eaa4f10548d74ed380c23b4aa92c61b08e12b7e5ab82ed15bd548e0ae84e295b72b6c2e18ad8aa434234018812b0901547e1608b8aaa3b2fa45ef90fd173d0aee17282baaa370b84489551996960bb4568551785ce0b945654b6796da2dd45b3931d16c5312e5e584eb17a530ce619841d1895545608181050c65544e06281a0aa230a541498ac2aa1f06840c4550d8a5e4922a85cbad17962ef498e8b9c8dbf06a436f550988da137a1d7c3e71e1e0ebc86055078b1e162c57755058c9a15d2a81c58f15e554060a384aaa9ff18dc31d8b44a9fb030c17c54fb84024c3c0fd54f98b0632e2a7bc26105f10e4e25b8392a9eb13f49dd5371896e4dc28f3c4fd23ce48a29bbc1c31571479e25c937723ce147aa54c6452951110617885e10ce910c6220843101a153ce9488b36a9e3070c98454ef85220a92a76c3630ae553ae32686330ebb14dc3ae516b866e45aa198c331090953a622e94e78386524aa72c4e70a19524e15482a302261884a498484a9c712cc94f439386c20e4a9b9c63b26e5538684587390a86195aa6fc5d927761844906860e8e03092438054dd81be1804127910aa9b70a94a6ac1132995534e0e19002a99712d494f51eb80aa47aaa62c647297312d432d44d18c361342a58c12122a9527609082a8a9270c6c2a454918b76524255bc27726020b7c55b90eca92314a42d051d780d6475aa44c1c3054551f61928738a76b04840e193b4a8e704849b15467895212ac20885069eaf14b47ab54638b6e139c4fb545f88ce51c21e1c40d0785513e13b8608a8930b7c8c554478b765142303c2770c0d51160df831b0aad502620683c0a80b14b49bc54018bbe10dc30753918c9a4e429cfc361073138960d68e24a6f30d842f7534b89ce19da99ec52d27214c7622c9378a61b006c017834ca60f01340fe4ba397220c845d152c1883a0e8c1e952b3839e155a940c50325014abe31f8666a55b4474852526580421d4a922c6370c7618e459f5173881a103c4fb516f8a5616e42d050898af215cc0f185f4a0d312d49de4fe188ba51c27efc29d053e00c27cbc42521113d9616f86769e27519c1f44ea587d2039c2294e2584ba087a658c113054932b618583c099530a742998632993f0e8c8344c6583d21972631c5330a5a4f82623c11325e1311631082a2985709dc21285910c152ade2db860694730b7c17e4a2f8a5a154a513c22f055126e618583c48e57117439549a19342162c2c88c1a934332b42c78c2a90af013c05241b7828e12ba09bc4eb0cd1026609b81b7026e026422f94891eca532c6314099826e215c16b8a391eca0264a49845f09be053c5178a271342070c95a89b89473215c09b845f09be0b1c8c583b1096a470ca3989a4945f05bc08992c090af04dc7b2809910ae28e4a4982d708be137c0a78ab7277631145138e47145d311622f84df029e05bc0898fe1186e48ca51cc2d7026e02647b2845f09be053c42b8a39156f311451b94a5156928e609b80991eca215c55b929114712ade22f84df029e4a4462394a5156d311e9488c46985f100ca454857826e117c26f88570c964912503c3430a9d215e42b8099026e117c7b284df18ca0ec450382d7193e30ba3b1c64d0ec5327e9488caf156a53045a14c8983864c32617ccbf196230bc5fec58f0cad281e22f834305ae4ea424283eb009e029406180e50bf2184a42bc099026e117c7b284df18ca215c1d88089088603445fe85e1140d2ff604c84170a26327c9488c9c953714cc2a74099813204dc0dbd44f05b252441e3802f005a007418b8fde813304dc22f8099036e51ec39541b7826e02640db84b5238506de09b809908be06dc1aa872a934b45cc307472b896a512204cc09915360b6404c872b026e0f140178317003a00b4a278fde8e5702644d28bfd05ae534c1cd93bb0e562ab45ec8ca9166a14ac2d1830104524ad25fec2d9026e02645fe82d7073644542db8c8908c2536c1e34c89873644542db8c8907b6183a644c4851912100c53783c6991332241f54bfd934a0264a698c87196a4acc64a472ba22a16dc3954afd80ee080a537c02d003a04ba4d2cbfd14de0b6416b8541134929be04c8a6f078a0c2c18b8afd026d29be09b8bfd013229bc1cd949c94df0b5c9488a6e9913013ca5880a494df322453794d9240e163c5cf4c89873644542db85290b4608140b582ff06020b7c1388c8928c62bf2644c63108c6059416a4bfd81320e6c5fe91dd0b6e167c30c865497fb534c352d29115210a9e1538bfd0a91026604c9493026e1a9404c834327523d941cd8e25146614aca59859f191228ea712c34308be121408984df029e05ba644c5b7140d310629981c90aa11a9604c86a5026e) (ReplayFast.packedGroup 6 0x158c7d791a907c50f161aa923707c50ece0548b6718820ecc296854d056a0f14061828515f90f1615a81e52a3e0a340fd43b3988202a45b382d9066654741d9846d02ba138c1dc8223015231045b383332a3a11b40ae84e307620f6c95d950902d60f149fc950a878b03d4aa984c5056a0bd48168f351fe63954812901707e201f40c6920f04a603640319126876731040548b670666547426283b308d219341e281090c650f16234946687670b6462083b3044643140548b670666547407a84c5079205ac23483c502124c6c15a82f520523cd47f990170c66483c25084a30d9240c4812870907f2132ca0743c58aa203d462082230bf60ad417a8f351fe63c2480b8253241e1b0c89a93d5055a3f4c0f381e5078a552c13686a28767154405482d92a9a0f6c1d9876301520f6c6208b6706665474a85c0250f120342862c2d91882542c11180a916ce0ccca8e83c90bf6043c083814f098a519c31a864d056a0bd4ac58ff3202e431412995372aa6549c3515537895a4f7caa3550b988202a45b382d9066654740838551098a542cac5954caa3b00c4ac8950f810a020c05f950eaa2f021404491af2701523e0fc8d688fff0ae426587fea8db0d942ed85eea7f30a142ee8612a6370f6ca4783c6a48b18a43158110a18b1954a8e4b67868e4aca3b1c2850bae184a054c2db015113a629883350a9d02a662082d909d202a47db8763275250eca858335037e2d9c30886170bb617742259557218a4914a9080691f5d4916845915d1021431623c847d0a2a146caa18189010a4fe40684b678ec613a49d483351f6e02a46208b67218a5654a9050c5817e54aa5b3c76316ce176c9d484e908fa11e405483350a5a3edc62086172a56563495e9191017e00c40c4810d175d2d9e05486108ec713a47db80a918824314308861708721d8c2a7862d0a6214bc24285f90256031c98d4763a18a02a430b84390c2213a47db8c41066a2d9c3b185f9018e032ca904b67a18a12c4274476389d243140548617089610e430882d9188214bca9985d70aa255943b181bf16cd43162748fb701520b64620957b0c22185ca95852f2a663ffcac680f10a9e4274a36933108fa05740c44fb786924aca054c4e9015250ec0f98fb7253e060c7bc4fb789d212c405493a909d211f4a1d81f303ea0a34997951705b206849224da3837e4572054c4e91f6e02a42a7862d096211fa054d53709d20cd40fa81f31f6e0a340e780a903ce072416c95172b0a3ed4095847d218a4f84a458da29f6f54dc0e481cf2a2e0a1414684e92ab2153c3168531090a04ac8628fb6aab354dc0f981e703ea07240e782d92a2e5614142828d09d20cd4aca80a92ab204ac23e93e12662368aaacc0a9248a544c7dbc5f91f6d54de142828d09d2155c2a883490a660794a8fc2b500ee07faa8bc285051a13a416c852f0aa206fcaac954d07761d8c5b3c02122ba1fda3b1d35101a113a616c95730ec62a6c95993a90aae153c29884e9037e2d9c30886172a5a10e42fc94fb84da3ebe15a94fa89d31d8c2a782d9254655cc54d92b32752155c0df853104e22d9c14680a903e6079c0fa82850c4e088c7d7813501fe060caa284e92a2e148c91b8da2aa2f545c307852109f617e2a8bd2370a2a12ba7d7d24502f63fd47d795612522545cac3524583124944ab84b67ab2a563cab09597248a2d9aa8ed5372a3d1d8e3b195990c2e10e430882d92ae6437c951909f056a080410181ab04da153415085f90adb15b43194faf9f5e0c04a8e55998ec60b64acc81bf0a9a4ae418d92432ac23ebe9488faeaae3062469c814f2ae24a4448989872ade238aabfc2e511c9558684595609b4740cc8128ff31caa368c8148fd307ee0dd42af80d504a219fa7dbc44f0c1d1d8e86f92a305b255fcacd81cf039256541a682a100521d8cabf82d92b36153495c8fb72af5566ea1d85510a5e55eaabfd0df25460b64146957f050a56640df81cf0a9a0724aca834d25720a8401491c70ec618d4aca9597249e0342acbd5970caa2d9aaccc2852876154431786270a6648e40f2804d056a07faa8bd51705f9565e32a9560ab2b5184010908f0fa5564e06181a0ab23015c09a558fa67255140185551aaa22fa2ac6c0c1019a113aac5c3550d4212b2ac4c20704613fd627a927e9f873f0c72b822d1fe934e669c8d36ab0f2ef45ce8321175955b611482fcaad70cd42308484aabf17442d7555b845247d2aacd54d2ace55940d6956aa75b19349d6550b8a5e17442d794539fc654127dbd54d24e52d9ea858b672ab6557c17295589f5f5504a2984709c7338e47db822b1f5d3fbea9686129f5b38dc7f78e3d045e3eb2998c0892ad90f16a1883c526620f1aa84c15d2a11561612e8220ab07097413185aeab0314bca1d85d1262616baabfc2d92ae755cc939557d84ba0872abdd52b2af354b4308557780b2153aabac1ad044555ce29792b92a9955c6488898511c255be10382c08ea755a43a9556d861600c2ab0d56118e955ae067821caad3558c74d55678a5e16bc2d985d52acb50c41df55639dfa05246a15561986a313498e8c90aab355642758b670cd2187431e932b196d55665428a9f2ab22a4aaafd15d16f1557618b83beaab745745ba5559a63a29f2aabc43f2579555613785f8aaa710441b35537aa6e2aea952c63f2549))))) (q (q (q (ReplayFast.packedGroup 6 0xe52afdc0c9011202148d784e1810a349404484e0ab2b21f423284e489c31384aca887cabf3374c2ae8d64abef031c05f8025004e07943f28d651b3a051c68382ad1b5a47a469e55f58192031c9de91c30bf157ceaf480871af602246e48dd30b3a22a4a0a889aabe310f419c83eb0aae25548ea55ef86aa48dc1f355ed805e00b4150457b868615ec94e55eb805a11ac0b184e289ef0ec427b84dcabd3021c04491f8839714cc0e5929c8533140c8ee41178532045c15255e7896e4492af2c8ed024a22da79fc1a50496076a1f0c3e11e7d578e0d69448abc304944f655df8a0a48caaeec4fb2799576e0e1897aabb3048450555d78bc21842aeac7630c1d572e2248616ab8b177430840bd81be02f2ae0c63f05da199a9d9c5350b5d25b62e989698c1e56bc30848dd8a6a178c2d74761ab8225a43b0896f11ba50a44b848dd8ec225bcae089692b8a572c4b695c112d24ecca6c82d711b9572e9d995cb123a1d844b795c112d214d42f188072b7623740f481ed04ee070c7dc53b38c924ecc4b685350bc656ec33a81e305e54ece9de876112de57044b48649276616dc33a867305e609acae6c48f0aed4ece9d991150c0a0c6c1e5839b082e5732ae8c2e105f9572eae895ca9f6709dc7d94317862e13541e355d3aa2a00c2ae8d5c112d21d84a14896eab9f044c8b355cd87c624faae5d3ed12e15726994821ea71b16dc9c655c78a6a17be1b085e30bdd57162c5858d12e246dc49755c38bc615ca8f7c01b23dd1d8642787611e115706a1d81bf256a23c21ecca2f06360f627abcf5713ed56fe1a1847e8ec710543b155bd856a07eaaddc6490bc615d2adcc353097a0d3aadac05d2b6956de06d95b6852f0a5c15255b781be3502adac05f00c6341aad9c18b19f156c62c58a24ab5f27dc90690ecab5b014495e50d788ba4a7c23f805721ad56ae7da84b100ae11faaafc5352abd56a62e89252ab4f021c1348e54ab4b404c2af8fce83bb095c0ee51438abe095c8a14b5397be2d4c1768ad89fab0ffc7ea55a3845a0f3c46b55a181aa01c2acfc2410be6105433b505f84d20892268c4eb09a219927f3c51d01e2147a7eec4bf0cb53c867908fdd0ab63f9a790c55f0aba417a715cf2102da38aa794c16d1e51567644b81c30f894d363ca87bb045a4d3207bc03f045e03dc818559b805604baaccc52f2b0646a2acbd329043936962658da4ab2b373c2658dc8ab1f4eec4654165898e0592872d32921c932b62018cacab1b024c470558b8032562a708c07f00fa384205ec24f0179562e016834eab0f00bc01682a1238d56164f3858d146155ee0248134aae703a40d055718aba4f8c36d87230b293fa60068f658022444a4c9c55b06be264c2e440979fd2025a543c3b909c52a1632886190a8d235e46b8a5f94be2a12541c3ef085501d603a8398950301640e84a5fa11e290246bca4114be235c9cb8a8691af297c46b8647277a12d4540935515060bfc2818f64a46348c42a84f69888a3da218cc62d09be138c18c9408aac308142d855598c9619cc2819557881a0efaa99c54f2a660f6cab955478a6a15d2aa1d08d08fd4c9699285d50b59512602c9330a57f0f7495f524d8a06493289bc50d09ce512417f4e39840a08b471c4f0b84963c2a05bc08501e244da04dc30707ee018c040818b0d661aac38491510d3e0e9c8b681510135004e05d80b70166004a8bec05d22f954de043826501a1549e1fb830706ad547e110821d037616b2a8ec1930289542e1c880ed0a2a54a2a33c0e708060f74053801d077d4ffe29785aea7f3174c30853cf8ba616ba9a5c2df26954c6e0e881fc986f036c038487180d601a42bb48078a6a201a3f6cc37263621c4a05864b0fda3e344584871986e139c32392f928c212cc438531b8c8e20ea95dc2e11109222e0df81fc910f037c1804885852a0af2441c36f20b121c63f6887128e61dba440c64b00d6019c2328503095d213e4278887110227cc44148818c9a213c443942d27d6504444084e7111650a4442527b8292351a427d40b09ce0084427920f89764be28a2d4110af143562e9929a911701ac034857727ea16dca0f888aa18b0cf49d446238c463c3a36cc1a50db2344284bc24f21a90bbe0c682eea063035c84b41d780c2075a814c05f27fd0e76040839c874302041d04ec782923b1a7abc6451ead289e5138300a03f190c339826f23153fce0e6943a9fa7046c8b34faf809201da79ac6490bda19d2784d4df22053b0e2a78c412731395607891609b03177c93d4afda79e48a23fbc45927951d8e13193148ea713e429046f380a6015c0c446a3818603142fa404585b602a402282d9087e183c2db86a3102e5184010885f0fee18dc17286668d4702a4022843f0c2e0a344f4860f26c2034427d840f0a4206141f3404581522d9c6208045068613a42a7862d090a04ac1d9959500610ece041808907d101160548b67098a011400f806500ce030409a81a100421d4a022c0a905b22d9c1e48c4102d615041d993a90a9e14c42978223078a0114351432b810a02242714045898a4ce4a1b803101fe041c07a82b505ea407c8198ff3204a3cd4761901706060db4907804506551a8e05483b32752153c298852f1e26027c351432b86561bcc36446a38a9e14c42978f1301060f14313862d0aae13148a28d812182) (ReplayFast.packedGroup 6 0x1b14359906702ae0234007820c8287018c06c910881c34d3c34080c9011202140b693510d1e03848d78087011235f40418ccf0c8a00a400b94a90cb60d4428a81431af103860b693510c8a02240418029002e021415c8cc71a4e0384a54865b06a21454691814387ca41ec0a1468f82da03240448085235e4d4432280890052005c04380852952196c1a884e30a2a18c483d82d50ff105b606492fd0a0d023e9be934f0d0215640418025010e02140478cdf1a5a360c15c82530d1e1bdc8a886c125ae4bac6ab816b02da45d4679468f8112376418383f706bd023e0c886450ab202240148017010e02141fe808f1a4e35f415c82530d1e0d7c1ae830306d236f439583508d1f02240438d7d010633641fe806300f21bdc8a39151229a4b5c06b8d5503e6363a047c5590106021439986f70d821a3c0478cc7057203ec833468f8e661bec36590c707fa064404380851a3603ec26591811a660bb4279408f8ab21ccc8a383fd0322018c06480c700f20214129808f229a035c06c8d1d1a5207b491f85768d031564044808300f2021c0428cd51b5e34846bb86811a06023c6da4681811236bc0418cd50c8a00a400b80e129523f7432d83510a2a41ec6d583e502870f3c42240e18112032404291ae811f062c07d830707ee132c858873326461bdc37d86c10e06431c8338155074e050c104820b011e02448144095856a004c020c8b30fde20f41738d98802713840099103012a225c456858d10c622a444b91030ab220f407082d71022018c044808300f2021c04287ef269e0b8466a8daf1a42340c6bb83f7060e03ec10583590dee1a04020803f2611038641e88ad018e02fc00b8027051e1f140e8959d04ee353204ad18b27da4ef488186490ab2031c05f8083004a005c013814701c20b6416b8199025e0a3c0e886bb0d3e025471b933f0ef502569de918b0d761a7c044808504a602546938cf703221a3a04ad3bd23161aec34f82530112020c0c6868f19b2363c8de80948d1f4ef435d806300f21a3a070c025028e15640448079010e021466d81ed03e6338c3f08d1b1afa35dc0708d5b1a9606341fb81a504ae444a3f0c089010602143f08cd51b5e34846818d611aa20c1c07d809784a206a401f80968fc3022404282b91a32349c67b83f7060e0ab43f087eb0b1a450a671c805101a16348db87f899b71564031808900f2021435d869f19b6362c6c78d1d04a60634347c3f7060e1a3a66dc025017e020c00b808519c6336ca549101034204d40c4878b19cd336e42c87f90fae206430182e119b614546d84ce38052005c1b4837119b63f7428a835120f5336e06480bf0342114c6a0469f80c602fc0448079010e021468d8d7d1aee35cc1fb8307031a09348a6914706b20da41b88d7f0a2a42b2009c86300264fb44548089010e35d46cf869f0b3a36a234fc0130112367c0428d1f27da19c49c08da510f9004e270869f19c619842ac8063018e02fc0128087010a336c00982f31b2a0adc0f481ed028e34fc33882d90332345c68d8d731b0e56cc1278d909a2f069c68b8d591a9a56cc12a8d918bfe0e8269fc00f010a34cc0d38d1719f2355a699c087010a346c6c18cf98e66466c8334cdba77a36540f686bb81061aec668904f01be456466d46bb81ae03646c891591a69038605f8083010e333c06c8d7f0d7634ca009cce3060e0fdc0318083004a021c0428cf91a36333c00986710aee361c0f48d4b03da00fc0a38d7319fa093c0704013810e338c67c80851a36020c667830707ee15640318025277634fc0f48d4b007e051c0098cfc99f3338c18383f70ab233e46cac5770bb234fe06380bf002e009c17982d7051e4c6a67cc063018e020c0128087010a07a417981ed028e091467c8d1d19a2353467f803f002703ec00980e099f3020c67c822b0452332a67cc025028e0adc05f87470f4e1c0416c813f033233e2671c0c7017e022469f82f28d3f218c2708897115214a467185b70bb222b42c6859f10c622a46718671270221f42ac808307ee0c1c1ac86f70dfa1a7c88b8dd320da0e8c71c84cb19be35b40f481ed1aae40c46ca4e398106021468c8cc703d207b468b90311a39374e0448087010a346c6c184cb2b29338e04180870aee07a40f682450f8a374c671859d1b2f333c6a5822f1ae5338e6718d97045e35626e9c0890106021c66c8e391af9218e32485352b851386431941b1b3a021469280871af6031c05f84e12b7219246e986710bb236b445682b910220b5c41e828f0f8a09dc6c655b989c257dc32695b8abfb0ae46d655b98106021cadc862f0af207a40f68d53048a5672adcc6330a6a56e445455f7818e18a43188dd32bee57ee33882f8abef021469280871af636b416a82b91021374e0438d7b011237246e985730b3a14d445455b9810e35ec0448dc90b3a374c44b80c9018e57ec90593612b72219cafe885d064636eaa0dc0bf25fa506a431c0bf0052005cafb95ff10c6580469e81a126c256e41a75601ac02580c8db8850ac0715fc8db8858ac03160c2c3889290c702240418cd71b9236ec1e783b310c6160c8db8844abff020c66b80891b92225c2c1857f10ba22b4adc95fb268222a4aff8dbb072a0f3c21e8866abff022404195fd087a0f9aafec029002e219c1a983a326a221f2adcc029002e11149b083992b72)) (q (ReplayFast.packedGroup 6 0x82e04183a504161b2666b855f19990e966c6855f1ab9082eada80c9018e022403c8087010a03ec2ad855f1ab6359c68c8cfb1ae208ac12483f7031617cc2fd910a81f756d40448087010a37246bd8d251aca341c12881a90456062c07d87bf22da1c0437183a50d8a05620a1c0c7004e026c0f287cf052652340fe408f811e024204dc0910026031c04d8209027a1c5417c883d0f5a4fb40f481428413031c9f4864905f1026e009852d01220b7c06382f90c9215cc2bc85d9027a026c0f893ed115a4c043e2409b8026024406382f90a5a19242b985d9027a1c4c04d41438106021c6cb8143199608a46684143845608b46a6409b8106021c3f788ad0f8a09dc6b98cd1045a4ad2048c0132bd202240418079010e021436481430e7e1fbc454883d0fc21c149a788110e520b846908d7719aa36bc6c58d030412081c10580d707ee0c1c0c580fb01361abc89183a30d8a02440aa4705abd2020c04382d70e0a1f14a1d81e91aea334c1158d888fc3004c41e87ef018e021c01380851146079435a881105aa18bc3c8d4a30aa11ad639482e10abe35820a1c0130d9257a406480c7004e1ad438981e5106203849de918b21da17cc30b87910fea1ca42af81431ac11e46af48083010a0b6478a87852422153c664831b08ee12d441046b580261b2435a87e10e26462c27393bd21da57a406480c70be6185c20b85150fd6143c3c882d910011fae28a841702d6484404180851992144c0438085100253bc16a47e180261b24af480c9018e1c4c2fc80e10c221eda070c0c7002657a406485f9004e079407095f88f6f031c06485f9113e229c3f2889b0b760b9c6dc46b580261b2415b86b50e521c4c046c0132bd20234070889a8e53021c0428d7b2bfa3492070c55f01c11c4e29686450af23194a1d46b5a1da462c9f693bd0c860adcaf480c9018e02fc012802705421c4c0f493e90be6185c28a86b50a9a0ecc8db844e8e27031c01381fd03ca159c35a46c98d921c4a1c7c0bf002e07dc03b92b7071e155a389c0c7004e1c4c0f2871583d650ea389c7ef0e26228c296942a8e2720f4043808529461c54170881105aa18bc2a8413d8106021c9b440979f9a157c8024013818e005c01380130d921fbc04b88a303ca04f4394883d0e2a0b8438988108e2b020c04395a503ee1c52394c0c705e6005c0138713ab7a0b5c0e8413d8d92225c04b88a30afe22b4063802703ca07d414481f92b3a3efc2af8fa6812f00940a386c90ee21fbc0448083010e02142ac87290e2607d40f781f90e0e3c1416a883d10220b8484390131e0239447e78fbb060e04f404b47138d921ca438988ad0106021c3db82d7048a368c40847b78f8a005c01382b503a21eda394c0c705f200940a38017017e01dc06387290fc20bcc16b828e8fc302fc00b8077004a051c39488ad0c921f842bb85790ce24e0a3f0c083010e07c40f582450f8a1edeace8fb310791cce06382f28e5319249dd85d90ae615dc31681ef23aa184ca8584aa8e27021c3f78083220620f445982e70e2607bc0f58715848a3eb43e247139a0215da383c62b1e211c162bb8087010a0b5478a8a128d93005c05f91b700ed1a7e00b80bf00ee020c0428189234655ca347c083010a06240448ea71d92150c9a68dfe8d03020c98181568b9f08a46fa44e18f6e1d1c9aa87b2841b37bc2a18dfa82af022404183e5010e3aa475b8e012b463b2a0a9c2890489050e04380851ab60ae468c4013802613840a180e10abe22443f2815302ae226c10682d729821ef2106c0c705f602320abc089010e16c20a9c8a7018e032404380850bf2025431782f905aa20c4aa7880881c3031c01381e50192021c0428d5b1a3203842fc80950c5e0be46b082d505721fd43e582e710290386063802703ca02246b3808701c235c42ad85b11135050e063802703ca022404386610286054c6ad8d6701c235c41fb83070ab609542e7889111361ca49109147113e16341ac41538abe228c9de855f112202240148017010e46dc25a885506a20db42c68d791b7a371c12883f7060e16744c94143811201e40148025002e021c04281430abe224445193bd236e12d442a8351028e0db42c68d791b7a41ec6918d05113e09440d483f70c1a062c35d91128287031c01381e50286228c9de8029002e46dc25a885506a20db46b14143818e009c0f280250286051c67d4143818e009c0f2866102ae35b433880871ab6021468c8d610572062c07d80891ace02fc0a1820d06d2549c37b86c102a605ac0cc8d30841b00a400b820d0b060db444b8d6b1ac60e9e25a8350841b21749de84b50eaa4d5442441438112359c18383f7010a3464014801702b21b0c36491470e12050a0abc0851a32062c0448d67060e0fdc0148017099613cc38a8713228e1c0c0a1c357074e0da41b683c9069e358a04ac089010e16ca046d34f018e009c0f280c9010e166c2fc808d012a03842af87e5114e0bb440440e19ab616746b840959aee16746dc408d818e009c0f280891b5e34246b38f21055a1f92009c013011a023e06382f8811b004c2ac84e100c6022404180790052005c0438085012a4d3c34080e11dde023c67b8cc519fa343c68484cb04a60ff418381431a16023482e83ad074e344c2cd83c9079e57d4682838b069d023612984cb05721c1c38287090dca) (q (ReplayFast.packedGroup 6 0x2082047c013100a162c406408d80261f042c587ba8027023c9ac808f0026023440887a10106021404d818905b6044c3e2883d05fe289c0a1409b817e026c0d04013811e026c05f816b0336004c105816b0ee2009400b8085025e0e3a105c771017e05ac0cd820b004a005c265812f02363a742478e9a841705ac0448083004a005c0428f25025e46d20b6c28903a1055e19e8fc681230324a8b408f802600a40128017004e023c8db93e0811f026c05f808f002e068404180850312009485f84b50269023e32294b9002e0094098816d017e01dc00986450ab2026c0448083004e02140ab808f0bf6470c245848f09ca1e2c04886110ade15940fe863305420b5c27081d10a82164c38e912b20da3ab41158df0811f02fc0cf80c908a6005c0128131017e01dc3c58ce71d320df442c87550f0e180c047415782da03240098645018e055c17c82f3277a446c24582c282af026c00b8025026219140b680bf00ee1e2c0cf80290026082c144865d03e6339ca1d83510d1e0ecc8f986810df2055a105c09b002e009409880bf0f1602440cf8013018e0224042828f05ae42fc245848f09ca02240428e911d3a3a043ff8e96812302fc0cf809082db0d84009413d845a08ac751409ba5fa0214105816d027a026c3e286bb0d924d8443380872abe22a41d183d729562172364d36110ce021caaf88a91022081c364887d074653d4408883d018e022404388b305ee0b947fb46e3825e3ed2364c0851fe91aee09e816d0bb222cc41e809b0f8a4d8443380872abe22a400980c7011202141b08ff510ba21f41d183d710220bdc17282071fed0f5e16c87a101260f541bb83d6813704f40b694f5116620f404d82d71021026e172809a8d6b0a2430843a5866e0fa2105cff510f904f60b687ef074a04f42db85e3041622ca1d2c8ad02da004c06380bf0052009400b836110ba163444b8c6324921f1441e828f04ee0e94260d22905be4c021d2c83d11521fbc45680c9018e22cc2fa82f90b760b9c7fe416d8192031c451816d115a15fc44b95e9115217cc2dc91b91166082c3f7416d8fde004c0148017004e00949f08089010e05b49a085b1116616dc105d451107905b69b08867088a1fbc0428ff510fa228c06480c7011222a41d1883d2bce22cc17c85f905ce170c82141438106021c0428e0d0572389a09ec089010e4f7204dc083010e0bf48ae8271037e0912046c2d90f41004e009808d00da1dc404d8017004a04bc0a380bf056a066469c409b802602343f780c7107a0ad404d82d910220bcc1708f6e81370ad441e87ef0ee200940a3809b05b2060c40882e11e02052475f409b818e33d2046c09b027a023416c8025028e031c05f8083002e0214097819902860be49de816d0e8603ec1ba875509821e2c740416d874a3a020a1c017004a04bc0a3808502da1e2c834814304160e960a48ee884171ddc173874a828702141d2408d827a00940a3809b018e02fc00b808505e6050c097819902da1e2c834808d04160e96775933f02921d0a046c017004a04bc40a8777011a1e8a0b6c0851d01050e0128083002e02140a1413d804a026c0418017010a0e9409e818902da04d21d2c751017e009400b8085025e06643c2838f82363a02105c2e505ce1f2a104cf390abe3caa04dc083004a005c042809b028704f40c4813526a241a40a1416da0d2210c9a88661028705b4395413d817e4bfa070c3750dc1026e05f8199002e0094097809b0f16051c25a806d2ac64ef40638083010a1d0c3bb874b05f21d44173933a8137005c012812f0112020c042809b01f646d40638083004e37b406a803524b215642af81e51d11026e9b1877e8123021c745408f82363a32046c0bf010e02140b5811b03323a0474582b91d21010619c83b28027004c047808d008207d4a1d40418a5a4924020943b03ce0822020c0c7017e0a3ca1d910303e61c4c020408d811e004caf480c70106021c01381e50122026c0a18733011a04f40f980e10d92082c1c7822d0f4e1eac35a87ac871f354c2af8d48841735ec2af8d5a81c31ccc04388090fca20c444d87bd040e0b846bb408d82861ccc009808f012257a406480c70bf2038404695f28287004c0478091010e02140a187e105aa18ac31794cc8287004c05f80c70136023c16c8091004e07940418025002e021417c813d03e604bc0cc81431a2a1e6a0a1c083010e0214364820b0abe35ec6a9814319d5082e0418087010a356c6a48ce9028708b4664877a827b004c0478091018e009c0f293ed1146357c2af8d9c8137004c04780912bd2032406392490512189c2f982d705e619d407087b7106102460fa81f904e2154431786270122197406382f3004e07943f7883d1022228c17095a48123031c043808505aa0b7c17c93ed05fa20f2047c0130122026c04780c705f204f41c793ec827b031c01381e50fde528cade40fb9e463a52047c09b018e009c0f281fd037e023c95a87ee811f004c09e809101361ccc0478143056e031c01381e52bd2022403c8025010e02149de81470d76082c3de83a501f636346c78d731a3a357467f83f704a206a40c5911281f756d400995e90a82022403c8087010a09cc115827701f6346c6be8cfd0b26062c1fb8720874b02240418079010e02146678cd919ae331c6688ccd198a06a41fb818b27cd) (ReplayFast.packedGroup 6 0x451c38b87190e1a45342cb85cd085e1e7e17584ed21f11e6e2ad837107e21bac8a3835c8f0f37d412780df06e63f546f8877f8efe1e160f48df68eff381c2ad8e711bdd1dee2498e028eef37b40a381071bd6063c0c68e051bf247a406194fd05e613f416c819c8edb00f46fe476b892e380a3b4c0130bfa17fc7008df504c21cc23afc56106060ffc1af475781a2360491984070c291d465a98b8505c22cfa3a3cb3717b60b845c0473f8e7e2b5c1768b508e7f0b9c1728ac48e7b2d4c17382e5158d1cae24a848b0c651ca624d849d03691c860b6951b124d1c762b1820282db05b447e471595be5542382cad505da2d3a380c2e117151b865de812513b91aee9f8895a8d3f128c319466b8cd6046c09089968cd7236409288b48b474c0c76543cf8b463b5c1e78e008b470f441e58dfe89ff13fc919457d87962a0a288c2590d51095612a92e48a1719142e8954682fb231c0908a0482db55fc473411da98a082c20b84e702a6191c32d8515023a05b42888bb31f1a2c1a0b6c51118c104760b686bb0c8e196c1058515091e15f434f817d082e139c0a9811d0a1505b6323865b0416531432e848902da57a4939852f2446073c62081cd03e618cc308953327ae0b2418585b28a17168c335850b024225ca335c50b1936305c2c18e9e8b47144464b411d8d76191c32d820b0a2a1974247857d0d3e05f420b84e702a6168c84f950b03f2011c0fb92230c224eac1f485b707361a842d48189048a0474370866b28a22c5a370c66b03121c040e186e08e03291498b89988cd71164267457d8ba214d42be45a38c8e196c10585150cba105c27381530cd607cc14492730b461c042878a65123a4ed45e747019f1a14345238b2516460c94644466b8c8e196c10585150d76105c273861103fa16dc0df866b05b21b8628592d905510476285891d13b22e4c08e847706360c949118bce8cd706fc20b86e10a1619ac37cc2e505ce2b0a370c50b22ba2d3a364c5070122034235dc6470cba52b432d85d70ba212240da81e48d3f145407881a08d1f04340b1468181da3eba0bec6470cb65314099817d05b2082c28a8489080e054c347801b00320a8434086328d1f191c32d94c5026605f410585150912101c0a981352a2a1a0628391af150e169487f844e8b47142c60b8b931f1a2b9a270c2e72a7d121e5898b6f05c22efa1d3d583074b175c308420ba5fa082c2738153074a143460b43a58c1e17442db850d1546303a1cec0eb071f013403b420b8c1e0e3c30b83a504160e742ea89e902da530a105c38f04160e9c83d83d720b20dbc6f043d786e633b21d3c617071e082c0fc83a7205e0dac81043a786da0dc480e43a5a91e197a1c7c48f093a196a105c20b02da183c2ea89e90c2e0e3c6b48dd10dc2530c1cec017005257a41d3438f8416185c0fc90268417185c10580eb00ee07e4026901b06ee408a105c16d0c1e17544f4861700264c541058d3c85874ae41a5420b86fa05b430785d513d2185c00993151f2507060e492728337006c01783508307377c1ba906282db4bf40a986472816139c427806b00ce008442f84eb095e11944254153a77a4d042e9896d13ee183c27385152815050e295935a823f11745d740a9a87607940fe4095abd221e2047c0950c5a0caa046c6030a2501067168e9a8027023402080130112009400b808f26a2047c0b5812f0286054c054809b22d61d942c7875482a7047c08d81828153004c043875f0eae0e8c3b595e90151050e0448083010a46d4792411f8082004c0418085023e050c0c4908b13e606fca1d879a823f02340208083010a047c0c481438226060a08fc0130106021c3ca8aa121161dec0df815281531d94aaf85810ed1023e0098041011d02360208013011a023e00b8025026a020c04281890f16299a046c041002602342c885850152023c041808514ce047c08d8e2d09661d5208fc787218a1e6a08ac11b14cd02a6009808d0b1601043b28a6701060214089811b03121e5204dc3430765023e009808d0b0a010404180850312044c16c82a5052a0aa440494bd011d0236020818301060214089818902d90106009809b011a02a43b68115008221642c4889f0a5a153c18d8343278621ba08ac09b0152023400980890106224c2c78859022a0e944374115813602a43b6933926aa21ea054c08d2672004c2c585910b0a02a43b28851022a481c4354115953a004a054c04110aa2134296854f06360d0c39c8848811b02a404d9339002602fc0cc818302260b6416d81150b1616440468e650ea220b440c812102862082046c1130e8e02343d7812102861eca08ac0890106021c39e88390eda21ec432880d0f820c0408f811522ba09cc13a82ff045208bc0e082e3073a38fa0c1ca67002505b63b6811b0f3d050e25e8486815302fc0d0409b817e068499c8013017e021c9b0809b033202a4138814305b60b64180882d103a1604418955f0112021c1808827105a1eb43fa883303864d5a0a1c017004e05b2054c0bf0332026c00b802701520b6c0e840a9817e06640c180bf03321a7c10180130c9e0ad204dd361017e066404d82db05b257a499c80a915fa209c3fa88330f5a0e8c103915d2992168a054cafd1039026e05f81992bd24d8499c80130c9e032405484452346269413893a906360cf418088270e72)))) (q (q (ReplayFast.packedGroup 6 0x7c01280d301ba03442048e00858b041c6f5820d1be2007c0128e09058a034c06e80d11c02101420384031bfa38146ff84cb0df51cde2cd93e51be51bee99086fb0e6d0b1670481071bd606341068df100c201f412882c50def45348a3876b1bfa15842f2cf6506bd0b16084810708020ffc70290dd1bf908360858109005607941068dfd04a715a42b88632841b042c084802b03ca0b147048559020e37ac12885e5041a330c12983ff01ea00ac06e8e010806101c6ff8e051c0e0c1c265837506b21f8437b8df30d821c0c83387a7875a0adc4254253841a094c66145e58216042401581e5058a382400f802501a2179466181ef01da38022f2c025003e0344069810b021200ac0f281071bd60944129c2c51c120ffc2ac807d1c0e0dd43bb914a84a30094123801f04a61e9c704802b04a207942f280d11c0e15645638dfd017622b4661837506ba37dc6f686ff03d21a6c4138dee958f094455187a71c112a8e01590008f4f1e9c128425384a2094c70487a7849e1e9a349d0671bfd094e12882470056079434984131bfa103c6ff8307082a38142048e0104a202ec07a802d0032007c01285591c0e0dc41ac86f70d82094c15b8fdf20ce0b140878dea84a71a4c2f58247005608946f9825305f637e2349c251048e007c012802b01a22a8c1128df3049237d4563869310b12b1e14685f295470094123801f04a200b400c802b1fbe11a42b6c1e5058b159c2b642519be2095c1288df91be60b146f8824704ae2a0e1798df894cb19cc31385ac9427103c2d2931e885f157412c81db0db61c44378842e93330fd41ff83fb1c0237f46ff80890e61265e2ac856f0e5e37f24c9c26322c125b66f9807f0452442a48ed1171de923661be8e0690671dac6f440dd81ba20ca45ac3891c0522b60258dec8a23096428848a790ca0d52406c37d1019210e06d88339bda012c661427f849e09fa406c3f322f91bee36586fa8fcb0ffc2008dfd091e38123d3cdf50b9f07b46fb427f8bfe09fa215c06b00260344971824704d609846f98df11bea01fc0d488a703b6036c9f386db08561bc41be91fb1c0216743d38dfe885f09641f68411080a102c2e68e051c0237fc1be80dd0d5213b4217459381de486a0f7c1ef0ffe37d2025c04b041b07c46fb404b9c0e03a46f8804b1c0642cc2e78dfd071222b4865930f1be600740198def041a06a42c945cf9be2381c2af8e03216637ec1b68303108638141fe83590dfa445c8368df3009637dc0fc88331be9164e9ef855920da1b4c3468df7038e07e42e7404b809642cc701404b9c0638244068dfb1c0e37c42ae804b1bde083445a93e306d20ddc36d8e010e46146c2c9864f287d012e70380e900964c3c85e83891c021f946fe480d9c0e17fc40648b59bde0834ab848b386d20dec1b383091bf522b620980e900ca021c13480d0906709a404380e900ca569c700883301a1229e009855f0aba37f48ec8e0891470ae40ac40df9c1218041fa80df0ab2091c3b58de900be06440ef8df104ca37cc99387190b9a198c42a41df8322017c156889f229a1a1436a800f03bd227e004800b1fd91c3e30080df048e09ac1338df11be61c3c6f7906d21a21faa44dc24704be09846f88df903520ab40ef86bd2301224e300918290ab215470246938d26330c0748dec8d27069c0df856f1bfa381c2ac80d3018a00e41ba807124b21a4434986991bfe1b74448868d0dda37d41248229041e071c13e859b041a180c1858e0107b60f02448c0ef1bd921ee0a38de890f3092411491d122d921be37a9095210a37f42ac835d06ea381a435ce0110cb0e1c70148599bee07a46f74855891e380a425c59b044921262ae8e0681d7019407580d0908b0dcc70085158a2a380a421c5172ae520e61b88e069067092c06f8415081e38146ff8ded01020fc403187f52a4e451c8a688318326063c6f492511bd520b62af8e06904f03a48ce8cc30fea00e440a481d8032432a40ac0dd00e11f9670190b31bf60c0c704879b0bfa37d40fa87e4901b37d40fc8df6900b037c301842e9003157c0ed47ff8f36381a3fac37306d6330c70190b31bf51fae114827c8fcb156c6fd820d06da4b549cd85948fc3156c2ce9322862f103418b47cf80fe369a387c7c10e1d1f2e008803c8f83037c12c83731fa91efe1ed8cac8f7b004c70345c787b637ea215c0af0aba41b436d86f10b8e16742158dfe8b8f0b7c2ff855d049647ec2e384010cc21ef40d48df304ce0be23dec5ff0aba092c0ed86db0e4643e42cb47b78bfe157412587a300fe01f40058df31bd6434c0ed82d104ce089c36d82210de2166c2e447a38496444ca0c81a91bde08ee11d8df28a2315743d18510885702e421584170f4e1ece8ce8dec8f4f102c03585ff0aba092c9718df3035241b486986db225608a437886911bde17242cd947b07b637ec92a870f998607dc6fb442b817238043cd8dfd0f4e0c4420585ff214e0f1c1e4859b085647ec38c870e8f4f38043cd8dfd0f4e37ac0c5818f0f5b37a43d5c49f1c091e9e26c8e05032649446f447a38002002c80a46a981020fbc354479fa406076a3bbc7771bed1e6e3cd90970ab60dc4127860101be0fc403187a306b21bf48a387170e321c342ca85972152173421792690f3e45323d1c601049e037c2ad837107e2018c006835d0dfa) (ReplayFast.packedGroup 6 0x380c3f28e09200215ac2b28df1055a37e413782efa7ae0bca155c03d1bd2007c01282ee841b00b41558367041a21aa177d20d01e637e48cb82ad1be1083642a80dd005a0aac1b3803d1bd2064c1f9820d116a330a106c02d05560d9c1b48469016200f46f482511c060e0c6fb8ded1bf600ec1578df1055a08346fc8e0922fa4b74137807f05e604441688df2855f09448428df300fe45f2155c0b1007a37a401580cf018a07946f882ad1bf237dc8f48dec841b0da445a82af198502c601e8de904a203d405883ed0822102c2028e051bfe38040c9808101ba1a12058c2ef10aa037401680b106ce1564234803d1bd2094407a819307e61a1403e889f1bd637c408682528163164c8638697116a330c0588df1055637d47018383041a37ea155c4cd04be266415540b1916a330c2c990c70d2e1afc88b836904a21a7c3378df501621332337c36904a219bc038469f986e19be00281d88b2700f46f485930b93064c42a4593807a37a407a8144899b00f46f4805f04a203d401684cd04be098412e8df11bf237cc0c8807f231a453406e8e0110ca0d9c2ac93d50a231af477a44cd803e0094251c89101a10ea62e78df085572a8c704420da4aa381a085c6c30daa06a4030c2ad03b100f612880f5005a041c084810b1bd601f410682ab007a3824131826f04d209b46fa8df91be637c442182b900c20ea46fe849f1c0a1a7c6ff906707f2449a1d4c20d007a38241368df104d237cc0d48251075220b40ed43a9841a00f4704826d1be201840838deb04de37e41348df3057206a41318df510860aac067807d04a203d401686d30daa4544360914d042205641fb859b075100f6106803d1bea097412f8df31be2128c36984cd0ab241b2266c4a30da6083401e8df504be37c412e8df303521db4106803d1bea097c6f881071bd609846fc825d1be60ae408482d50b6e43749308e051c0e198c2ae8b848947041c6f5820d007a37d41308df904ba37cc15c825f1be206a415580cf04a203d401691510d8208440ac859b0b3a0ea626383c71bfd00f601e83598ed637f201ec03d1be222b4661805d020e37ac106826b1bf209946f98843018603d41ff90e702d606646f6403d90861dec7028401055601840838deb00fa094437b4011802200f2157c5111c0d0aae0838deb031e0ea2106c1071bd6128c6fe820d031e1eaa106c025003e0abc0688ded233a0d6470485931bea0fd406982ab1bf208346f881071bd601f43d183591c1208344248df089470d647048025003e0abc068820d1be209442518dec802300441af44a381a6012c8ce84a18fea3f546614359855637e417c8025003e0abc06880d3055637e41068df100c2041c6f5807d02160424128802d0cc219bc33886331c0a063c1ac8dff07f2132c1d6c6af0d9613ca1acc5a515f90abe1068df107560abc6f981a907da041c6f5807d04a20d646fe841108263814704818f1092444a1acc3ad1c0208346f883ab055e37cc1f68061020e37ac03e825106b2382420a840f1c0a37fc0c7883923410d660d483ed020e37ac1288019007a158436d87cf0dfe063c1ac8e05060e10346ff43ad87560abc6f983ed018a0aac6fc820d1be2041c6f58251004a10148ff84071bfa38247028561031e1f3a1d5c0dd05df38046f691591c050abe3bb83ed041a37c403081071bd601f412880190d5e1ac48a686b30d8a445c8a38709055e3824177840b080637f470085610f960d661f680c506b21cbc1b4807719850bbe0838deb00fa09441f6820d1be2018435786c50d661c2415780f5005637fc1778225056e419c1d4c77b1c090bbe6ff8e0907da01f412880610d661c248a691470d621c642cd929b05de132c7028411080e37f47008561060e17241ac841f07510bbe1f6802d00320eb41d58307060a0f246fe8dfb069e0b161c18e02855f0fb407a802b082610542078dfd1c0a37fc2659067060e1e9a155c20d1be201840838deb00fa094407a802b031a0b1437d87e10d8a0aac1f68413082a103c3598dfd1c0a37fc38484cb20ce0c1c15c873707590aae3f086c5058a1bec0838deb041a37c4085810900560aac2ac923d1bfa0bbc1578df285df063412880f5005a06a415c87cf20da05641fb86d3098e37fc8a883c70b360842157d3e50b4e2eba155c025003e03443f086c5058a1bec0838deb031a08346f8810b021203d4016802b1426128c1558dff158e4f948608df3098e228a155c02d058a128c37d81071bd606341068df10212042c012801f01a2284c3f086ef0d8a03d401584a127ca17e46f986610cda0ae4177863302b20abc15584cc894301842cd84a10c66169c36f44a3858a1bec0838deb00fa09440c6820d1be2018401681090216009400f80d114261acc38487e10d8a03d40158e0516a237fc2659067057237cc9f285a70b3618cc1d68307094637f25a8cdeb158e2bf626f83c6958f01842cd85a90dbf1b7c6f94a13958e38141fe83f91bfa37fc34fca130d3d2b1e24f8dfd07e2380456383f71bfd2b1e56384432792128431947e1858a1bec0838deb031a08346f8806100fa042c0848251005a1abc3f08e0515fa0fc424f8dfc95fb0b140838deb031a01f4128820d1be2018437d86af004a007c1f68ad58f660342563c5f30bee1694425c66d0c651f861f983fd1bfa48f443593de8df7)) (q (ReplayFast.packedGroup 6 0xf41f683ff07fa0fdc1f88e091c0a37fc70084d9078e1694319866d0a2a1a8201ec01f004a056c702803d028a382420a80d10f6637b40588dfd02ba37c43fa8025003e0514704815b1c0a1d8c6fa804b198620b47854145807a056c702801f002237ac0a28df5229238040588dfd02ba37c415782511bda012c2504145816237f40ae8df102b6381401e801f004a37b402591a719861f04700403d82ba37c40588dfd007a37a412881ef028a097c704856103be37e413082671bea37cc387906d1c021b6c37f93210ebe37fc84e8dfa828b033c0ae8df102b638140588dfd007a37a407a80af01ba210c7008df50556098c12e81451c1237cc35f85611239097e0ae8df1007a37a412880f504de09a46fc8df303220ab48cf41ef82ba37c40ad8e05002237ac01e8de904a203d426c8dff010207bc12f8e0904de37e40c8918e84bf07bc0088deb02b6381426c8dff098e05746f880b11bfa00f46f482510ac2077c9918df90b3a099c6f941ef819e056c702803d1bd203d405780dd108638046fa82ab04c609740a28e091be61ae438181ee82bb05746f641ef802237ac0588dfd098e136482e8dfe82bb012c66181ef04be09ac1368e090186056c70280111bd602c46fe8e0323621e1c0ae8e01248e42820f7c0111bd6043c086802b03de15b470441ef85f607bc66180b10efe37f20f7c0b103de37f217dc15b1c0a007c0128e01234e37b2157c01f004a034c06e80d1080e3802106d3b924c5056e0ad8df1007a37a40c980b11bfa09442e78df51bee210c0f881e9041a330c6f7803900e21a6c157917d0dfe1564a0b420d83e2381c1ba8cc282b737b41ab8df5016237f41068e090ac20d7c01e8de902b60bec2b282ad15050d7e01e8de901ea09741308df31bf20ab4288951c82b700446f5815b06ae48546fa420d86ae37d401e8de9032600446f5825101ea098c37d820d0d0a0ab46f68df901de0bcc0ad8198841b00446f5802d005601fc0408df3041a37fa085c56102150d5e42182fb807a37a40c980b11bfa0944177c82d0215083620785a9044a05841e3410ba4be3fa41af4011816237f401e8de900be094403e818b041a37c41ab8df505de210c2ac80111c0a0ff435986ff0bc900460088e09094637e4338802506ae37d4085801f007a053c016801905f63f7caa444a386ae15ac6fa43578022382400f802504c61bec25180111c1200f46f4818b00fa02c46fe805f04a20fb420784090d6637fc70086ff06ad0bbe0088e09007a37a40c5807d016237f402f82511bea210c26686b30dfe0bbc20784091bfe38041abc30710720d5a177cdf5108600f46f4818b04a201f402f84cd0d661c6c3559151041a37c417782ad1bf2042c0088e0923a638142c98df305f208346f881a9007a37a40c58251005a198427984c7099637fc1e3859b23c9164e01e8de9002238246fa810b05de08346f882ad1bf2474c7028025003e0344421818b04a201f402f84cd0d661c6c35586c101ea00b42c9866109e6131c2658dff0b520f1a2c9d52d05f616a415b8692899b00f46f4820d1be20bbc1568df91bea042c0088e09016237f41fe95fb1c090bbe6fa810b016237f400f8025099a37d442182ee8ad7042c421820d1be200f46f48735016237f400f80250999042e42180111c1208346f8803d029e49146f4818b016237f412880f5005a033c13782691bf237cc15682b902160bbc0ac83fd07ee0fc42638e051bfe38041e385e922be11a48ad4011841a37c401e8de9031602c46fe82510ac20ffc00885cd1bea210c2b582ad0b2637e22e6c011016237f41068df10ac200f46f4825d113637ca008c0b11bfa08346f88561007a37a407a801f004a004406980dd0aca034470082ad080e100c6fc8e051bfe474467c4011816237f41ff820d1be2158401e8de9031601f402f82510d621acc88b86ff002115ae0588dfd07fe00f46f4818b04a201f41068df10ac244c22b2c0b11bfa00f46f480f5003e009406980dd01a2380420384031c0a42c46ff420d805608342b288431bea097c0f24565841a15ac01e8de9031601f40588dfd04a215947048df703e2381c661855b22f11596106802b0ac915ae0588dfd00560ffc704856584da0792106c20d1c0d0bbe01e8de900fa062c07a82510d0908360a780b11bfa00f400f8025041a09b417784cd87da0fc456a42ef807a02c40a7820d04da1bec2ac803d1bd2062c03e80b11bfa09446fb81f122f2330a106d24529ae15cc3168110816300f46f4805f04a202c41068559099a0bbc6f8856f1c12381c2b28deb00fa062c33786b10dda1c642b58df90b9e37d42ff827f05ce17322b5c03d1bd2017c266820d05de37c42b28deb0316094403e8e070ade38240f185710ad215640168019003e0094015876927ae15aa337c20d05de37c40f1801f004a034c06e80d1080a38022b5c2fb0cc219cc2e684110de2034406986b28acb0434087825285df00f46f485c9005a009400f8019007a37a405882ad1bf209441068559099a164c1778df505e63f7c3988e0101ba1f3c6f992cf2a910bbe106866f0aca15ac12884cd0ab200f46f480b1055a37e42c9802d0032007c012802b05dd19be42184cd007a37a405882ad1bf238243db8e068b2709841338df51be6210c3e744cd841a02c401e8de9005a006400f80250056) (q (ReplayFast.packedGroup 6 0x330c0038de90316064c6f58e05010a42dc06e8e08809700f4001810f1bf900f60858e010172000c6fe806b007a012c6f8824b115a330c4218011017a37cc06f8dfb00760de40ee917d0d220204005912b1bfe076420592e302ba37e206fc0bd1be6021c0858e010172000c6fe806b007a012c6f8824b115a330c421805d0612077c8a680811bfe102c97180d11bf209a470480df009637c4424879883bf02f46f98087021638040018dfd00d600f40ef820f06ce4b8c0688df904d2037a107c0cf041e37e4108866105f1084601e804b1be2092c42188ad1986017405c80031bfa102c6ff80810d661bc40858e0108263824300910b044e033c05e8df30b96380c2cd848b092a5722107c03d009637c41258843115a330c02e80b9000637f42058dff01021acc38d84111c0a104c704866309e237b42849512817b042c70080b9000637f401e804b1be2092c4568cc31086017403f81a90f9e4c9c8a685590dca1c6434a81dd1bf60c240ef835527be0d9c6ff8e09019e167430080bd0422172c172921d1bf1077e4568cc30216380434a81dd1bf6000c1628dfc83bb00ec1bc8814821702e40018dfd00d600f40258df1049622b4661884300ba10140858e07002603441348df300fe07748a687cf0d2a156492a90a31bf5077608580031bfa01ac2028e070026034413781dc8217381c0858dff010238240018dfd080a02e401e804b1be2092c4568cc3108601742ff855d085637e40ee83a124ba44c417386e704fd07766fc810f832206543d6410b800637f445385590096000c6fe803d1c12042c6fc80b91be2092c42181df1065042e0018dfd080a02e44568cc301bb10ac70340b99c060fb40018dfd00d61f9470480b91c0a0fcc1fc8e011bfe0e1c89c83550bba46cc6f640b98006056a003c3590007001c05c80028047004409f887a800f22b4661803d1086012c6f8824b105a037470340038006019c01183f707fa37fc0038e04804700f40258df10496210c1774007821e380420388ad198644e4003836906de21142e3844e800f00f40258df1049622b466188431faa382470382690abe37cc83686db22561bfc348835b000e30da001c10f1c0200f40258df1049622b466188431bd2008c2ac810b1c12381c009837501ba0ff47028ded0a32000c6fc8fa3216d0516a1b942c80070ab40ee86d72256431c34893d5000630da085c03d009637c412588430215008e01e804b1be2092c42180231c12042e1ff810a8047043c700803d009637c412588ad198609c470384090abe0dd43cc917b22ee37fc7028ded0a32008c6f9906d22561a4492a8e031bf60e2c1ed844e8047569c78185a90046214c8ea9408821f00f40258df1049622b4661884306e60fc4416867e809700f413888ad1986043c1368e09028a380402581ef8f0e37f2025c1ef021e09b4704803d028a38041358df904ca37cc1238843115a330c703837d041e078c6f78355009507be087826d1c1200f40a28e010c020fd41328df300fe09ac6fc8247018e01a442188ad19860da41078def03561ffc6fe8e0710aa22b4661805d00220654406872700661c2c0f7420f80fe017401c8229034e01c434886990dba1bb4107916d04aa09ec17185bd0e4d051608782651be609b4704803d108622b46618e070bfe1e146f786e904aa166c2ce86eb1bfe1a543df92551bf5012e0d5803d115a330c08782651be609b47048247019e031c03480111bfe167402592551bf601640188309061e37f42da83750ab6078c611410f80d2043c70091391bfe097c0a28dfc84bf043c7008069080a097a0a2c10f1c0201a40a28e05080e097e3de80d0828b043c70080691c0e00f44568cc3002603442048e090ab6093c418917a821f01a401e82711c0e004c068825f021e37f43cd814503c9097e703825f06ca37f212fc55907da22b4661837d007a1e6c704840f1bfe461c8a3870d100a14240d08dec84ab09243f5403d807a37d2128c373102900f601e8e06831f01ac068802906cd00f61d4803d002615742af8e091bfa098c8eb403d915a330c01e806900d60eac6f88dfd06ea37dc0f98def034a00e403886910dea44ac0ed80bb06b900f601e8e090026094412a8df10aee063c8c980d11be60eac130807f20da37e436a8e03091e1f948648e0484ab0944009919706ca37f40f38def07560952128c251075109564568cc306ea00e41f68e6a84a300f470488ad198609640c791931be60eac836912b0d2209446fe83ff01b909464568cc3116622b46618071007637ec701830907060d9a0c7c259002622b466180cf07da0eac06e8dfd0e6210442058e011c0a37fc2fe837d0d5210bc0c78195035237ac6fc8df305a24c4c0d28dee81bb0dd433f403d802622b4661803d04c6380406880dd07da104c20784151bfa37fc702918701021bf48a3911724b200e46f781e71be24324836823b1bf107be01881b386120c446fd8dff06ee15f20aec2ad10f5056e2478dfc828b38242078dff082a381441c83070102018c06e83ed036637cc12488312251043e6fa86031086104c2058e091bfe07940d581b31bde4bcc6f940b18a5e1552025c0692a6e37cc34c86ed0d221c9402e801301a2465c136826b1bea38246fc88430bfe0fec92e827f05d6095201ec0f31325004601680b11bfa00446f5810d021e) (ReplayFast.packedGroup 6 0x492c93f469b8e7e1d1a34ccff509ea490234bc5d305311a5617288848d2728ac4bd811b22ce2dfa342d46914511a0628292f68cff03c48e0406184ae01821ebc37107ad19be1da95ea8b9300ac2e445c78b8e440a336c3f7281d01d6284807482bb19340ae400581e600122f8c5352b7517b620192be8bd70e4434045e58c96577a2e7c07b1c21173622e95aa87c3039c1f043fd87fa44822e5c3f529b9172600c95448b8f4fd4a6f45bd849244622dac71d0401165e02a90f48b27092c4004411843a083c20880cf2a0a0d9a2bec4d9218115b613485a924d515ae19c83e28acb0c2489642af855e440a2aac6530c324eba29bc2f5203114561a184e90a9e18b42998485250e51aa288c645287607a49f444f3a58a1efc941435d86ba11fa278c34327511336092816e8417082c4d244a3aa9e27345b59317159112862508cb90b8632f2250c5bb0b7e32da217ccbb198216e465f442b8c9a12aa208c223043a14d40678366846f024c11b43ff8bc6494a1fcc5350a7208921f6c10905410eae12282d720bd0ea629792c700890e86aea861686cb11f4162435f8a3646421aed2ad0a390d6e07781a0862757b41894359895603fca8041bd843606f202bc05708fa437c09a426b84d607921abc1e70c210c3e2329298860f31142a3404b809618b454342fba37616ca177c64d23ed0b8e08d812113a90b4619c8556858b015ca2d8350855f09ac17942ab8186066213fc02b005e4c3494a835082fb05f413ec1250236254a13dd5250ca909968ef867684bf0b841768b9e84a309441f893fc84ab02fc0cf423b840e45ba116c54f244614c4789422b833a3de210ac5d3248d084656f8b468007000c6cd82110b1e162465342119b3632cc2a08d9b29f1083e017821d044609a42f841ef8a7a012a0efc2d109ad077693980592445076e2e9867483b30a14aeb41d79d8631049429399256506ce2e888068357175c90241a3868a12120b6c0750c762c5203ac16d00ea46e20b6c6370c762c820aec53729d901d631d86371642195c31c863b00ea05742ec8b1880eb18e431d859102da2c5431a858b00ea4fac43a40758bd617b42c8801301a2004c31d8ae506c212dc849807482db004c63c8c0309fa48a413793cc82bb4f4463e415b8242046c504410f8242046c4ff4007800e393c71d82291c85042e7838ec10292368206fc69d0d221b9c39695a1083e09f206ec45d2b7d02f6149948d24e502e610a85b280970ee42d9403d87c60fa4011c0e70149004613780d0801f0f7c4dc400d82da1c8417382ed11fd002615686d8800f001c7f8822d1f71001e117822b1f610016131921e800735146128d4f186100066f68001000603bc6fa82491be6093c704824b1be202ec4568cc3000a21bc3484005800603bc6fa80051bfa00041258df1104e2162002c001049237cc1278e09049642546f84001800600040028dfd1bda46741f98854800b000c1f887b2800300146f880010006034c4568cc300ba37dc6f681e9233a03bc6f794fd1bea001c00482b5001a27dc6fe8e07104e180c348886f12d900360048001000a37c40038003115a330c6f680ef1bea37dca7e81e91bde4674069805d056a27dc70390950c0625b2004c001000622b46618ded01de467470191d31c121e1c0ad4007915a330c0038de9000637b4077919d032638148e9804b03de3822002c8ad198600146f781a50006034c0618001001e1a4489581d900221b740048df510f237cc0ed80071bd2003496781d7031637aa008c0051bde0694007869122560764000800301a622b4661805d00460034393400f800a37bc4568cc30072000c06980711bda23648ce4005800603044568cc3002237b48ce80b90d2207746fd80050db6445c37f800f00fe02046f995e31bfd003e4568cc30006001c6f48ded233a380c06993db1c0a123c6fe837323da0942002c003115a330c0078ded233a02e434881dd1bf60164002870b01de37d40008e0301a6076c0ec8559004600f47038dfd0f6e180c0d9838327be3822002c8ad198607746fd8003018202fc00881a3000a00c412883091bf902e600088ad1986003c00180d300ba44ac00687270046443c11d400f801237d400080071bd2000c4568cc3001a003c0c98e051bda46740258dfd0f82474c704404b800e17246f4400f801237d40038de9115a3b4c661400d80fe01f46f992cf1bd5002644880028003000c025800301a622b4661805d000e37a46fc81910002453436a9135001237c41568061001e4f52004c0071bd237e40c888ad1986017400180d300021c9c34880091bf6003401980391bde06ac00180c3018202fc4568cc3002207942ac803126620c246ff8dfd22f6381a006c0071bd237e40c888ad1986017400180d300021c9c3488ded01724672000cdf9000e37a400180c1002201fc040800b1be637fc0008def035a51246fd80090d2244ac03087851be1002600188ad198607743d940018012001c6f48df9000237c41568d110dae431c9ea4001800637b48ce80f1115a330c03f8df3001a000413880d3210a1564703860306fa01c434886990dea1c5c4cb85970c26423c3f440b9915a330c00180d311b201c2025c8911be900f600180d305dd001e00881468007000c6fe803d000e10444188e04800f012c6fc803d0172000c6fe806b115a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c16b82db02ce3a140338227055614640cc90bb24b60bdc76d80d301de33c4729800107e23aec01a818d049a010c8a780f91db1037e16b82db02ce04cc33080df0556496c12182f71ca5037e16b82db094e01040a881671e4d010608781251299002616b80a705b6059c09983830cc20e2409c80092a720bdc947819904de148c02094670b623a6c2538f2702a2043c4b08f671f4216747cd400985ae029c16d843b02ce13ec09983830cc20e2409c82270012148c0cc80d301d2038c0778e5304863a1473e8ebb1db633c4000823d049a00d475882ad23021adc06f4243894e0b9408d86b0847b3a1473e8ebb1db633c4000818d00be093401a80431db203e4670914f1dca0fc47688729200103e61e483d10d8e3b32021c3cd07bd002616b80a705b6059c09990a10082020ca33823d04860f8407384a301a2002413685b11d363c9c7c18f9b1ece3e8415c859d02362432004ce9b1e4e01f407c8efd1f063e6c7ac8f8f1ec2017c18280430011128e09993ef1d350e0e09c82db0706084a1f9c3f707f63e547d0923d21450f7e1f7914e87070e2427e82d705b60e0c489811b07bd01c61b4807087bf13f416b936315990e0e27e829507be0e0c15243dfab9e3ed21c4c2d7014e0b6c09c838907be128c1f989c7138a129c8b444a39f6a044ca629167139e423c4d3443b85b604e410943f3aa9e275c4ea82e322d10e2621d83f30f0627443c0838888771e3c3c6838914310fce14a821309fa0fcc5068cb11f69102e22e90a508fd0fce9f8916887bf1d0c45c874107e6233c1c4c64b09fa0a1e339816f8cee449433f93328273029c16d84b9096205bc09c9291142e058c8b48a0a827305bc09c84b90962029c16d82d7050e553c1c4929116d90e2608d954f251a45a45ba4287850e0494253869502a22532143c28722ce240a143d28d22d225920b7c139096212e405382db05ae05bc1438125251a029c16b80b722ce2dd2143c2ff05be48a41c18b6f21f631520b7c4b905b612dc25880a705ae05bc50689c51416277c27e91670caa22fc31c817d2776056c141c5910cad05be0b788c10d8a271a0b7d16902c64a349f8812109fa22f487e865702fa1644ac74139896212e405382db05ae04e44ea89dd153a22ea09cc4b10272520448c8fd3169504e625884b917962ef40b19168816f116498c40a785b60b5c113816f02720b4405380b7138222ec14a82e3054902de16884ed016e4a4414142139fce066428f40b7977e1b2c49340a782720b5c1688ff5029e0b6c27680a7016e046c35d8695094d02de05b84a702421a5450640a794ce029a05bc8cf0d2a22e2053c2db02de0b5c09c82d1014e12dc7fa84ed016e0a1a0b1c1630236576205bc13305ea0ad456f8ebf016e058e4ac8125119902de75f924b1e023dbc0a48163103a3662053c2d702720b4416d8ff5249613d492184ed02de119421d84a90a3a3f9c28f92f9216a12b4a3d864d082e429405b816306aa084cac18019088a16bc053854f0b6e09140df8389050e553c2518605170615fc5bf43898712553c2518b7d22090e261c48e4722ba2e121c4d15d17010b4625886991f6904e609c82d705b605bc31a82270caa13b41688be917164cd45a342d195be0bfc4ee90af052a0a9408d8924827305bc16b82db09da0b4409c828709da0e2436188ce8713299c1c1c11b0d7504e616884650272137c273816f05ae0b6c2768383071212cc1ef850d022a25ca1efca2313a227bca3f89fd22ce044c9538bfd14590e2655792b08707139c276838885a3119409c84df02de4a44168846509be139c0b782d705b60e0c17286690c3a1434510936512e10b46273850d17a50a0e16890ae82730a0c948828305ae0b6c09c84e709da14344b9811514450a0e16b813909ce05bc276828307131434652428385ae0b6c09c84e7029e05bc1c1829505050e0e2868b7885a31b848b3428794762e2ca218c7485070a0c4ee8695139d0a0e152811b124a1a544884211a11e540a09cc46509ba0b6c16b924b095e12a409c868f0c66084416b82db09da0bd4205806b02de119419593c928f614bc29a835509660e0c1c482b5033a0a0c69c800d20223afc80c8dcd02fa15fc9e3421188ca0b5c16d868f0c66058c92584af09524a6416882db033a05bc15a846509ba0b5c276929902c60064347813905ea492c25484af098a4ec4a1f92a70d560f6c1ef8d391ede01dc34d91ab050e09140df8211247a185434e421195be0844380866e8d3b2a14847950685a30d841c382d121d113b628182e98c9609920b7c2d70c8e05bc281826482df191c16d82d7236e531432d92fd0d3a05bc174829525d20a9409093f107e7553c45d42e9a2ce0ba4506954f13a90ba608d86bb2a9e24620b7c19d02661b5c4e2890316de2d2c5ac87fd16d21fec08d93670a26143473c82ff02de46041f9842709da0ba489946d7894e4552365c11b227e4f2a362c29526d91b0ea588a0c8d7f3a7c93d8efe85a30ce4168824307d51af6192921885070a0c30846b9993232746088ca48d63049448c46af824a22ea337c2f5056a2fa456f8f6e894f129c4e281211171129e092811b120510ee337924309ea147421d84a68d573ed40ce82f5001a3dba255c64721ae12aa253c46524fe492c25346a98636486234fc52f0aa24ae4961469d8926) (ReplayFast.packedGroup 6 0x271a05dc0a700120b6c16b94c50176283c62791b717fe1af40b98c768177531405d89c916d20494153d511054902ee05d8a0125b245a205dc0df22ce046c4a7408b81f2002416d82d701162d3c4ec8bd3298a510c5d9408b814e0b6c07c808b1796275ca628bb1054e2f0c35e80ba854f022c05382db01f22f2ca628bb113ae05ce35492ca811703e41e883e117ca022c097c289039a49cc097861081170f4407c8bd907a203e41f08be5057a0b6c17b8227215e054441d883d01162e7414491850c2211242db817309a22fa20b9c64b03b21d5a045c0a101f20f445ee83e117ca0b6c15e82f7044e42bc0a88bbd0b06028407c8bdd0a4e117411390af052a0b0415382050a8a06fc18d84850512044c122808b02e50f8607c82bd07a22ef40508bdd07c22f642bf93a506363f1c8e48b9c87c30b6c07c80a1057a0bdc11383d1215e05445de8bdd02ae2e742c384250582181410285b70b724ffc5f143d185ae0b6c07c82bd05ee53145a589190607046c87d42f785ee277215ec2db26aa1abc8b4423d82a24aea097c2db039a4b2c30b8123025d028600480f9014e0f44181864d044e08f48578bcb052a05440508bbd057a0b7c87984e7189619dc5f440a181f20f44113823d215e0c0c0538bcb02a200245e980a117d2089c85782c1040a134494985b70b3a4ecc5f140a181f20f44113823d215e0c0c0538bcb02a20a540048bd3107620f432682bd05be440c33b86751e6a2f9427385050b6e178c06884d317c60e6c1d18bad240e02841f48b9d068610945ec858d0c0908f607c83d105ae08f41f0936315950f868b3823d8606046c05380f907a2259416b891102a208f21e8c3e106060f441f790fb0226049408d94cb12310fbe1f091670606002408981250236532c4a7811329960c0c08d812507c246dc16d83ef239224aa1f7c11329964fbc4ab875b2a9e3c244ad43e186060f4416b83e10226049408d94cb12050f86a62916907bf4d8c55f43d186060e2605382db05ae5314020916726c62b02181c0a705b60b5c18189c713ae0e0e99a89b0860b2714aa78a0c86070b5c16d80f906060c144e7933513790c168db82d705b603e418194c507060c149aa89c487073fcc16d88bd118a51f445f4305a6aa4cd44d7430393ba22ec9aa82f7a98a2752171c64b06121a041b342ada06244ec89740f981f2299a155c4e116c9094618182508487163c2aa41679e5238ca07cd08f05b603e44d4811b11cd0506171891881f3050408980a705b6059ca71824301f208f2121c2ab0c96002416d811302ce538c1218a0104fb09f417f424382420b6c17b82ad04850bde05382db11810ab609082db1fe6538446242ab80120b6c155929114450aae16d80a702820ab484782ab137d0ae651a9184855b553c50c42ab89d64cda13ed34b0a19094e06b92d2847b0c048ae82c104e206fc10294750489059e0a082db047a059c17f954f05be195c32a863904a6163ca3489ef2206279a129c9e5145a28942c891030d09059e129812102ce08f44f982db022609f49538ff313ce51fc4fa427d85b63fcc502425385b608f484788b6848727cc463423d82ce0504847811b047a23a412190fd0eca553c4be89750b8e47244bc4243a11e059c08d88e921fa3fcc089827d254e51fc4a1423daa9e50a45fe8755126e24ec32b85810b8e24ca0b3c1410012029c16d816712ba24bc46181510d2a25cc3b090fd12d5059e00482db211e046c4d9414180120b6c16b81411392046c483414185ae0b6c053811302824a7c2598167047a090c12989050a1a139c2758913277643f448542538236271c28684e709d627449dd90fd1395090e487811b139908f614181679386046c480414185b60b5c253413989d643e2097c3e10755040e13782f682034fc435d811b141903e60a8804081c7554ca1b40df82a2133205dd1b71721018e0358399102d010e0da82a104a5002605382db05ae089c09c83830cc200242e68fb5025e378c537802b004a03fc081810100c63bb402180df1e4d010e02f92350b9a117428e85231e9213ec15593a124b60bdc98a80d301d2387479e8f311a5609340c8803500863d1c36383c9240e453c67083f11ea23d1491e836680c70b6c11380a7027200247da8de300c60aac1c186610b9a04bc07f80df0a3a13ec92d82d705ee08f40158a6f004a4e84074931500fa040c91a845d0a1253141d080bb01c603e478786c70792481c06e814106ce000cada904920ea402c7398de520fa093401a8ce082830b5c08f83f92765038e2fb8167085502ee0698661073602ec351920b0bee169c08f40bb873608f403e80bb1cda382c66e8e731c963974733805f06fa050205dc0e301763e2c12183cd0e5a1a9c3888429085a0df42e0907c84874114126900881f3401c6eb907320de01742e540e3847a03e41f780e2847b06340c58f0c81c73c5c6ee907703160fec0714167a47a17da07cc07d01c637746868d931bca0f3402f86030d15038e03e805d006a453402191351e2e4114804918105ce443206fd0a10815018e7da85cd025e040c07f8025246a117428f8523213a427c1f08063093a428ca8a852d0aca0f2421882471dfa3e6c6a18e3100be062c1f9939280c7117425582b51ef100261c18661071204e405382db026610ec27d800900ce127c06f8ed11d36)) (q (ReplayFast.packedGroup 6 0xffc1cd845907ee133a2afcc1f26164eda1cbc2672a3e0e5c872455597222b9417082ff172101969108065279d134620b83d289870e8c88a44ab802a174c30793f9268229942d6920d0c4e076a253c28927f1128e273918b05be22121fbc4e700750fc643190a707fd0e5e314955d07f2489a12bc25718010bbe3039463099d095e22c93531261094682d905509963d0a0c8c0150a5e0ee42d9821b03220f7c1a3922283230ee429785b3059a2a1a04ec09d07cd05161a493d3090903560569395009e1212066d58301ca0a3a065d2a309b9030600a91ba80d757845fd40698bc6201a033c327171d019629d955680c7192c02dd27f24a24ec201dc5e327710086281918a803f3f7425f86290901005600a8145019627cc3b3401581aa033425b884f146a01a406081a10076035406580cd00d6019425980151a7a351c2af93c310d900560338149019a035425980630182068401d8145004201ac032805b003e005409a82ff06024a3474a8e990322095cadb873b07e21ab2034c0d500d60194251403b80ce0084060806b00d2019425381a11eba34c40a48e8907ee3d7c1778f5b00760942177cdc10199060623e959080cf060406580d5019a0304033801f002a12cc25b886d034204d40908e78830327cc0a2c0d5019a12cc06680cb01aa0bbc1cb876f018201ac03480650302129c0d08145029234f4698855f24f5129e06684b701a90e5e06a84bb01990bbe25d88a0830303540668181096e213a0c0c0c10a120684034801f002a060409a8e888303030428481a100d6007c00a8181026a3a520c0c0c10a12068400f80150abe04d474f414580d601a40338ef11df2157c77f40d5819600844298145004227cc42d40cb81960354a3081459ff2211c01087d328e6499206ac0cd285a12dca0894e5109d032e066802100d601a42bb85b701964fd4a16941109ce507c42f84b709a1032e065864927d6035432a863b0fb90356a1486550c761f9a066c14500d601a403380d50196192418e40cb80d201ac2bb80cd01960bba06ac555028a2274035806500420e5c45280cb019a17dc3b3806300d2019c17c87e326ce0b9c3cb904b1fb23c3481f8db30b823b1c06a8f83030239721cbd3bd094e0084429806500d60e6473093bd00d601940108853072e22743b380671f3e55a4255888f067a3faa253c06500d600844298399072e227406680c10342114419c8f9f0956223a0a2c555004201ac032814527ea214c1cc84a707ef105c289884e828b1554010806b00ca16740a2885f114a0e5c1cc84a710e2130c30687bf07ed05162aa806b00ce05142d343f7818206842aa802100d6019483f8d431f2a3e6c7b583f71e15169e94888a08b3b00848e18853094e169a2aad0bf0aaa27cc44a852700ca018c034859d28b207f22cec89500ca01ac010885b072e0c6c0df85488aab27cc03180cd018201ac03380650b3a0e5c1cc8339082e155422885cb0c064be4a1b84fd249222c43e185bf289d180e2ce855500ca01ac1cc83970672030406692fd08a1172e97e88aa8aab167425385548b4f1fb432d459d93e642fca304555818201ac03481a11ec23e542af8f9e8a470b84ab6908689ab3ffc0c444c380d601a43a444ab8b1615fc45044a7888a4bb2031c0630986129c41f84ab106a4fd441787ed0cb627cc41d40638986205c255883500ca111403144c3902e12cc3a7881f094e20fc4409355104512ae253883f0956130c27e84d18a1a213a266c5b90c09130e97c84ab094e20fc40b84c31076192c32b85850999130e261940a899b133441744ab902e139c255920f107512ae255882f094e20fc32484e700d601a48a244cd80d601a42c593e9105512ae31c84a98b0a1942253c817236e4a4441d44a386360e52169c63305a6565a250cc150b1a32821ebc3d71bc2220c832449f98364cac53b449d8b5a16cc134959687af36141eb8dd088df32a49eb446daa2a11ec2cb443b8c9611043078611235219ca217c5250aa110b62fe8603201910a64d08caf28ca32f2205c08501a10ff6a1d835087f701ec0408e1887f31354206955c87eb423424243f385da2d521f7c07d07f90f8631983df88da11ac01843d19f4a3e642b08f628797108430485b713ee139c9bd418d889618520c5c18d0316064478f418d9dd2063477b4389859e1a3a06ac0d51fa90e0e1e5859e860b026494140e381c642d2024c0650092574a181c1c322b90bde23284a88583056c09288ca857b0fd4449413d827a0002124d0770bfe402211ec6750ec619da0b9c07f04924532094c0f308a502ee250842e816f19b48cc9526814f10fc050c61707ce0394045c3e702520f8a004c2db05ae002407c80a1016e022c4e78295014e282c51080bb1456055c4f682a502264a9ca3f89fa817728cc658852708ba538c24289ed06364e2a053c0b705b603e4237816301f20b6c05b808b05ae459c4e7408b811603e405380b7017605cc18182ff05c22c7a0b9c17302a225920b9d2bb11f502ee16b80b701f224449b28293159502de04582d7298a05cc05d80b7023652c418183de816f08f405b88ec847b02dc11e8902817705cc05d82db05ae5314323808b236e0af416088bf117a116439c8a1106364b2c46242c1a6aa4cd44e242bd857a4d5445b42bd84fa0c120b9c08b014e0b6c16b83890706) (ReplayFast.packedGroup 6 0x118c393cc41039e00c2082c1052b21114606180cf08a11c9625b939e8e4300641a4870d8e1a165e27480130a9e18b431385968e3b112c068471b843e097491743858baa1b1a0f5c38503d64fa238cd0d9091e5422388c4790c651c3ea0480988e1b004c2ab85510e170d24353470980261c0e01886a70e030ccc2a745f78aae0ccc2fb40e38a62038a37fc4430866034237ed28b14351bee35d80d10886185a203c50722be101c3074449865a181221bc4370892034237bd19501ca0eba2b4c62d0ad212ba37ac6bb0c211bc622586168b2f165c24246ef80b24c1a376c39b25051b9e22f86e68dd30e8ca59416f89fa05ba373ca8d23c51b969488a2c8dbb09dc8a945f18be23f8c46e46d788ce1aba364c535023d1af618d94388d530fdc0018c35173a4e5c57845a7896248d21aec45d1f6a12c41ae43ffa98229fa1fbd08f00064a4457942ab840e524212fc2ab159e0aac12f8b4885570aac17084e115e5076e994822280cb174c03281da811b190c0ec83f70c2d000e00194c501190bbe8ae8b62811b0bbc046893887ef110c354408d811a0bbc48a893105fe391c16f910312650bbe17783ff07ee2e7408d82d714fa12fe513817487ff0bbc1fb8fd316c50fde08a82ee873b192c93742ef8d920bbc4e989e3072f192c13e42ef85de0b6c1cb908f298229f21cbd08f183d0bbe0018ae905b6192c22e839729ce0bba1cbd4e714b90bbe13e8a7483ff19cc267860e80cb0e5c0324151ab3e19d2046c39d011a274c48a9367159d02360a893bd02a20e7436483f70dae07fc36482ef01190fde046819d24ae3e7a0b7c16f0ce505460018151172a12d41fb41518006169c1ff84bf02a244dc73282d714e90ffe35e83ff0b4e0bbc36bc937022a30c2177d42905dd0ffe36b86c9011b303460e83ff011a0c0235ec39d0d7a27922d3c003096a1b942d38c1f211e2ba22d3c5a7211e1b72372c6570dbb2e7436e82fe8dbf030c136807703f91b765b18b9d05c22bc233dc6490bc619ea36dc0c503311b6628280d08daf12d400140b7899602da365c01b04390e7616c81ff83fe41a400142e9ab0e0d3a0ffc6c905d207fc1ce84e70d96143425046cb8b165394609439da9ca30320ffc2e90d92139c32b850d182907ee0ff839d03f51b269ba80028d8b0494a6346bd93da50a44f5400380062e3c3628bf3226e1af2362c4750d791b0e07280aa8d7b000c5fd908f15c511b656794731229005600a846c87eb00541fa440b802a102a1f0c01507c10f7e00a83de8877005421d416f802a05ba237c01508dd165e00a8596847b005411e467f802a19fa1d0c0150741145600a85148d7700548d242fb802a0bea13fc01504fd1ac600a875c8d5f0054a7541ab802a06aa356c01522711aae00a94488023005400846a9802a1d5a353c01525091a7600a86c88d3300549eb4695802a56ba347c01512d11a2e00a95988d0b0054aa1466f802a3952336c0151b01075e00a81d68cd300549984605802a5482218c0150861180e00a8fde8bef005494a45cb802a464a2e0c01525c5167600a90608abf005492d4197802a065a2aac01524f9133e00a920c8947005485c40d1802a0342018c0150061127e16c89e488eb190c9734003800611d4a58812526c623a223ad4b111790a1e00a864309fa12e414344738a76517a214c32712510fde5cd942917390bbe73282d714f9000e16c800281bf037cab7400389da000a0a8d1371825037e0a78ee280d7423c577400380062fd40a889df15c64d8c08d892a8007000c03582ef04ae155422c83f701be279c21489aa87ef35bc9b18ae885df270c09293631579095e00a8f090e66440a035c25700060b6c17783f700d60c0c00a84590f5e3c2453c8a3f08530a549c243f7972a2ba414a82e102a6127a177c0150ff22d745ad8f0908b22d7c29394071579095e12b8b5917ea00241818a7084af002412b8c0118122a8453942578006095c00482ef29c20c0c53e42ef983e21444f985c718310896112905f0537099c33a407580ea195212bcb6316ba095c5508a5484af0b6ca4089c280d70c0c539400380062fc45ac8bf5171e01ac4ef815185b629c40e192b515c501ae0a892bb15c5000e001806b04ae0a6c572947312590a6e39c854322b9000e001806b07ee0bbc6008c07172229cc0e1860729b216dc14d8c0485df0bbc60e830714f50bbe22c82ef08522974183c1c3060d10a655b845926a62352177cb9514ee0bbc3038295073616dc87682df093e55848fa43f785b60fdca2189e087ef11641fb815108b2128c9df43f785b64d4c45e406b96b6116423981211201000e0018bf900d62fd214dd0830a8e081429285ae80d72fec2c5930515c5000e001829b1801000e1fb80030abe133c214859d29c230c40358a7d04ee070cac4406b88b245742a1806b08e9133e001855f0cae30b4267935e80d70b6c035455f983e2a7449843ff8cae307a1fbc55f16b9000e1fb80030537301ca148c0880070fdc2af829b0006218c29a83ff0bc64b84102859d210e169e577858b15e116765cd858b17390a6e1fb829b0abd133e8b481c300d60b6c53e429b88b20a6c267859d260a2e722ced087040a4c1446e8c26899f2bac1ff85e30736133c27393b885371164293859d053646fa2ced3b715e1157e5b0942916c50fde600855f1832))) (q (q (ReplayFast.packedGroup 6 0x4de23abc5350b5e3f8c2ba474f81e61d3a108c75704211d7698781f50de11d5e3ab8dab06ea40e23abc37b06da36b2214c92b085224c23aac04d213e1e2403b475185ea3dba3a7d583051d1d06928849319c91c9669b87251ee111ae0af846b077a138a04bc097201d119e23393f2876f15742ad8fd6841f083c1db473f96f62f541708b2c8307060c1be93f71b9d1cf66db904706e64102243c4870e77546417282e7157d1cce3e282071021187e840861e8e5b162c39f427b8d3609ec38a472586de3dca391d55f0a6a1744a2947218afe2ac21dbc3b70b650eee1dd924e8daf482436b4717a8f6557c1aa47018996376a37bd4031f3910ce30b8611088610cc00846d78a6a1a2e9d686d70061168e1aa93df25350f3e1e785a31d911a0601683508c3f30c45f6842118290f5e49b8929084224ba134c26912de107c49f4269883a10944a3423984d2087201bc2391c4900d601b80350001038607083d68a8b0d0c2264115822a41f4805860120e9090620e8c48817702ec1204455864a0fd6238861f0a89072e35d8616813715ec04d83432ad63c4c02883f50396029406280e7078e115230dc47f1ed2126ca414619a512194a276d28109d9184e13686748b93457456045c582be0c62033c32300cd15a635d86148a2b0d0c95544a38dee128a262c4c52a0113be860809882834dfc0a042c1825a04ac353415b8582056c4ab44b794c22eec5db823b16950906120903483f706fc0fd447b8686155a231c435223505be325816e81c714b407144618c4e15a213fc02704fd041623d8104888f10fc1f544358c961a02078c0f1245510b60018c20882314c438043fb80fa0fea198c46106610d867f18410857b093c15e427f803609fa18ec09b0a290926af4868a842341046db836f207507ae1928323127906de07c8656822b10b412440f984220c742c28447211e04542318435022a084422380f903d5045618e8585211e12dc21a8115088e0c7484784b7042250f427785c926f6139c1b0864d036e171458d88f726aa2c322e4caf5153a23aa2e2c211088e50142db864d06c212dc847831d09de04549bd84e7036e195430c859f0746184c58244ef91e22a7458344b78c36111e108831d0b16423c2c28b2f11e62a740eb8b0883d7004c0f5431d81f2084418e844709de0c7410884238846538a223c61b0639108e0899362863b03e439d8a9d088d07ae390940503d60c7421195e6847f08fc2e2416f896e05ba277c1d70d65111e07c908f11f10e4e27785852b610d0684786b283d71c94326839303d650ea08ac3410e2e161410885c9088e0cf408a8595136d045608a908f11e9111e2e484470e2d172610881d706831c5c2c28341211e10d65858a9d11e90d0684783410b9226ba1a0c3410636045490c88ec868310d41a04717a11e03e43a044ef9462160451444478b1616143a74435a99e28ba1a0c4ef0681108e21a8423088d1ace59985811675186e0ab82108b2b0a4ca4d82a2863b09b418e434181f2423c1a08b0e89df162c20cd08f0831111e91492772371108e2238361245213f48dc84b723fe12b220ccb09290226d21a0d48113750cbe587858b16110c7620485f4855f12cc241427b8b0209ea0acc63b0c722cba07cc0f902b109ee39e875082b30844396821100260564a0081d901a109d622c909a84e72c942c08b2282b354c4108815903af19341b084b308ba0d64a7141b788ca54240db415982b2084416c81d704e64ea418d929104f61cca139c27325221954847861b166e2c0c50d8b1284e7004c2e38211287a056416c908f25222b343ab915c83af176415791ce82e319341b0831c82b308440ac801303ae50ec0df93a9065e0d040b892b50a5a45744d3864d08d211ba0b8c21106d215642fd81590a82165438b943b27520c6c00985c7287a431484781bf042205c48d18271259a290c11b8af482e34b345218af50fb22c4c583817115a21d7411b82350832108c175932682e3290c9d18af482b3423c0ac89b51542263a0acd08f0026171c3aa85590bf608441b487610b2a2cdc57c8a4916621f7c3ed8ad70e3e1c8c31b811701261b04180954f05fe05c4139827505d6056427786b28ec32a849488a528ebb0bfc568475794a6070c59b47558422481c00985c70eaa423c9488b128eab423c84587551492263c2a192188eab1d540e189b48eab004c2e392190a8653ca390c64d2679172654e88b684231d742c48591042217248478b3a8b2f0d0c2cb45c98eae1d8432785c90eaa4dd402245c98eae1d8410880130eaa145439084e90b12004c6208031025617241fa831b211e2c9459c8afb25822c623b0c211211e16244db811511e91d5610887548ebf2bac2c28aee8eaf1d5c3aed08f042227cc575475784221d542c48211211e2c2c845944504f51d562c4858f0e9f423c597474783b207923a0c8f9022a26ea39fd4ff0ca90386070907b1b760ddc6e5473ba11e2c3a39bc4f904c91cd609980008e67423c5894211a9a20842309d3a9063609ea108c211000616442c78613211e2cca309c2110006163c00985e50bb24eeca7a84e70d76184c20b850f211e2c8a108d29104222a42388c54d0e211cc69ff91f90bce0efa397c6ff0c2d1cb614695ca8e53140c9d84463867a12f4009855708c611fa2cbd2a70aae04ac2cb446388c2) (ReplayFast.packedGroup 6 0x926911927300b20224185852f04920f0408e80450cf21244a9a869924920b7233cc40324461b1c29783c105864ac46239272878314bc04483a7086d09261e08fd10ba6183c1248610878350c41e09409081e19e23bbc7770a9e14c4297948707291dde911947a8e37190c3bb422185b2088219dc1ad087a1c6c3f5833b00a20faa38dc43d258e14bc38d47f98baa183a3fad3df246e183a3f6c2d9074b06b410e9313074a55d23f3c7e706da0dec69e47eb835a0742032c5d326820192250c45d066a0d24237434191c2081c488432f8fd6117423f831b01ba32549038009154a5034a7884a106820cbc64e47eb92e228849b38b2a8263005c01281308fcf3e241ba8d3a8fcb0df41b88dac8fc7160c00346958c1a1a523edd51323211a0600c86808f77544ca1a47b78186484a3cdc26121d9052674c8d4102923bea3cad5db11c11e06015801903a11cce39988a88ef709bc30842c1867a0b042a745f38be627da396c9e30f02287a391d5dd01a11c8625880dc8e171e6c54f4703863606fc05846e58b861992359cc4116ce1c0a0c1c18320d51a1638582c084b70744540825a8c3f06ac307461b946e04946374619952604944d145ef8386527209ec001027a08bc75a45699346046c47044558e422ae2198ca6f0661112629385830a8d0ffe2c1845487ef070c53f402380a2008a120c61f1942090461843418ef6305219bc4490d090cbe16c872284f7150432b858f07ee195c0db8541065e163c13d87612a610cbe0db85410cae0d0429a858f07ee17bc39642eb85b604da15ec64d28aa12ba09cd0410ac23f6a09bd08f0cae04dc2c5813913760af416b8a4e857b162c2a086b303860cba09bc6570b1e06dc30c8541026e09ee25e8002826f04e40db86192a6217440d9955f133a08143b081368463070c1184137836e186429a941d0cae163c13d8137272e0ffa09bc619079228fc5798ae50fa22b9c3ea81c3046218dc27581370cca143c17582bc84f72b3c139d4c114b904e632b908f0b1e15041fb858b0c3206dc09c84bd0c3504e62c7854107ee16042c5856902722b247e988f8827318642c585810b1e15041fb8569036e1e541dc83370ec2193c13d8b3f163204e413943378f6e0cdc37247958b0206dcad4916b0dcb52045854569836e26ec3b089b685e308542f282f10ad1186eae386b2897b174c5804337866e12f430d4619a99e0e4a197c0f9259a0a8c95a82910d920cba1f8d1ef15010e4e3b383f10726423c57c443b873608142d94393836e002430c83f10ece1b941c987950f762924982843b155616442c283f72b8e2aa23cac09302ea046c3ca8013087639944bc479585fe399416f8215260a2cca1c9c3f10ece26d4982876707e21e5421d8a290726164429a85e326f22792372c6e525221f6a21dc5d300cb10ec03246198ece0fc44ed891f02361d9c1f8936315ad134600482dc894f000c5f743f1894e0fc4268858b211e2bfa268c3f1260a26b4a13811b11d50fc625384d1211e18642c587670b1e0fdc0db86b3137652041978aa1149e0b5c564829505fe0a94172811309662d1495883f08c33162c8478adc89a34c143b3861906460fdc88281b7284e1f8c72384d10236571c47a44d1ab8e26da253c4a7036e1d9c32b80130b02163c26887e50ba6076400184370c1d1f96621876117dd13462c785810c9e13443f282932982235c14495bd03a643823f2c58f0b0206dc5d48761171913460db8afb0ec22b82253c6570b1e16040db87670fca4a441fb84a70b1e4a441fb8581036e530495a854309a21d843f344d18ba612ac307839b09a11f9e3278ab305fe0b5c13d44a7a9821d845ef84a714d11f963b386570b1e16040db83f725221d840db8b3f15b251649fc47e3937e046c47e47e181260e8c73447df8a4e151a1a0c58b06811f762ec86108fb72cdc149936512f9151e0e18546885325044a88321126107ae0f584288093012402692aa832357a40c846df84c61b7a394c64b0e5101060b580408fb313d429047d3888a3c6a1c2c52f0b660e149ff40e381c61542160c62d058212123e7c68b006218c41b184ae8f97174c9ff47c38c9a1a6207bc1a501ed1f0693980f88f7b30ec0498a928f6f1744a5547b3a47a1ebe070839500051eb635383e08f57009c014853e8f4f25941d189488cf7430c91d420d91ba19ec2f1820c8bcf17a42f380d08f47081c28ad32b271a168211fc051047d026e28a809a8f37024c61f479781e6113a3c7d21107411e3691180f88f13163422a443188620f9a3c3c46528e115a62e993410dfe15a23c2c1b504d51d563aa81fc8be7407c2f94783817e01da3c0c425083e27c23bfc5b30b5a17a4988477b8b0632623bbc49304c9184e7158e9284d7079413586128edf145c132476da132444433a476b85e6054229dc5af0b6214ec1df476992220b8447d43d79d1a34d40a48ef284d309a41eb404f9e26013c01180a507c60314a264767a4e606da3b2c13d1d411a5e22295e6876706ac2d7420f8052022405f83b3011610f41a840c18182083c01842fb80620ef417d40658ba6192c34b80648ec7174c032c0650ce51d5e0db873fa682179435d93f88c6b195431a86390c762cbc2f1875682df174c8dc406382de018a382d4a10ccd1be639f86f90e091d862e88760831b54b40c647618a6a)) (q (ReplayFast.packedGroup 6 0x146c30b808703ce07cc04c860f13d2145c97e804b036e004416c81970aaa48b420985db10290046047851b0c2e021c0e7804b006e04bc04c80ef0c1e27a428b82dd0db6102c008921b1e2a0b54086854f0c6218ac18484ae8133023c28d86170a2e021c9b0938103e6004c0448083010a40dc817902b1e6e0f342658860811f4bf4043804b011e14641d0861701060224009936103e606dc43383cd205d023e97e8087037e012ca2b851d088a10e4617808f0132028433f826f0026031c16c82db008a53d404e93b722ba202204ec783115214ac04e40c7810e462497e804b0012029e0db80130f8a1e8445488670fc221f2050c0990c22098417982d90425026604381cd0132147422282dd25fa48a402240999fce4892043d2fd010d023e2798c2f0195021ea1d85570aa218b431380870a36146404c4087810e183c02580ef050a066416c82890aa214943b3809d0192177c047409d8b6e065c45487330b41026685184a4811f1c8c022408b818e03242fc40878c221d9ca1d80870bbe1784025808b05b206140cb82db2132004c40b408b8de20662043d1a3009601140c681988097012c21f95e9010e0a3430f4087a32a012a02cc9492b1a2332025d5e90096016494d85d50d75016602595e900b20eec35d4059aaca10e43fc404b809614bc99280590de2559429795e91fea0b341d94059a6de012c97e852f0b66086430b854f213e0f02025c52f0a9e14bc2a88059009605bc297808709ea0b4423284f6810f14bc1c292490749016629792732346153c3e993130709014616193fe809756049b7404985b2012416b80510772012c0c887eb06760744546809c80a30264047831700920b5c04381d10afa0ec41cd820f0142047c0dd86e723c6014402c83eb036e022c05382d50cba196c14881e9091e1c1c0d182a4814f0ec4107811f088e0fac20b84e7027a085a050c1ad2389023e04c84e705ae021c02481d1014e028420b808f08be1b9c12d95350c8e06dc287832e813b023c61c83e28133012416b808703a2026418280a1011f10f461c802307d1021e16b80490392471423284110092073c19586030d66058427182d507621aec3bd86fa809301240c885510aae2d9c316862f0c4e14cc19587ad02c2138c1d887bf03950126043804b0091022e8e984cf0c21012e1dc808f009607bc2d882fb0bae06ac37f809c80930b5c02482d90116076405086ff041f005c9a8820e8117012416b82d9014e02441da828d050a1bfc04543b585ae0b6402480a70122475430886170dfe09b40fe899f0eaa0fa214fc0e51fdd094e0e18b34842f143c35c4049810e02241d883b5013213640dd804900360a745eb810d101a1bd20ddc099011218ac16a86bb027a2034308404987620224024813d8df61aecae24049a92a026418b83b50762022404382d70bf60f2416c8633053e180c019878f023e269421e83dd0092531437d86bb0266091c09e817d0d8a4f1c3f1866a827b000409e82531d19068e0be810129662322024d4950091047e0ec86fa809306dc355831709b20ed41d88089073613d477189a5087a0f74af784c5036e068c1a28049033a0ad4089811f29664d8c5a1411f8e4a30d2043c2d7105e0ee48e28217037606e40438099062e047c37f884b0c1d047e16b882f07720ed48e281bb0eb20ec44188617134a4e440dd81b90036172c072811f07fa0faa418c2d7105e0ee48e28217010e1bfa417c2cd23590d7e867835e89ef13742a792b907b613dc94c89a48fcb1a040a3473582c61cd239ec73d0fca40f41ba8db0905b035c7b6482b910e144a413c6030f0d208e3c68652903f1aec04641d1805e00740e8481d937616fc4db45638ac6002454545638ac62eca382c52b0b864d1a2b1c81d160e158c5b482e105fa158c5b4827104ee317430885b70e0a054c12b8c5b2692316240ecc5f036e2c1ca6080bd18ad1c166308b0705ce18fc38289948ac72c1c16c894f26ce28021abc56304da0d5a40bc0070f89205635587152b4a4062406c4150ce25552402c5a921310f1e26383c6830303fc0c048018c860bcc33a47ff8c820b9c2df866687bf0f7ca9180308ffb07343b347fba87a0112363c4d10a064a82362c6c51256046c4ef46ab8d8e1aaa381d4990e064b32355cbdd15621e0c51984bf0f061aac51947658752559a363c6c70ec91e0e36382d917051b1e36382db15622f748ae852316791d9616b8b8285f7058417d46f7823605d2363c29514660a94355c11b130119e697a85a08c531fb4aaf45b58c5a18bc088451199ea0672256c47906a104f609e87648923006cacd42f785ee12441ba83711a8112467c9837d1a790f3681583cd1cad103e91187ea87db1fb42a8406b87da01ac61843ed926e2bbca39936329aa2fe21f0c48f0a210c2e00b878285ef1bdc6a342499366024c523410d8c060b52083c1070112185c307840f0d75041e617852f020e112c1d386ac820f02242018c2f24461b1c1858107021a488c93980590a5e0bdc301824885ef07241f04249835e0fb2086c10d185e488c1c581070492100c17b86c685874c4c3084107821a30bc9119273049207241c086290716100c36386ab09be041c256410d985e14bc911927308061b1c161845f0492339408686470c9a113c07980ed0f6e0f0615a85b4821b18cc861810d0d55) (q (ReplayFast.packedGroup 6 0x5fc03d807f02f6389a168c2db05a201f404082dd030a3c9216ec2db02fe0b46321808100f601fc71f83fb0eda0b448c590ed09ae3f9424e42d180f6020403f8e3f259e0fea166c837115e0b9440542c38bfe3d32160c07d00fe20dc45792a910150a7ea2e8168853b383c711855d1c41075e93882d9101d048e09181d68487090c37e81d783ae09ec2a08bfd2522129a121c12303ae09ec5fe8bea8247090c09181d7853a0a7c0eb81b705821d8494882c328522d12161c6fd26e631ca160c29d2a61075e550800903ae538c0898e4726c6292a14fc27b15420a7c004842314810a7e14e827b252230f454e894a853b0bac0db95c71542391c8478a4a852f0ad40ce8f7c85031d04394427982c63a3a137c2d71559098e16b879484a752c45fb4245aa824574a4e8910847b0b640b193628473030c8b84235a2ce06b2112d5e5023604844d7421988ca424210bc1092759084e2ce823c841f15fc2c1806a83df162c35541e78cda034433a82610c29072e131879a837b11741ac41bb830e215a0d6c15111fe003417f415182a2031c07c874d050d054607c913711fd03e648881511212195c07c85810b1e162c48580970ec2243a0a8c911022e239204dc5b72b8100f6024833101360d0c043804f27a600f2091c64f0a821aa204bc8e9012e065ca60800911a9025e04b80bd1269025e0d681bb122a06f449d809700d6004489b892e812f06f449d81bb035a025c2db85b91eae24ca04bc8e9294606b40dd81bd1276190c04b815111aa3fcc091826a82a305440dd40978376025c46a8151885e06ec9a3890102a20b642ab847b117a0c6c90c892a82a306b448a92fd0bf609a4a274097839624542fd81ad037a24ec32181bb0b363fcc965812312660b8c04b82811472054204bc1fd008e0eac04b41cb835a06ec0de893b0c8624542cd827104ee07f446a80470246091416b8224837b24540dd85410cc201540de944700d506f60de81bb0a82198402a891528a216dc2e18611126607cca1d41bd837615043308055035a197431387908377000c49d8915037601aca2388e88377000c49d891503761ad468088e88377065c46a81c3256a23a20d6c59b036e24e204cc7e7013106462e88190810f021c38741ab861a12b20d1c64d0f9d06660128432808715c4021419584720d820c6c22f02e9045e31d92b5037e045a0b9cda324e5045e3e08650821b553c5ce4055832e0154035810d135604bc51f819915c2024c0d18174821b0b6455e810d15da0b6c0b98a3e821b49cc0df82d922ba2af202ac19700aa0634086811705b60b6451f8aed157a05ce14a825f2655045e3eb9273039e072427484b50c0904360cb805515c60434152812111d1043614a82d91579015657987d50fa226ac0cc8ae1022e06ac9398aed0b760154571812525d2486433c82970c42187418d8329063e0e0c2cf92c90cca4b2c3418609073e065451f827902e50156579818d035649cc57685bb03322b842fd805515ca043430e94da821b49cc5768af30cca139c08692830a4a14aca3d855315d650541a486df285d01563748c9f15d6015457341ab935606fc15481a3823623a20c6c18d15e21f040e481cf0bf61d7c07c81bf0a5e1f5c15182910d150636579818d220a2bc20c6caf3159e0634aa782d71579063651f8acf04ee2bcc30382fd0b7e16ec12f818d15d62bb429c81e103920a740de418d8fae28fc30385b70b7e16ec575818d15d906664d5947915c64a9c623847a832f065c5ae849f15d24d9c4984197972a553c216405180a249ca01bc0ed006d064632294af0a15063629a809d0c8a4ffc2ba815d0f863f8a09ec2c10089047e11a843b294d043633284e70dda167a077d5ed08e5032e28d87ba81930d9c1719296818f031c0648563293a241a063c0c7037e155c18d80c90ac64f0c48340c9a98a2de48478ac2818f2ddc56194c114b20b6c26840ab99820b945f2406380c602ac32486c68157018c32482d90e6d029e05395851449029e2c185871451018e9ae84f900c502862c2858900d502667cc8f9106de351a047c25314a1022e08d8a20810f01242774057867a1e3202ac6451fb9012e2978a06802301540089242806f427c9878556802350c401b801100965024a43852080ab4bf4050808f0132022c04380370022012c61780a7002602ac022851f29ea0ad47ba82db014a031c02b85570a9e015431686270a621a9c3fa9420818f34e492884d503121bccad68556815702ac008808724f102ae04780c9009600dc05280c70896002405587350f7a1fdc38540c9806e012c617808f010e004493c813302c63a5a053c2b5014d031e51b8a17074627ea053c0111ef902963d389848143021c0088520813b55dc2a840998116021c008875d0aae427c290408b810e111478c40878096021ca5591a3082a098c27e85f9287614b40f39390810f4bf404386110c2e112c27d808b29f60342047c04b036d022e01b92fd09fa011402580870c22005c012802901164ea4371834c810f012c01b92fd09fa011409784fb07861aec36180a6806f004421f80370ea6525c9b0804b094500de97e8011006e4dc40224037806e50ec21f804b010e0a7c0048b670149021e01b8011087e525c025943b07ce10344d240378022525c21f804b006e1f641d74037887e255430b4011811e) (ReplayFast.packedGroup 6 0x1e5488a90ef046d021e16c8081809601e401e80a5130a06b41a0808122ba3dec4bd81bf28761aaa01ec04b130a238401e82d9035a0a543b4932a807b012c03f8989010e25ec466947912b200f495381130469021e025898511c214a40e1808105b22334a4f82a90a92256408986bc81032384034c3030359012e025894900d203e40408989010e027c93981bf05ae238413b82370145027e355898912f6098c80140878a6a01e40258081131201a407c8087214e02e404f40a385b22332043c863131a4e5c47d408180d203e403c804b010256a42e881b3214e2384043897b298223ea043d3a9213a52fa040c6ab00d203e416b807900960204470894912f61e548719217055224e418d832702260abc4ac408191c2252429792730a9e06fc18d8385023e1fb4466406982e601a48ae404b8012012c0d68087009605cc0d6404b85b202044ac82d711c2012ca74897a81032334040897b293e028a040c1250e0501e605980f900f201244c4807f8012027a03cc07f131a02cc07c807912f61dc404080b5019a1e1c148862b054a044c25092aa819b171446689490632053c00494a511c102d605980f9047a23ea040c07f131a018c05980f9016a0ad49408080816b01fc4c680b301f201e44bd852f0ee2117c0a288272ad611ac53740b380f225ec03f898d0166573c05a40b38166459a05ac06312e24aac18d833d0686025c4a4924d083a0e6c1e940b382c602cc4c280b505b6238205ac07f01be2632059c07902e625ea03cc07908be539c00488e080f3150405982d900f20912059c959119a058ca4f80a3046901feaa780f905ae01fc4c4809f9cca238203fd54f01f201244a4809f0166238416c88cd00b201fca52817505be053c0b1845f020e138a059c12f013f553c07c809f01470b5c470409f92f6553c07c81c305520b640e1816308be524a043c79522b90206099819d04f101fe17f892480f30b6c3ca406980121e52028c82d1c65002e00580870c76194402894a30f81014604f807f001601e4043863b0ca216143cc858b00a202043dc8069100e340444c409f80f208cc03f408780fe014403c82d704661e9203fc0870fd20204005807f05be085494887f080ff0bfc03c407da7f20a240324051801601e403e92710f9218ec3288813010201fc17e82df013e202c2e9910300a21e647238802813f002c03e92710f9218ec32888130102162c2c288030f323fcc2f8407f810201e4005827127f2202c13b858b0f525434401407d813e01f403f92a900f1027e3e48087a11e002a040c1b7001501eea18808680f3002c84787cc8017499c005877d001600243bc92b5010201fc0df81c30f2649cc2a892d10f39002e0eb92fd00150086090856280170b64005802100fa020403d82f500f2027c40987c905ce028a04fc021001601e417a807d010201ec04f87f105c2028e79d817f1cb1027e010807900fa01fc954407980fa1fcc04f8840801701f403c800b0fe6027e8b187cc8017002c273807924e23e343e440798042002c3508813108201f403d82f50fe20b8470a81851e3d002e03d807f001601e404f817f1c81027e04f80a305fe1fca051c09f00fa01fc15f409f80f2002c04f80a305ce0bb43f940a38f9a0b943e4409f804201ec03f817f013e0bd40518e3c813f204c420807b00fe3914081809f1c7901e600582db00f20a7c26d864703b5028e33188411026027e17087f080f30084005928f05b620147f185ab00f2027c30780a302f2033405984bb1f06045416640b3aa0a1e641aa877481470b6c010880500f2027c307928f00f6397c73b8e6f059a17f473a409f80f216ac16d8805013e028c03d8e7700424a3c72f82db059a1d3c72685ff1ce901e616d800b00f202cc36685ab100a02d4a0e92db27e502d636685ab08a2191c16940b385b62014051c611080603cc2e5407985b6201430780a300f216ac16d800b016655f40dc86cd27e502ce16d8021251e01ec05986cd016a18042fe8e4e816b01ec16686471c52564cacb40b380f6392472d8663059a210413b87c6814705fc0054079801605fc005864705b616ac402807b1c6a564c36682d280170b6c03c880505b601e400582210446033c017931e801701e401082db00fa01ec2d5800b1c3e3d4c04f8f4b0c1e033479986010581027e2d585ed01460e9c365400b80f20b6c7f1807d00f6027c005957d04ba03cc00d828f03221e6414e80a387ba4af2005c59b001618442f6400b801602d4059807d00f6383c7118e211c2647ec2ae879e813f01e42d5802105b601f403d809f1c363d3c30782c1019a0b0c797409f80f216ac16d8021013e028c30782c08147108405182331082206c275941d1049028e3d887c7283a13ac3da409f80fa01fc414888d2552031a03cc5cf00fa01fc0c28f1c80430b6c32182d122e6077c01089f7203e01e42d4876c80f301f403f85cf0abe3c72010c0a321da077c16d82d105ba173c8b9864300f2008404f81872849027e2f380ef013e0efa051c2d122e6190c051850327b2061eaf690c081470b4416d81df0ce20b742e7917300f201f403f85030b5e14ec29e80a30182061c2da84931e590b768b9864300fa01ec7f1876d0b5616a487690e50b820fe404f8e0f1c46126ca258ffb1c2d077e168864305b60b743b685a913ee43b40ef90e485bb))))) (q (q (q (ReplayFast.packedGroup 6 0x553432c8699005a119c054c147223d014685f8c4100b6196430b838b06361844204812f00224564028824703ca02a42fc86ef0a9a06ec03f911f095e48e4082881f0446543c3a192190eb5016e10083570405014685f8617071631043088409025e004402887b703ca02a42fc86ef0a9a190c0dd923900fe447a028d0bf0c2e0e2c323805b217e185c323812f239a1844028911d24a2051c24681890212066431980859e2a1342028c6170686191c5b38333025e473462084af0c5a11a408285510e4e1c249fd80850f16014435f8ed51d0e3b9c1f78e7e83ff18440ff8674847b0b6c0dd4139876e04e20a1c067177608f45c78143177a16441224143847a2e3c0338bbb25fa050a11ec23d236e2ef211ec25d047909169828ad0847b46dc5de81231769019e1268bb5047a2edc0338e471779019e122823d00ce2eda126c245047a2edc1268bbd00cf46dc033424d842a06da122c24d177a091412ec11715a1093611e8bb7177e18f4126825d0d6a16dc332425d849a2b4495a81bf047a2edc5df863d14c2070c3728bb524e62ee2126c23d177e09342b184e709d62ec48db864700b50936008824525fa2ef2122cbb5047a391c5db423d9042171c11e423f9b4650ea11ec23d048a2ed4a1d81bf05b208fa122c2d714c20b640e1823f82820aa211ecb4b047a29845df86b515a2121c2db92ae847b45740df81c328762ed2033cad102a624645dc823d176a04bc008822300cd08f60a98bb9171e160ca6c800914c108de97e8562828747242b140678b3606dc0338233047a4cd45b640678b3606dc2b18bbd14c22e840338bbb08424d8c0a092b529820f2c16c81bf176a08bc1ec84b680cf166c0db8bbd174229840a18bb503864c248db80668287166c0db8bbd123220842e3868f0b6e190caef859b236e050a039c23302a6190caef948b277a08dca3984bb128a025c03983210e7202ca11bc1530c86577ca4580730c864ad40df85570aa20c6c29284772432048439c88db1182033c11ac2d9035908ce89b85628447190caef8b67236e207c01280bf00260c2c0a3813503421afa0a1d48b00e6086c5db8ba102862ec210dc12126aa2e8c23b41d98ac644dc568407b842a06dc0dd86ab00f62d0c29581b716862944588864b019e2b2c16c94bb137901ee0ec807b063616520ecc1bb042a06dc1108a9280f7192caef9219042a11dc0db807b09da076439c8a9e83b308540db864b08ee4864aef807b05b213b40ec8739191901ee0dd8215036e186c30c852b019e1ce44e78a1700f601ca0ecc2930a561894067845916e90346aef80d10cda1844130867482c34f0c2b140738c9611949a2839d09da0a649a185e107120bcc65481610f5a03440e786bb00e6086a0ddc21503761794a45924d042a00440db81bb298a1794a45815703b202fc009885d10fa22a44448867089e0e8c20e907083b3171c0ec94c504460a3430b80ed0781088e2f280d08437154429980a881cb08fc072932f0aad06ee2788343042a1794a1c80dd240e0a04a2083e307d2110c0dd42158a5e153c86a94310ba61f2c29795e90c960854aac826705e60d1c10d869884432ef411085630c96399417f8c7105be0c0433b827109ce52142874221a4520b7c5de930118e21a5c008816f29ea2fec6338c6f151e1aaa005c00b0d0d077e005867c83b7002c34441d78016444a0dcc00b221506ce69c803c830f0fcc5f340a38c86196c25a84b9014505e69be81ed23861764ae693ba828b07cc32e40a38cc2028a08ac44f2a524e9a051c0810c86028c2b1827d1761028e04086430146196c08a8145277617649be848f295a15da0a2c64318f209f45e2411587fe0192066c08108ea045404040a3819a01940518c51064a4f0c4b140cd814603340a2856302e747240324145810221a414340cd8f120192051c4b5277a0202032c081014601940668c8f00d652dc08acc7d0c8609f45e441038386398a066c081014601940668003236e03bc64340f986022f2a077cb1f2982037e0048a9e819b00440668c09172244dc5ff40cd8c9646dc0668bca819f0a543d140cd802209f463f40b398f609f45e3406580ca02cc03e8b7322ba06fc3b380b58246321203ec07d036d02ce06680b501664b1c21e856b280212f4a2640b3909a171c4f98c0280cb019405980cd800602e425e81b6817309ec64240b380ca02cc05ac06b287a322c31c8339104502ce16c95f1109a27842e3948118062fc431c83431045019600481b700ca423c58e40ada56a1722051c0090102027c0518bcb014b399454f40a38102029405680a3285206dc58b85e3260a161464140a3836e178c05140ada85206dc0568b17260a1614ae38c82815b06dc297929b258e429c43180a3822e2c6405184a8814b000c05287c129462b92052c6530c762b92051c6391631027e8db8643172209f497e8bfe8103027c6488081236e302a040c0811922027e8478b208103259c005887f25fa2f3464090bf096a3154090814b06020bfc41585130a1a064c126841b075901660408058810f47ac97740818612433434c407f828e0424a974079892e408a02cc40f24d5012e65a8063192900f6492800900fe2624025898500f2238401e8949014a020404388cd00b2529c1ea831b082e027c008807b033a38bc0ba80ad1f6e058a04fc8e112f6) (ReplayFast.packedGroup 6 0x2960529397012f399404b40a580ca02941418b1e814b0194052908f190e31fc2c684250c1609dc083c2d7153d029608b82d7014903d64d889d7272e28540b98a0e819f0c1c54f405780ae194a064d1c90005015e2c880570005025e16b8a4480fb06dc178807c80d74b642b140558afe07ba00fc56f200200bc1b3400380064bf406440038006206400f80c90c8a01540a1806b032e4ea4a1d852d037e45742508b4880d7000c567800904e50156236800380aa000c035819715e60a4c151800907ed01ae001805515e60a4c00f948d287501569cb800900aa0434035405580aa28fc064800f032e070c8ae8abd05b2025c06789aa80ab0ae4573401f803e2bac5cb8003272e30a2001c01f0192190c0018b9704fa303a001c0c90006470c29684b52492025c09a94b103b1007e00480c9003e003c0358141020e09dc2a0815500aa1ffc07a89ef05b257445b24107803e05040aa8a7f0a82041a00fc19702aa007c53f94c115e5007e00f8141272e28fa00fc1970282156406487df0386056495a801f0b6e170c2ad855d0c222bb41388231040a16bc2d8862706aa19740a281ed1f51007e88383010192138495a82710c2e0aa420b801f0a262b9a00fc113003e0b641124159841e1f7a0a0ca5d0282065c0e192b5159d0506064800f00d605545cf85bf0a8218f4333866509ce01549b192b504be06fc2a892730a4a2e64a03939d05b20e6c264814125062e420aac15520d203220aac15515c652c404b4155801204d609a80c90006003c035809728e629c413b93632ba21b1416c8b58826b050ca3980968093069c0244107a72e015207ad367012d033e08d82a8819303240db86a90192033c10a8541211e0152067c0cf00d603d4083810d9cca28fa083c7fd019103d684780c8819f03248478ace819303244f680f5021a30d4001823f0d56033c616915d037e041a067c0c913da0b6c53e80cf047601aa083c10d186a49cc0014105852a039415240f585b22d8a072c11b0079033e07282d9001229f4067819703860bba067c0e5001229f442e80450b8e085416c86ab185a192c5b1852b019d03964f680c995e24d9c01e40a1814202de2b180918c960242050c07325fa319a048c27d028501ce0db80730122019c2684091838214bc32595e9012247e404e94310d310246297864b2bd202742a786990592471a039c067026e1062033c2d90486019c03980910caa06dc0ac820d1dc50246281806680e7019c16d81b72bd214bc3b3877f077a1c9c281950880cf0b6c0db82430c6a06dc29780670eae192c32b87c10f1a17c498895870e624b1c050908f0ebe164459d4067836e192c2f4806705364ffa033c1b705b6090c31a405b887e4d84031816f0516157c311843080a3174c21f9165051a079a024c6cf03b500960c682a880470fb43b2400f802204bc01181bb02a6003c9de84930c86577c27391b70a06009440f804900a2016c039821a80b7143457b8b1504ea2c9a028c023002204bc0dd80508093008c008812f03760124028c23300cd01268db8023012e190caef8011025e06ec9de800f0926140c012881f009201cc477931d11d5012648d931d122d009600b8025017e004c185813503421afca87874b0f164d8a011c051098e016c620800f0c9e00442a085fb236e42fc25a848f0a02008c105849301e210445b38049088601dc26882f501221a740b583df0d761acc26c83db0c2203d40c5826d03ba084404b82531f0e08242cc81550d821c7a02dc00f23860f849be4051801e00442034023801e082c08e8011089e1e5cabc400f804604bc0088c41051a0a1402884bb0c8e4e1c0f98745287649cc2ab862d0c5e14c48e287f5095e0604928810505f24d3c16a8107001e0624268400f81920044011828d050a014432384bb270e1d1431681f3287614c43fa84af020a0be49a781070c5e04bc6209273238a494416a84df0aae016c8e680e5001e0f2405b818304be3e1205bc1990e7a3e0405b8f1e81930044011828d050a014432384bb270e1d1431681f3287614c43fa84af020a0be49a781070c5e04bc6209273238a494416a855700b603248e68f7f03330bdc12f4107aa26486a064c02300a212ec9c387450c5e04bc62081f324e64714323862d287614c43fa84af24a20a1414681050aae06040c480c8820b4e9c0a380252435032617c82d509a1016e0fa81f92461014695b81f30cbd008e30b90bf00460e4401b4023804642fc30b83871882184480081fd00a21044aa5852d0e560166148948c80a3073c30b838718821844204812f00221edca9580bf00a201648fc805b27520324a96405b870e12d48f8405988120e947f2805880a315b438b4023a17e185c30880512862016c01194870ba60412011d0bf00a2016c30b83db00450416008952b29fa041a02dc61723aa0e2c3bb4051a36e1c4c02880238c22185c85f871300b645642a7862d025e155c0df80110cb2105c25a84af24a2137c082844300460b649a7871b23fe07741088097293a06620eec09904bd008e011822c820b153c911862d0e26016c85f8659095e494426f8011096a184430b9159025e155c20b84090f6e56b42fc8265223a0b64082819904360044097851300e64b6457b8249000106662898562820b026404b4051a17e3104097805b00a257a4297927303ba)) (q (ReplayFast.packedGroup 6 0x945b640f5804a2042077c02514a1039601289dc81bf009451d40c7804a32fa060c0251379024e0128a0a80ab009402a8be280e7160c0014055804a2d0c0048025156a01cc0128055156901ce01282932912012a02ac02500aa28dc11384bf1cca186c0dd8cbc80ab009402a8be3072e327202ac02517c6009402a802505b22e1c16d8ab50606012a02ac2db00222ad42608cbc804b002402a80250246031c84780c1136a292457c80930dee01ca067c50300450336a84802280ab015409180cd004a0b64a71811328dd03360ab8025804a031e32b94cf0f810096091802481874d8c59140c1a40e015205cc23d027902d61878022814f137401140518642000a025cbd900122ab40258a2b12f6046c25f404b85b22dfc025954f1969012e01e804b1456046c5ec80510d26012e05380b50cc2012a05acc95072e2f62028c175144e09ba025ccb50a12012c325936b05b62f6415b8897155a4c04a9d8cb3195e13fc02887628167556c8ae40b18a464572056cee30045029e16c8b7e81471bbc0fe81ab23c5027e16c8264812b348c2658dbc80fb029c0014077a78e056c0be94d30cd501d615a822a80e7423c47940678036007429f4065896240ca02ad4cf0ece015202bc2d7157d01560018bfd00aa423c56b4055804a1a949ba908f0d4a000c5918009149230ac599805500fa2b1202ac0030d4a423c00482b70cae06dc2c485f1165d013e22b91e2804b01cc3524023804a013c48d802300ce015c25a814302424f149114025809e008c02b800f179200945e2805500ca000c5e08587084a13345e34067a17e008a012c057004a013ca1d82d9037e45745a64057809e2f0c027891b009e008ca6281430bde015a032d1b70045013e01180650cc201d4113809500ce4e5c03b804e80cf025403a80650046019c02786dd019d019e0338022812b01d40e1915d256a033a040c587000501d60048065004a553c0584067a9aa4d8a032c06500460204321807501ca019a03ac02323ce0092032c023010200948f380230102190c04f8065004a0b6401180810c86504c13e80c680cb008c04080a3004a019403a82db153101d603280230102190c01291e701665434033c27d152d0196011808101460194732804e80cb008c03294c5004602040518877050e02b2032c227016a008c040806506d2190c00793bd012a033413b80750e3602e429780c3015a019c3b78c4127da49cc04e869f03e60304a8a83d6818712d401140b9aba22dc205ac02301ca02d404080a311de02e4a51810c8173236c012941305b2054205ad39711dd02b604080ad016a158ca39895c816b008c89b8080815b008c321809f84fa2c5203bc08100ee4c049cb9477296223ba03bca45151251cc46d406780ce0c6c03b8081272e2c149e188ee80ef0134011800f004a190c04f93ed06d207dc03b927301860b643b5958707f9019e01282d9293602b202ad2fd004702e4011806517fa015401280b5017202040118067047a2c5a05cd291004502d601180b9016a037c091802281bf037c01180b9260a2c5a06fc0230172162c58b8bc30b224e5c03240b9817206fc02a915d019f01d456040b98ece008a058c2d914ad015684780238012015461f8023190e2a7c0e182a305521884089854906360c8c1938003055e314a052c1c3013731142a4402381ca2a7c03a8b750046323c5e580a5163d008e01282d9153e21f40128b7500461aac2e3943b010218a46469389163d008e5e58b750172009433082e5265a3234297802280ab009406f866100aa323c03a8b7501de321c1d482db0ff6323454f87050d5501560128055190e0b6c04d82d9191a2a7c5ba823f0161026e02a8c8724e601d46d18b7480ab037c06780550b1a000c0728a9f00ea2dd41558c8d0a6a4de404d8b1e819f009416d80ce81cb0b6c01240df81be039464740df81be019407a8c870b1a0c1a07ac0f918fe03d4032802505b6165c54f8f97179503e6040937501eb00f4a588c5281cb009416c82db179602e60408b75052a2a7c0328b1f05c24cac6468257042a1aac2248c86816308ec35540a584ee574203ac2d90049010620f8002804b010403a802525fa00f204bc3250005013e58b800f16390106004809700ea010464380a502364f0454f4041814a046c978809700ea029408d8041009e30fc8b38b7502ea024c083404f86620d0c2bd929d01620024027407580ea0092020c0a50082025c05c915518a502e603980b8814b025c0128509142e05b432a4097a5fa00960128097021e26c204bc025012e23bc323865b096a52c45824097804a4d8ca62804080af0024531402580ae285c0528b7505ae2a7c07c80e50049015e04b8057036e085405cd291010102966d180a5020a285a052c767012f423c09b8b1680af025c02b8b73014a323c8ae81bf07261d9c05c40a596e62f24aa780cc80af02940b980f513ae045c5e594810c6e050c02b81371785045e04b80f5169a275c14a811722cd043e46093630226532c08740f5812e02940b9954f1cca002452b40a5812e2574507811b054d025e07a8097014a4d9c4ae410d92be49cc4b040a581ea025c0528293021a4d8c08bd2e90226532c0a1410d85fe0b7c173808100ca03348c58425271d025e56980971639029607a80a5163a0a4c9b28962814b02945e5908f15a5) (q (ReplayFast.packedGroup 6 0x43a045cdd50996377a03dc07b018e022a06bd3c102a9034617f81508183144c0aa40b9a7820562059d16701e902a606c80d71d71016e02d842880f7046c0ba404d9bce1c046974031823653040604027a98a00560bc80148037073ca494015802a009c22e8197004a0384004801b02b1009e013838b067e0cb41c0801308ba1934215929f01fe1ac401881b52721005600a807b0b9a013400c814701dd0056059802701be193405480150a5a0ba200ac0b301be02a4013864d05d2009ca3680b301be19340098011066a50ec8c8844f0e4e03b400a8217056a06ca054c0270c9a117400980a9066a14b423740a988ba001401380132b1647bc1a785650d6219a4357815d28da177438e80b901a202a205cc2cb0171037e013801301be078c37f40ef833a0ad47bc847d0365037e0138343004a0f6cad4804b0a5202cc012831b056a07ec2a4407b80f601341a280b3025a00642e687db056a051c0d9407b804e193401380df03c6004c03d80b301de1bfc1a740ef85b2561a06fc45d002601ec05980df080a0c248668009213e013c35d81fc81bf004c03d80270e9215dc306909f004a012c18d888b261102ce0138013071a0e2c19f838101660cdc0f085770c1a0662059c38b088a01d2047c1c1021d009e0c7818b0636009c0cb818c804f009c0c7800503b6004c18d80b300f6023c01240b3804e063c0ed831b01be02cc01240df800a037c20b831b068604bc09193a3028102ce002808f8012485c0a04027831e062c013808f02e60d0c0cb812f02e60c6c0be81510052105c9d180e4811f009c0c7831b067a00240ed80250a4e05440e18548804f063c0ed831b272e009c19e8009004a149c0478548804f063c0c581730686065c014812f01de05d452f80b3004d03be0c781730316065c014812f272e0c6c20b80c1274603ba0ccc2b50401065e19e8544831f428c25a94cb0c8e06f20c6c1db004a485c00481d883174bf40bcc4b102df0ad40b7417383b601cc012416f9ef214641ae40a7811a029a001c37f000505a61b5800282bf0dc40014153884e000a0a2c36f000504f61b98002826f0de4001413186fa000a08ac375000504361bb8002820b0db400140f386f6000a075c425000503862c6800281a3131c28340c5898e05a2011c4df004502e62718022816b139401140a18772008a04cc15f004502362328022811311d4ab94083800a17ca00fc413003d01ee00780b880cf02846344063ab26144202fc6b10345002e02f800a80b715040f5404589ce13ac05a4029800a0112013c175097e05f200dd4e70049005ea608136800b001400b801b2309005e325801b0882005c31795df0c2e009c0fc81f50cba154403d80ea804f016c00d82d92bbe185c01382550425009e00d8617051a0b64013865d01a2019c03d40278036185c14680170c5e11043a2802900f6009a014c01b00c600a48db800305c60bda014c0170036185c3178745051a577c03184410f5e46dc0c74017811a006c93680632bbe185c35d80170052020c044807b0f56196c32e86330e560f9c0fc87af08f20d4a046c01b08820b6430b828d00ce009e36c866d0ce5006e00d864b0882018c135802703fe577c0a280d10dfe10dc33780ed0006007c8f780988037006c32584408037023416b801a811b4fe425580f30d59006e070808d0dfe016c16c843721ee006c34a8115018a003c03181fd07e207441b380bf8132000a00dc0e1011a10dc001806303b6012c05f80f3003600942c1888b26bd02fe04686ff00b610dc05f40e180b6023437f843701da02fe336952923b9023616b8013017e016c16c819f00ce01ec321865b096a1e2c0988e9e80f7009409e94c10331019e00781bb0332063498b81968037018c007807a800b04143218063236e179432d801b000a1224132401b86260d9a002c009020a190c32d871b095e006c0318785236e000c007865d02a6023403381cb03f20384002880080cf185c03381fc811b54d40e8867b0f020a82033c30b011a542a00dc105236e0434321800f00c6561c340835100360a84a38815300cd0436a628105820a1cfc0254105801204140868025052a05bca4480ee82df0414004806303b605bc99a815082df0a5429582070c961452086c00900c601ea082c00900c60434082807b00490416a608104828b018c6208746821f4d8c07740638b8e1f74138910305be05e417e818a80b705bc23a804b0022009434b94f50006016c50e81da80b7012c03191b9004616dc004805b0986070c52f405ba37217842f2805a818f1074001404b8012012ca198173028a12fc059c11b007901562ab802480970514025805502e6031c17280b305f9012e16c810e804b009402541dd804a0882045c025011506ce01281b2807b009401e40ab804a02aa047c025011d076e01286aa8177009405d41d9804a11520e7c02526ed07060128568836f00941204163804a058a0d5c0250e29069e01286e0833300943f74197804a1e820c6c02510e5062e012883c830700945ab4181804a2f920bec025175905d601289fa82e700945f1416d804a2a4a0acc025157105560128aa482a300945364145804a2ad20a0c025157504f601287c4826f00945954135804a3302091c0251899045e0128c74821f00945c3410d804a296a083c025171104160128aca81f3) (ReplayFast.packedGroup 6 0x1be231872a807300d424b8eda802b005406981a11d31005602a81f31d5207e4677803900e201bc76d8015092e0d6c0a4401f802e191c00f8035092e196a01ac017002a12ec1cc401f802e034425d8015002e39ec02a8eb91dbe33bc06d805d0976123c76e8193006a3abc0f4801f1d5249cc770824f0bfe10040dc822704521d6475b4035802e3b7c67784bb01e63b2c18492fd0c8e004475c801303a607f437781c9039a153439392010d32065475b81a91d3206740c2816b07ce000401a85bd0b361c6202bc0571411035e02b89ae81ab015c45f40d1a17e005a060c0eb186502e600b80b9001e325c4b980110177158c04b8160817302e416d8aa7194639945ea40b994460044a5d8056816700245214091a5fa005a02bc017046e015c04880ab82024d8c58940578156050c9cb8143161e3994aa78057148502ae15c8143272e290c11284be814304dc02740958c2603ec08281671d3d006e27384eb0035024e04b8476811f09fc54d408b9f8a3f2c0b48fc8810b3a94226407981e604146e5407580ea04c4086815f1b7501d603a8dc502d23742026d065028a3782013c027009a01e403d80f3011634a203dd05309963d0203cc131021a0252026c04d026204346e1404d9bbe03cc82b4027809a094409b802680eb04dc09e905080cb23440e188f280ab4e1c00b404f82420532014c01700520d2a01ec177033900de00b84bb02e100a6007844c802f004400b4023812e00da00bc0170046134200bc03d0052002401e804f002e045c0a186dd02d900f616c806501f1005e00b803d009e04d2025c0a107cd00f600b81810cc20b6408380ab020e0a5416d82bb22ba55b40ac401780ea050c00b93c30079005e03a801702a20b5c0c1804b00ea005c16d8150802f01d418d801705b2060c02a915c802f01d4113814301ca510c00b818280ab06fc0e1805480eb01940048005022e553c00b80f8809f013c032d4b10079013e0ee800902d9012e0d39166806f03841fa40298052459a018c0110ac500a6090803c8047002400bc2d9002d006e04c8022802f00440b18011002e004400d8025a2aa050a00dc03d097e52c40494017a2aa05b2008c01b000a531400880d9002e05cc326802508ba00a400482d9056a0bd40d5804f1f76070c068402989a25314008802508ba539c16b808e80375314008800908ba009406c801701c2006a00bc009298a01d4a6282b5298a005c002829705b200da00bd4c50062005c008802501b2117412d81b1035e019418d9439092201e401487df03b65364025407988ba0c6c23f801701b201e481781f71bc21cac0a2906480f3531416c845d08fe456415a81ab0ea1019600b8011298a06fc03c40318022005c22e864b009d00a60ac80eb02a9005e00494c5056a004401280310052036403d8065056a005c0ce80eb039e3d5203dd4c5002200c4014802501b20b6403d8fb5002e03ac0e7915d020d01ee03d94c5056a021400880310052009406c811306ca02cc03280d6816703ac0e78fc0810b0044a6280310052009406c85a71f7a50e40e7811301d6035a03dc03100525314008802501b20c6c2d394390226002405c80eb002d01e62a58024806300c416c8079298a0a5a03cd4c500eb0ad40324031a98a01ea014c03100ea00a4a6282b5010a00dca6282b50022009406c937500121eec03c4085a98a0ad4008803100ea00a406c8065056a00943dd82d700f301e47aa4031a98a01d40188029087e0a5a03ad4c5056a036400880290012021416c8025006e4dd43dd80751ea9021616c807b800a0ad401bc1ab0a6d00c6a628011005201ec0048025010a00c401b408581b21edc226800505f2531416c82b50356406203dc18b005101e60e1808e80eb070c0604017802e0552025c6c9009500de28980d6806300f401881c08053531407f40279e9a41e426590708023531415a8010802b33bc76f81151d9d0046a62803d01b200447da92a7002a06dc226902f004e042c6d0811500f240b2013d4c501b200447da802701d20e3ca1f8482804f0364a6280111f6a4a9c00a81b7089a3dda00ac01108ba121406c94c5005200449538fb5002a00f403a807b004e00dc1af86be80f700a401e82b5033a037c03d8e8e80eb531400a80d9005200449538fb508ba12640a3802b02121c44939812f01aa023c03a87b7004e087c15a8fc280eb0364a628029002a12640a381090e2249cc2a89251000a27a430782f90109005694f801181b2531422e801500520044059847d00e902ce2748011005211fc9d482b5033a03bc7b88f7d246e043406f4015a98a036400a83430e42037405984f108220f1407740b3863a005600a812b01761c34a6280d90176169c0db844d205e531406c80bb0b4e06dc226845d08fe005409580e3022607dc54d90591bc20b640a280b30542419434284950c6502ee00a812b298a038c19a847d05b202ec07a816f032d03d607a80ff856a40ba07ac0130e4d02eea6280d9036e4dd415a82f50356405a00ad4c501c6036422e90db01fe0cd423e82b50a9a03d47f08015205a057c81294b50b4602ea07fd4c501b2169c22681b701bd03d615a8065089a06dc81740e3a23a03642ab847d01c503be15a819d1ee23dcc0b4814501be17ac69b40df856a06747bb40d982ae11742598481298a0094004811329ce)))) (q (q (ReplayFast.packedGroup 6 0x7691193a900b9004e01f848f017d002e00a80cf015a49d41638264800f00440008417002e0072000c011002e00fc0038027008e02040058039031200f40228035008601340358013000211dc04b810d1d663aac75e805101ed01362898011007e009c02380810016001c01c818901d6056c7498041821a3a7a01ec0110ac6032402b403980220054abd803d08c6508a003c00b004e011c04080cf000e062408991690071001e008803f002e123c067800b004e011c0408133012a001c01c83eb002204cc054801301b21ce2003c011007e005c244800b000e124c0998111004e011c040848f012a139c18580350bee02a4009850f00d5002e003803f002a053c928800b0c5a118c02084ae809714342b14041819e139c87980398022005c05b402f85b20312005c0150c66122404f8218800f00fc0138045006a0054318862f0aa600bc2bc8009007a002c1cd803909ce033c02092471e06001c0a784d2800f00d402380430102005c00a8095031201f4003899104fa266a020c03f0c6218bc0178039004e00f40238035008a00542bc80090aa6020496f91d3012a062403e808b07a21b4201cc01500fe12ba005c6310016033c00f80b48017009c02383e5006a18bc2a9800b004e18bc017803d008a00542bc80090072004a01ec011002a5454abd4039806a18bc2a98047010200440898077002a062416c90eb018900be008803f002e009c01a862f0aa618c4023848f003e00bc05a83e5001601ec044805b072e00e2005c011002e0054134800b04fa00e605d8021018500be01f848f086a00e2013c03f005e10d4245848f08c61cac00f802700730c441aa803b15f9009e01380b4803f49d400a82cf04c9002e0638ba500822f42001c0330016000c2df801f0b862d04a8692732446293c0df915d1592000c2e185bf1682156401c82d9103900e618d852f023e4b3457f8343161d002e00580030b7e007c5998039149e553c16b8ac88073000c2df801f11f24f040908011161d007e2db86b5001e000c2e1801f16624bec52680730a8d007e2db85590cc2014c3078611009a00f43ba866329ee04e2005c0030b7e16dc005803315ba003c35a861115ae28f401c803d00e6070c7d585611f91002e01980030b7e15642db8adb15ba01343074003a72e015402585bf0cc216dc00180590022050c005801e80074e5c02f85610aba012c149863d056600440a1800b08e200440a181d5256a071400184768017004401980970285000e07e812108b6077c0058691015e44f4019800280bf0a4c870805500960a4c2df863d0cc216dc01980110286025c00f80590561007e35a801f08ed016653582d7030d0156a60804a809b10141aa8367062a16b2025c04b272e247c00894730285012e9cb85bf0b86003c05e8be0808b07c402a404383f2015201ec1ed00a900e60f98054806b07dc02a402f872a013200fc12111a5006601c8019006a067200cc039006a006200ec51300e1006600880330032007416c82c52a1e010c16d80392166004400c834b0d02066c150801f23fa00bc069959306b60684132872f01461a8c230872b057900be00c80110072564c00f84e706b61224397863300b214342b180b90df243c4068401d806600e400e80f1091e55cc026401d8072456400c8043006600f4a87801d02f6544c98f8044803b00bc016801d028e017a022c0550022029c0138047010207e41f2861700c500f60089513007a516c98f80a7007a455c0134043806600e404180cb00860b6c16c85f1030a012c1f5831b00220114038c7390ac50116008850d008a1ce40648c728087015401980390106032c29a95132b26006400f8011069600ec021857323ee07c40264043807200ec01980830a6a564c00c801f0916123c39582d900e2033416d82a1008642ac861957303f901c6008806380c6144c03a850c80c7158c39c80d922d100ee431848f00750166317862d0072544cac98019003e456403082130f66159c37740198066015401c8019002e018c0389274803300e401a8039033a564ca89852d002201e400c9273013a016436b401980aa0044296800f003e0b6484485f509160d8c2ba81e9008628bc00c83fc80eb13ac047404d80ea013202ed1dd0812017206ec0c505b2059206dc5050812477206cc12100b5034e00887e4818f03ac0638baa81a32ca40118b22818301cc04b93a481531cb406380eb13f1023e06080b880f30724047404d815201e402640a99b7e416408a904c8113050c04b8051174d01ee03d9056802f11d400b40838322005a007c00f002d0206044801680e30f8400b40619002005a02ec083002d014e08e8016807f4ef400b4039a386005a01ac4b9002d007e3228016802b190c00b401380aa004c75c8edf003e07c40fb8eaf1d52092c0d28033008e0004054822f002a434c2c98f3f1dc23b3c2ac808106aa47841e782ac806746dc00b401f802e46dc0098eb919de036c02e801f006a3b7c0088edb01e6125c2478ecb1cf63b7418491cb0696066c0c98c390066014c37783c920023aa40008ee1045e093c8bf4015807e08bc36986d50d1a1bac0e380e1225d004e00b92fd002e015476f801303da3abc0f98ea9034a07e400a86910d6e44ac8a08ee10c8e00d420980391cf60184762859d0292476c7418885035a53dc8db865b059e) (ReplayFast.packedGroup 5 0xe0018021003600440a194c1000e00140078a950122461451a85628037007400140138242024a001c033000600840038005001a25f4007891e80070044010800d0006050c00780668007001c00281210006024405c801308ed000e008800d0042003c0488bcf000604843208007000a441c332869b09d6023400d8133033a11dc0208512804300440068021161252c44794021800e007400880051626000c31e80d70cce0b6439d401d80660302007c00328a100360078006801700440554007803a001c005898b001a4e5c47c40078022002c00e8007001a008401282270ee6256c2a088fd25963fcca8682930636260c4c3949922de1894093811908b6012495a402591fa0044471895b01624c5c0d682d9119d0086006801d00124e5c73288d0801b001c005801d00420b5c49388e7001a3fcc31f80251241008600e800b124e001c473801111a6050c98b92b5117606fc9398923271208d2003c01d0042247c00388d303864ad447340218042001e16d80068043001c005801d046a457403293970162238a00fc0a511a5001e00e801f0022001c092813300424d8c4794021800e049490c8091033a4b342a18e9e803f007400588cf11764e5c45b401d80220074090800b003e040401082d9090d0086008801d02420bfc0a1401f802200740908143003e009c587829328a218fc8788003080231ac95282b1027604fc0e98259256a024401b81a50042075c0a98512804f0074019809100220324010401f80220074090814305ce2c3c0088121003e050a012c0030ccd007600880250066004400e80292a9e009c0489363161e2b242869169009e0234036801b0296144c099819d027604c435f4029804e02449b18b28804f4d8c00fc0111cca52c4059401d80224d8c00591551625004e0508512801700cc000400780220352000c001000e00fc00b814f0432002c27380cf21e600f2005d251002a007c03784ae8003001c000831b002e02b439c803c800f001c0568011002e000418d801505b2099427387390095001e0038015019e026413240078002001c0178011002a1a0429790ea800f0004003801500260b6400582652b0e15f2009c0110002437c017400b82fe0f9a003c011002e0054014823907b60b6c00582d901ba00ac34090eb043a14b48fc876a8003005c00a80010472036c005800705b20994030801301ba00b487580850b4a15f2009c011007e005c00a8001000e0b64132848905b6002c06d845301ce03b4094915903120214a2d83c70076488c3c2808703f9001e008803f002e000400580db08a603b48ac8133000e004c01e8097003a4f1c67380f31d3d)) (q (ReplayFast.packedGroup 3 0x3c9cb8010802b000c0098017000a00c406480288027003c0018013002a005c011827d1925008e0028003012e4f0c011897e8027000c009897528e62cba009c003012e004c9e188f48027004c9cb800e8027000c6558013130500460088b0a80530044635402780222c22012c011152900860088a42803f0044636401d80222c4a00dc01100cd00660088abe8017004400d800b0006289400c8a03278e2314099804f1d3e03cc23b401b8022002ca5d8a028017001c0088005001e006c005939701ad006e0088097013645540e180090cd5003e01980090022003c0a180970022050c9e1801e801f247c00894b10285) (q (ReplayFast.packedGroup 2 0x25dc46f953d0359004616d800a8013002c16d800f0012000404b810327864e5c4684009800e002c16c8001000a025c23b812100d2238a000c009000a0002004c00b0022006c00e8293291200240124011801e004416d82d900264e5c0e1915d0031004e9cb80208023003c9cb80268007004c00a8003003e) (ReplayFast.packedGroup 0 0x33001a003c00580030002001c00280830012004416c94b112fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32690 : (runProg 6 (evenMask 217) (s32690,get4 s32690 0) p32690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h79 h84 h91 h94 h96 h107 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4396,(R Z7714 u44 44),(R u1 Z4 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5014,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),Z5681,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6896,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1209 84),Z5258,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5822,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3319,(R Z7053 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4814 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5462 u91 91),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),(R Z6754 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3661,(R Z7248 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z689,(R Z4896 u76 76),Z689,Z689⟩,⟨Z1845,Z5576,Z1845,Z1845⟩,⟨Z2668,(R Z6825 u44 44),Z2668,Z2668⟩,⟨Z4066,(R Z7455 u16 16),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4432 u96 96),(R (R Z7746 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z1073,Z5040,Z1073,Z1073⟩,⟨Z2044,Z5697,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z6930 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4702,Z289,Z289⟩,⟨(R (R Z1282 u90 90) u91 91),Z5293,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 Z2234 107),Z5850,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4833 u76 76) u96 96),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1723,(R Z5487 u91 91),Z1723,Z1723⟩,⟨(R (R Z2504 u110 110) u128 128),Z6770,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3795,(R Z7299 u16 16),Z3795,Z3795⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4933,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1876,(R Z5598 u96 96),Z1876,Z1876⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6843 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4116,(R (R Z7485 u16 16) u44 44),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4467 u96 96),(R Z7780 u116 116),(R u1 Z42 1)⟩,⟨(R u94 Z1116 94),(R Z5211 u91 91),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2071,Z5736,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z6979,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4743 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5423 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2282,Z5872,Z2282,Z2282⟩,⟨Z3443,(R Z7132 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z4853 u76 76),Z514,Z514⟩,⟨Z1754,(R Z5503 u91 91),Z1754,Z1754⟩,⟨Z2560,(R Z6788 u16 16),Z2560,Z2560⟩,⟨(R Z3974 u76 76),Z7372,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u26 Z869 26),(R Z4966 u96 96),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1920,(R Z5625 u96 96),Z1920,Z1920⟩,⟨Z2834,(R Z6859 u44 44),Z2834,Z2834⟩,⟨Z4244,(R (R Z7527 u28 28) u44 44),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,(R Z7823 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5237 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5773,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z7017,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),(R Z4782 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1554,(R Z5443 u91 91),Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6729 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩,⟨⟨Z644,(R Z4879 u76 76),Z644,Z644⟩,⟨(R u107 Z1799 107),Z5529,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2632,Z6809,Z2632,Z2632⟩,⟨(R Z4024 u76 76),(R (R Z7419 u16 16) u44 44),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u84 Z947 84),Z4994,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,(R Z5647 u96 96),Z1963,Z1963⟩,⟨Z2860,(R Z6876 u116 116),Z2860,Z2860⟩,⟨(R Z4348 u91 91),(R Z7614 u44 44),(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4404,(R Z7723 u44 44),(R u1 Z12 1)⟩,⟨Z1038,Z5018,Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z5685,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6900,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1221 84),Z5269,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2216 107),Z5827,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3325,(R Z7069 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R Z4820 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R Z5467 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6758,Z2454,Z2454⟩,⟨Z3670,(R (R Z7253 u28 28) u44 44),Z3670,Z3670⟩⟩,⟨⟨(R Z700 u110 110),(R Z4901 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1853,Z5584,Z1853,Z1853⟩,⟨Z2674,(R Z6829 u28 28),Z2674,Z2674⟩,⟨Z4082,(R Z7461 u16 16),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4443 u96 96),(R (R Z7755 u28 28) u44 44),(R u65 Z30 65)⟩,⟨Z1077,Z5044,Z1077,Z1077⟩,⟨Z2052,Z5701,Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z6937 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,Z4716,Z296,Z296⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5298,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2238 107),Z5855,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3382,Z7090,Z3382,Z3382⟩⟩,⟨⟨Z462,(R Z4838 u76 76),Z462,Z462⟩,⟨Z1730,(R Z5491 u91 91),Z1730,Z1730⟩,⟨(R u57 Z2512 57),Z6774,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3821,(R (R Z7305 u16 16) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4953 u91 91) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5603 u96 96),Z1894,Z1894⟩,⟨Z2761,(R Z6847 u28 28),Z2761,Z2761⟩,⟨Z4199,Z7494,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4476,(R (R Z7792 u44 44) u116 116),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5216 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2075,Z5750,Z2075,Z2075⟩,⟨(R u121 Z3055 121),Z6987,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4747 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1478 94),(R Z5428 u91 91),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2306,(R Z6716 u16 16),Z2306,Z2306⟩,⟨Z3449,Z7146,Z3449,Z3449⟩⟩,⟨⟨Z548,(R Z4857 u76 76),Z548,Z548⟩,⟨Z1758,(R Z5509 u96 96),Z1758,Z1758⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6793,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7388 u44 44),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z894 84),Z4972,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,(R Z5629 u96 96),Z1924,Z1924⟩,⟨Z2848,Z6863,Z2848,Z2848⟩,⟨(R Z4315 u91 91),(R Z7550 u116 116),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4560,(R (R Z7828 u44 44) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5242 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5778,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7025 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4801 u76 76) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1562,(R Z5448 u91 91),Z1562,Z1562⟩,⟨Z2403,Z6735,Z2403,Z2403⟩,⟨Z3546,(R Z7173 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u79 79),(R Z4883 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨Z2655,Z6813,Z2655,Z2655⟩,⟨(R Z4032 u76 76),(R Z7437 u16 16),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u84 Z998 84),Z4998,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5652 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2866,Z6884,Z2866,Z2866⟩,⟨(R Z4359 u91 91),(R (R Z7628 u44 44) u116 116),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4416,(R Z7733 u28 28),(R u1 Z17 1)⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z5689,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6920,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z265,Z4676,Z265,Z265⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨(R u107 Z2221 107),Z5837,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3351,(R Z7073 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z436,(R Z4824 u76 76),Z436,Z436⟩,⟨(R u65 Z1698 65),(R Z5471 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R Z6762 u116 116),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176)⟩,⟨Z3696,Z7273,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R Z4924 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1862,(R Z5590 u96 96),Z1862,Z1862⟩,⟨Z2683,Z6834,Z2683,Z2683⟩,⟨Z4096,(R (R Z7466 u16 16) u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4452 u96 96),(R (R Z7763 u28 28) u44 44),(R u65 Z34 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5048,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2058,Z5705,Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R (R Z6942 u16 16) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4730,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5305,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2269 107),Z5859,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3388,(R Z7103 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R Z4843 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1743,(R Z5495 u91 91),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z6780 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3825,(R Z7349 u44 44),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z847 65),(R Z4958 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5609 u96 96),Z1899,Z1899⟩,⟨(R (R Z2769 u118 118) u125 125),Z6851,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4211,(R Z7510 u116 116),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4492,(R Z7801 u116 116),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5220 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5765,Z2080,Z2080⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z6992 u28 28),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4769 u76 76) u91 91),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1487,(R (R Z5433 u91 91) u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6720,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7154 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z609,(R Z4862 u76 76),Z609,Z609⟩,⟨Z1762,(R Z5515 u96 96),Z1762,Z1762⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6797,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7394 u44 44),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨(R Z915 u90 90),Z4978,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z5635 u96 96),Z1937,Z1937⟩,⟨Z2852,(R Z6867 u116 116),Z2852,Z2852⟩,⟨(R Z4321 u91 91),(R Z7591 u28 28),(R Z4321 u91 91),(R Z4321 u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4582,(R Z7835 u116 116),(R Z164 u20 20)⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z5786,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3257,Z7030,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4806 u76 76) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1594,(R Z5452 u91 91),Z1594,Z1594⟩,⟨(R Z2426 u43 43),(R Z6744 u44 44),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3613,(R Z7189 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z4887 u76 76),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1824,Z5562,Z1824,Z1824⟩,⟨Z2659,Z6817,Z2659,Z2659⟩,⟨(R Z4044 u76 76),(R (R Z7445 u16 16) u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u84 Z1004 84),Z5005,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),Z5664,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2873,Z6888,Z2873,Z2873⟩,⟨(R Z4367 u91 91),(R Z7641 u116 116),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4424 u96 96),(R (R Z7739 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z1064,Z5035,Z1064,Z1064⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,Z4691,Z270,Z270⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5286,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2225 107),Z5845,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3357,(R Z7077 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4828 u76 76) u96 96),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1704 65),(R Z5483 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6766,Z2489,Z2489⟩,⟨Z3756,(R Z7285 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4929,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R Z1869 u116 116),(R Z5594 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2692 u20 20),(R Z6839 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4103,(R (R Z7472 u16 16) u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4460 u96 96),Z7769,(R u1 Z38 1)⟩,⟨Z1103,Z5053,Z1103,Z1103⟩,⟨Z2064,Z5713,Z2064,Z2064⟩,⟨(R u57 Z3020 57),Z6953,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4737 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z5310,Z1461,Z1461⟩,⟨(R u107 Z2274 107),Z5866,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3424,Z7123,Z3424,Z3424⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4847 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1750,(R Z5499 u91 91),Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R Z6784 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3895 u76 76),Z7363,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4962 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z5613 u96 96),Z1905,Z1905⟩,⟨Z2826,Z6855,Z2826,Z2826⟩,⟨Z4231,(R Z7520 u116 116),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4504,(R Z7810 u116 116),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5228,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z7003,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),(R Z4774 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5438 u91 91) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2336,Z6725,Z2336,Z2336⟩,⟨Z3505,(R Z7159 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4866 u76 76),Z625,Z625⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨Z2613,Z6805,Z2613,Z2613⟩,⟨(R Z4010 u76 76),(R (R Z7407 u16 16) u44 44),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z938 u20 20),(R Z4984 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5641 u96 96),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2856,Z6871,Z2856,Z2856⟩,⟨(R Z4329 u91 91),(R Z7601 u44 44),(R Z4329 u91 91),(R Z4329 u91 91)⟩⟩⟩,⟨⟨⟨Z194,Z4636,(R Z7846 u116 116),Z194⟩,⟨Z1198,Z5253,Z1198,Z1198⟩,⟨Z2164,Z5818,Z2164,Z2164⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7038 u16 16),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4810 u76 76) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5458 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2430,(R Z6749 u16 16),Z2430,Z2430⟩,⟨Z3645,(R Z7195 u16 16),Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z4891 u76 76),Z680,Z680⟩,⟨Z1831,Z5570,Z1831,Z1831⟩,⟨(R Z2663 u116 116),Z6821,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4055,(R (R (R Z7449 u16 16) u28 28) u44 44),Z4055,Z4055⟩⟩,⟨⟨(R u84 Z1013 84),Z5009,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z5669,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2877,Z6892,Z2877,Z2877⟩,⟨Z4376,Z7668,Z4376,Z4376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R Z7716 u116 116),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5015,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2007 71),Z5682,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,(R Z6897 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,Z5260,Z1212,Z1212⟩,⟨(R Z2186 u122 122),Z5823,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3321,Z7063,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4816 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z5463 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2439 107),Z6755,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3663,(R Z7250 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u94 Z690 94),(R Z4897 u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,⟨Z4068,(R (R Z7457 u16 16) u44 44),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4438 u96 96),(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨Z1074,Z5041,Z1074,Z1074⟩,⟨Z2045,Z5698,Z2045,Z2045⟩,⟨(R u57 Z2947 57),Z6931,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,Z4704,Z291,Z291⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5294,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2235 107),Z5851,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4834 u76 76) u96 96),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1724,(R Z5488 u91 91),Z1724,Z1724⟩,⟨(R (R Z2506 u110 110) u128 128),Z6771,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3799,(R Z7300 u16 16),Z3799,Z3799⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨Z1879,(R Z5600 u96 96),Z1879,Z1879⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6844 u28 28) u44 44),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4120,(R (R Z7486 u16 16) u116 116),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4468 u96 96),Z7786,(R u1 Z43 1)⟩,⟨(R u94 Z1119 94),(R Z5212 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2072,Z5746,Z2072,Z2072⟩,⟨(R u121 Z3045 121),(R Z6980 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4744 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1474 94),(R Z5424 u91 91),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2285,Z6713,Z2285,Z2285⟩,⟨Z3445,(R (R Z7133 u28 28) u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z515 u43 43),(R Z4854 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1755,(R Z5504 u91 91),Z1755,Z1755⟩,⟨Z2576,(R (R Z6789 u16 16) u44 44),Z2576,Z2576⟩,⟨(R Z3976 u76 76),(R Z7375 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u26 Z882 26),Z4967,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1921,(R Z5626 u96 96),Z1921,Z1921⟩,⟨Z2836,Z6860,Z2836,Z2836⟩,⟨Z4246,(R (R Z7529 u28 28) u116 116),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4532,Z7824,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5239 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z7018 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z362 71),(R Z4783 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1556,(R Z5444 u91 91),Z1556,Z1556⟩,⟨(R (R Z2346 u110 110) u125 125),Z6730,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,(R (R Z7168 u44 44) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z646 u79 79),(R Z4880 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u107 Z1805 107),Z5530,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2633,Z6810,Z2633,Z2633⟩,⟨(R Z4026 u76 76),(R (R Z7421 u16 16) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R u84 Z950 84),Z4995,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5648 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2862,(R Z6878 u44 44),Z2862,Z2862⟩,⟨(R Z4350 u91 91),Z7615,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4411,(R (R Z7728 u44 44) u116 116),(R u1 Z13 1)⟩,⟨Z1041,Z5019,Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z5686,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6913 u44 44),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z247,Z4670,Z247,Z247⟩,⟨Z1224,Z5270,Z1224,Z1224⟩,⟨(R u107 Z2217 107),Z5829,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3326,(R Z7070 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4821 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z5468 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6759,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3689,(R (R Z7255 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),(R Z4902 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1855,Z5586,Z1855,Z1855⟩,⟨Z2677,Z6830,Z2677,Z2677⟩,⟨Z4084,(R Z7462 u16 16),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4446 u96 96),(R (R Z7757 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨Z2053,Z5702,Z2053,Z2053⟩,⟨(R u121 Z2957 121),(R Z6938 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,Z4722,Z297,Z297⟩,⟨Z1352,Z5300,Z1352,Z1352⟩,⟨(R u107 Z2239 107),Z5856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3384,(R Z7093 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z473,(R Z4839 u76 76),Z473,Z473⟩,⟨Z1735,(R Z5492 u91 91),Z1735,Z1735⟩,⟨(R u57 Z2518 57),(R Z6775 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3822,Z7323,Z3822,Z3822⟩⟩,⟨⟨(R u65 Z840 65),(R Z4954 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R Z5605 u96 96),Z1895,Z1895⟩,⟨Z2764,Z6848,Z2764,Z2764⟩,⟨Z4200,(R Z7499 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4482,(R Z7793 u44 44),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5217 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z5751,Z2076,Z2076⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6988 u44 44),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4748 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1479 94),(R Z5429 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z4858 u76 76),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1759,(R Z5511 u96 96),Z1759,Z1759⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6794,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3992 u76 76) u91 91),Z7389,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨Z897,Z4974,Z897,Z897⟩,⟨Z1925,(R Z5630 u96 96),Z1925,Z1925⟩,⟨Z2849,Z6864,Z2849,Z2849⟩,⟨(R Z4316 u91 91),(R Z7559 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4568,(R Z7830 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5244 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7026,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4802 u76 76) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1563,(R Z5449 u91 91),Z1563,Z1563⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨Z652,(R Z4884 u76 76),Z652,Z652⟩,⟨Z1819,Z5548,Z1819,Z1819⟩,⟨Z2656,(R Z6814 u44 44),Z2656,Z2656⟩,⟨(R Z4036 u76 76),(R (R Z7440 u16 16) u44 44),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R u84 Z999 84),Z4999,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5653,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2868,Z6885,Z2868,Z2868⟩,⟨(R Z4360 u91 91),(R Z7630 u116 116),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4419,(R Z7734 u28 28),(R u1 Z18 1)⟩,⟨Z1053,Z5032,Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z5690,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6921,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z267,Z4684,Z267,Z267⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5275,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2222 107),Z5838,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3352,(R Z7074 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4825 u76 76),Z440,Z440⟩,⟨(R u65 Z1700 65),(R Z5472 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z6763,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3752,(R Z7274 u44 44),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z723 7),Z4925,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1865 u116 116),(R Z5591 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2688 u20 20),(R Z6835 u44 44),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4099,(R Z7469 u16 16),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z35,(R Z4456 u96 96),(R (R (R Z7764 u28 28) u44 44) u116 116),Z35⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5049,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2059,Z5706,Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6944 u16 16) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4732,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5306,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2270 107),Z5860,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3390,(R Z7105 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4844 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1744,(R Z5496 u91 91),Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z6781 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3854,Z7350,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R Z4959 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,(R Z5610 u96 96),Z1900,Z1900⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6852 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4216,(R Z7512 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,Z7803,(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5221 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2081,Z5766,Z2081,Z2081⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6994 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z334,(R (R Z4771 u76 76) u96 96),Z334,Z334⟩,⟨Z1490,(R (R Z5435 u91 91) u96 96),Z1490,Z1490⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6721 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7155,Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4863 u76 76),Z620,Z620⟩,⟨Z1763,(R Z5516 u96 96),Z1763,Z1763⟩,⟨(R (R Z2610 u116 116) u122 122),Z6799,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R Z4002 u76 76),Z7396,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z917,(R Z4979 u96 96),Z917,Z917⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5636 u96 96),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2853,Z6868,Z2853,Z2853⟩,⟨(R Z4322 u91 91),(R (R Z7593 u28 28) u44 44),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4584,(R Z7839 u44 44),(R u84 Z179 84)⟩,⟨Z1184,Z5250,Z1184,Z1184⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z5787,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7032 u44 44) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4807 u76 76) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5453 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R Z2427 u43 43),Z6745,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3641,(R Z7191 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4888 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1825,Z5563,Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4045 u76 76),(R (R Z7446 u16 16) u28 28),(R Z4045 u76 76),(R Z4045 u76 76)⟩⟩,⟨⟨(R u84 Z1007 84),Z5006,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),Z5665,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,Z6889,Z2874,Z2874⟩,⟨(R Z4371 u96 96),(R (R Z7648 u28 28) u44 44),(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4427 u96 96),(R Z7741 u28 28),(R u65 Z22 65)⟩,⟨Z1067,Z5036,Z1067,Z1067⟩,⟨Z2035,Z5694,Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z6927,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,Z4696,Z271,Z271⟩,⟨(R u57 Z1248 57),Z5287,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),Z5846,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3359,(R (R Z7078 u16 16) u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4830 u76 76) u96 96),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1712,(R Z5484 u91 91),Z1712,Z1712⟩,⟨Z2498,Z6767,Z2498,Z2498⟩,⟨Z3757,(R (R Z7288 u44 44) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4930,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1871,(R Z5595 u96 96),Z1871,Z1871⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩,⟨Z4104,(R (R Z7475 u16 16) u44 44),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4462 u96 96),(R Z7774 u116 116),(R u1 Z39 1)⟩,⟨(R u94 Z1107 94),Z5056,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2067,Z5715,Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z6957 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4738 u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5312,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2276 107),Z5868,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3425,(R Z7124 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z493,(R Z4848 u76 76),Z493,Z493⟩,⟨Z1751,(R Z5500 u91 91),Z1751,Z1751⟩,⟨(R u121 Z2550 121),(R Z6785 u16 16),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3935,Z7364,Z3935,Z3935⟩⟩,⟨⟨(R u65 Z856 65),(R Z4963 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R Z5614 u96 96),Z1911,Z1911⟩,⟨Z2827,Z6856,Z2827,Z2827⟩,⟨Z4232,(R Z7522 u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z88,Z4506,(R Z7815 u116 116),Z88⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z5770,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7004,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4776 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5439 u91 91) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2339,Z6726,Z2339,Z2339⟩,⟨Z3506,(R Z7163 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z631,(R Z4867 u76 76),Z631,Z631⟩,⟨(R Z1789 u43 43),Z5524,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z6806,Z2619,Z2619⟩,⟨(R Z4012 u76 76),(R Z7415 u16 16),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z940 u20 20),(R Z4985 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5642 u96 96),Z1951,Z1951⟩,⟨Z2857,(R Z6872 u116 116),Z2857,Z2857⟩,⟨(R Z4345 u91 91),(R Z7603 u116 116),(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4640,(R (R Z7849 u44 44) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),Z5255,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,Z5819,Z2171,Z2171⟩,⟨(R Z3263 u125 125),Z7048,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4811 u76 76) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5459 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u107 Z2432 107),Z6751,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3647,(R Z7197 u16 16),Z3647,Z3647⟩⟩,⟨⟨(R u94 Z681 94),(R Z4892 u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1834,Z5571,Z1834,Z1834⟩,⟨(R Z2664 u116 116),Z6822,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4056,(R (R Z7450 u16 16) u28 28),Z4056,Z4056⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5010,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5670,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6893,Z2878,Z2878⟩,⟨Z4381,(R Z7671 u116 116),Z4381,Z4381⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4400,Z7717,(R u1 Z6 1)⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5683,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6898,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4662,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1215 84),Z5266,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5825,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3322,(R Z7064 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4818 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R Z5465 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),Z6756,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3666,(R Z7251 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u94 Z692 94),(R Z4899 u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨Z2671,(R Z6827 u116 116),Z2671,Z2671⟩,⟨(R Z4072 u96 96),(R Z7458 u16 16),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4439 u96 96),(R (R Z7750 u28 28) u44 44),(R u65 Z28 65)⟩,⟨Z1075,Z5042,Z1075,Z1075⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6932 u16 16),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z294,Z4706,Z294,Z294⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5296,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2236 107),Z5852,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4836 u76 76) u96 96),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1726,(R Z5489 u91 91),Z1726,Z1726⟩,⟨Z2507,Z6772,Z2507,Z2507⟩,⟨Z3800,(R Z7301 u16 16),Z3800,Z3800⟩⟩,⟨⟨(R u1 Z814 1),Z4936,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z5601 u96 96),Z1885,Z1885⟩,⟨Z2757,(R Z6845 u28 28),Z2757,Z2757⟩,⟨(R Z4195 u91 91),(R (R Z7488 u16 16) u116 116),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4472,(R Z7787 u44 44),(R u1 Z44 1)⟩,⟨(R Z1125 u118 118),(R Z5214 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2073,Z5748,Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z6981,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4745 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1475 94),(R Z5425 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2294 u76 76),Z6714,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,Z7140,Z3446,Z3446⟩⟩,⟨⟨(R Z519 u43 43),(R Z4855 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1756,(R Z5507 u91 91),Z1756,Z1756⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6790 u16 16),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z3982 u76 76),(R Z7379 u44 44),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u26 Z884 26),Z4969,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1922,(R Z5627 u96 96),Z1922,Z1922⟩,⟨Z2839,(R Z6861 u116 116),Z2839,Z2839⟩,⟨Z4248,(R Z7544 u116 116),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4544,(R Z7825 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5240 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5775,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7020 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4799 u76 76) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,(R Z5446 u91 91),Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z6732,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,(R Z7169 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z647 u79 79),(R Z4881 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u107 Z1808 107),Z5531,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,Z6811,Z2651,Z2651⟩,⟨(R Z4028 u76 76),(R Z7427 u16 16),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R Z969 u91 91),Z4996,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1973 u118 118),(R Z5650 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,(R (R Z6879 u44 44) u116 116),Z2863,Z2863⟩,⟨(R Z4352 u91 91),(R Z7616 u116 116),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4412,(R Z7729 u44 44),(R u1 Z14 1)⟩,⟨Z1044,Z5020,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5687,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z6917 u16 16),Z2914,Z2914⟩⟩,⟨⟨Z261,Z4671,Z261,Z261⟩,⟨(R u84 Z1227 84),Z5271,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2219 107),Z5833,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3327,(R Z7071 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R Z4822 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R Z5469 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z6760 u44 44),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3691,(R Z7261 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R Z4903 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,(R Z5587 u96 96),Z1857,Z1857⟩,⟨Z2678,Z6832,Z2678,Z2678⟩,⟨Z4090,(R Z7463 u16 16),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4448 u96 96),(R (R Z7759 u28 28) u44 44),(R u65 Z32 65)⟩,⟨Z1082,Z5046,Z1082,Z1082⟩,⟨Z2054,Z5703,Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z6939 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,Z4724,Z298,Z298⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z5857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩,⟨⟨Z484,(R Z4841 u76 76),Z484,Z484⟩,⟨Z1740,(R Z5493 u91 91),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6776,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,(R Z7339 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z843 65),(R Z4955 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5606 u96 96),Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),Z6849,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4204 u96 96),Z7503,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4484,Z7798,(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5218 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2077,Z5752,Z2077,Z2077⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6989,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1481 94),(R Z5430 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2313,Z6718,Z2313,Z2313⟩,⟨Z3491,(R Z7148 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z4860 u76 76),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1760,(R Z5513 u96 96),Z1760,Z1760⟩,⟨Z2596,Z6795,Z2596,Z2596⟩,⟨(R Z3996 u76 76),(R Z7390 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R u84 Z903 84),Z4976,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1928,(R Z5631 u96 96),Z1928,Z1928⟩,⟨Z2850,(R Z6865 u44 44),Z2850,Z2850⟩,⟨(R (R Z4319 u91 91) u96 96),Z7587,(R (R Z4319 u91 91) u96 96),(R (R Z4319 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z4570,Z7831,Z141⟩,⟨(R u71 Z1174 71),(R Z5245 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,(R Z7027 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4803 u76 76) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1566,(R Z5450 u91 91),Z1566,Z1566⟩,⟨Z2411,Z6742,Z2411,Z2411⟩,⟨Z3550,(R Z7184 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z657,(R Z4885 u76 76),Z657,Z657⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨Z2657,Z6815,Z2657,Z2657⟩,⟨(R Z4040 u76 76),(R (R Z7442 u16 16) u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u84 Z1001 84),Z5000,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨Z2869,(R Z6886 u16 16),Z2869,Z2869⟩,⟨(R Z4362 u91 91),Z7631,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4420,(R Z7735 u28 28),(R u65 Z19 65)⟩,⟨Z1058,Z5033,Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6923,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z268,Z4686,Z268,Z268⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5276,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2223 107),Z5841,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3353,(R Z7075 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4826 u76 76) u96 96),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1701 65),(R Z5481 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,(R Z6764 u16 16),Z2485,Z2485⟩,⟨Z3753,(R Z7276 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z725 7),Z4926,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1867 u116 116),(R Z5592 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2689 u20 20),Z6836,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4100,(R (R Z7470 u16 16) u44 44),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4458 u96 96),(R (R Z7765 u28 28) u44 44),(R u1 Z36 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5050,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2061,Z5707,Z2061,Z2061⟩,⟨Z3018,(R Z6945 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R Z4734 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),Z5308,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨(R u107 Z2271 107),Z5862,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3413,Z7107,Z3413,Z3413⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4845 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1746,(R Z5497 u91 91),Z1746,Z1746⟩,⟨(R u121 Z2544 121),(R Z6782 u16 16),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3866,(R (R Z7358 u28 28) u44 44),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z851 65),(R Z4960 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5611 u96 96),Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z6853,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4223,Z7513,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4496,(R Z7806 u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5223,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2082,Z5767,Z2082,Z2082⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z6997 u28 28) u44 44),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4772 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1499 u125 125),(R (R Z5436 u91 91) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z6722,Z2332,Z2332⟩,⟨Z3501,(R Z7156 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4864 u76 76),Z621,Z621⟩,⟨Z1764,(R Z5518 u96 96),Z1764,Z1764⟩,⟨(R (R Z2611 u118 118) u122 122),Z6800,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R Z4004 u76 76),(R (R Z7401 u16 16) u28 28),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z932,(R Z4981 u96 96),Z932,Z932⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5637 u96 96),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2854,Z6869,Z2854,Z2854⟩,⟨(R Z4323 u91 91),(R (R Z7595 u28 28) u116 116),(R Z4323 u91 91),(R Z4323 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4626,(R (R Z7844 u44 44) u116 116),(R u84 Z186 84)⟩,⟨Z1196,Z5251,Z1196,Z1196⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5788,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7034 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4808 u76 76) u91 91),Z387,Z387⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5454 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u107 Z2428 107),(R Z6746 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3642,(R (R Z7192 u16 16) u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z4889 u76 76),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1828,Z5564,Z1828,Z1828⟩,⟨(R Z2661 u116 116),(R Z6819 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4046 u76 76),(R (R Z7447 u16 16) u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩,⟨⟨(R u84 Z1008 84),Z5007,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z5666,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2875,Z6890,Z2875,Z2875⟩,⟨(R Z4372 u96 96),(R (R Z7650 u28 28) u116 116),(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4428 u96 96),(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z1070,Z5038,Z1070,Z1070⟩,⟨Z2041,Z5695,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z6928 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z286,Z4698,Z286,Z286⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2232 107),Z5848,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,(R Z7079 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z453,(R (R Z4831 u76 76) u96 96),Z453,Z453⟩,⟨Z1713,(R Z5485 u91 91),Z1713,Z1713⟩,⟨(R (R Z2501 u110 110) u128 128),Z6768,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3793,(R Z7295 u16 16),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4931,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1873,(R Z5596 u96 96),Z1873,Z1873⟩,⟨Z2735,(R Z6841 u28 28),Z2735,Z2735⟩,⟨Z4107,(R (R Z7481 u16 16) u116 116),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4464 u96 96),Z7777,(R u1 Z40 1)⟩,⟨(R u94 Z1110 94),(R (R Z5209 u91 91) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2068,Z5716,Z2068,Z2068⟩,⟨(R u57 Z3029 57),Z6973,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4739 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5419 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2279,Z5869,Z2279,Z2279⟩,⟨Z3427,(R Z7126 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z496,(R Z4849 u76 76),Z496,Z496⟩,⟨Z1752,(R Z5501 u91 91),Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R Z6786 u16 16),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3962,(R Z7366 u44 44),Z3962,Z3962⟩⟩,⟨⟨Z859,(R Z4964 u91 91),Z859,Z859⟩,⟨Z1914,(R Z5615 u96 96),Z1914,Z1914⟩,⟨Z2828,Z6857,Z2828,Z2828⟩,⟨Z4236,(R Z7523 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4508,(R Z7819 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5235 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5771,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7005 u44 44),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4777 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R Z5440 u91 91) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6727 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3517,Z7164,Z3517,Z3517⟩⟩,⟨⟨Z632,(R Z4876 u76 76),Z632,Z632⟩,⟨(R Z1790 u43 43),Z5526,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z6807,Z2620,Z2620⟩,⟨(R Z4018 u76 76),(R Z7416 u16 16),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R Z942 u20 20),(R Z4989 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z5645 u96 96),Z1954,Z1954⟩,⟨Z2858,(R Z6874 u44 44),Z2858,Z2858⟩,⟨(R Z4346 u91 91),Z7612,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R (R Z7851 u44 44) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z5256,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z5820,Z2177,Z2177⟩,⟨Z3317,(R Z7049 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4812 u76 76) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5460 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2433 107),Z6752,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3649,(R (R Z7198 u16 16) u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u94 Z684 94),(R Z4893 u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨Z2665,Z6823,Z2665,Z2665⟩,⟨(R Z4063 u91 91),(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5011,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5671,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z6894,Z2884,Z2884⟩,⟨Z4383,Z7704,Z4383,Z4383⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4403,(R Z7719 u44 44),(R u1 Z7 1)⟩,⟨Z1032,Z5017,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z5684,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6899 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1220 84),Z5267,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5826,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3323,(R Z7066 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4819 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5466 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u79 79),Z6757,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3668,(R Z7252 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u94 Z695 94),(R Z4900 u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1849,Z5582,Z1849,Z1849⟩,⟨Z2672,Z6828,Z2672,Z2672⟩,⟨Z4076,(R (R Z7459 u16 16) u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4440 u96 96),(R (R Z7752 u28 28) u116 116),(R u65 Z29 65)⟩,⟨Z1076,Z5043,Z1076,Z1076⟩,⟨Z2048,Z5700,Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z6934 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,Z4708,Z295,Z295⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5297,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2237 107),Z5854,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3380,Z7089,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4837 u76 76) u96 96),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1729,(R Z5490 u91 91),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3818,(R (R Z7303 u16 16) u44 44),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5602 u96 96),Z1893,Z1893⟩,⟨Z2758,(R (R Z6846 u28 28) u116 116),Z2758,Z2758⟩,⟨(R Z4196 u91 91),(R Z7491 u28 28),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4474,(R Z7789 u116 116),(R u65 Z62 65)⟩,⟨Z1129,(R Z5215 u91 91),Z1129,Z1129⟩,⟨Z2074,Z5749,Z2074,Z2074⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6983,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4746 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1476 94),(R Z5426 u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3447,(R Z7141 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4856 u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1757,(R Z5508 u91 91),Z1757,Z1757⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6791 u16 16) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z3984 u76 76),(R Z7384 u44 44),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R Z887 u20 20),Z4971,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,(R Z5628 u96 96),Z1923,Z1923⟩,⟨Z2847,Z6862,Z2847,Z2847⟩,⟨Z4251,Z7547,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R Z7827 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5241 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5777,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7022,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4800 u76 76) u91 91) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1560,(R Z5447 u91 91),Z1560,Z1560⟩,⟨Z2401,(R Z6733 u16 16),Z2401,Z2401⟩,⟨Z3545,(R Z7170 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z649 u79 79),(R Z4882 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨Z2652,Z6812,Z2652,Z2652⟩,⟨(R Z4030 u76 76),(R (R Z7430 u16 16) u44 44),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u84 Z997 84),Z4997,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5651 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2865,(R Z6881 u116 116),Z2865,Z2865⟩,⟨(R Z4358 u91 91),Z7622,(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4415,(R Z7732 u116 116),(R u1 Z15 1)⟩,⟨Z1046,Z5029,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5688,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6919,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z262,Z4674,Z262,Z262⟩,⟨(R Z1232 u96 96),Z5272,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u107 Z2220 107),Z5835,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3328,(R (R Z7072 u16 16) u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z4823 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),(R Z5470 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6761,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3694,Z7262,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z720 7),(R Z4922 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z5588 u96 96),Z1859,Z1859⟩,⟨Z2680,Z6833,Z2680,Z2680⟩,⟨Z4092,(R (R Z7464 u16 16) u44 44),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4450 u96 96),(R (R Z7761 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z1088,Z5047,Z1088,Z1088⟩,⟨Z2055,Z5704,Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z6940 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4727,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,Z5302,Z1359,Z1359⟩,⟨(R u107 Z2241 107),Z5858,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3386,Z7102,Z3386,Z3386⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4842 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1741,(R Z5494 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R Z6777 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3824,Z7348,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z845 65),(R Z4956 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z5607 u96 96),Z1898,Z1898⟩,⟨(R (R Z2767 u118 118) u125 125),Z6850,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4208,Z7506,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4486,(R Z7799 u44 44),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5219 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z5761,Z2078,Z2078⟩,⟨Z3071,(R Z6990 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R Z4750 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,(R (R Z5431 u91 91) u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6719,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3495,Z7153,Z3495,Z3495⟩⟩,⟨⟨Z599,(R Z4861 u76 76),Z599,Z599⟩,⟨Z1761,(R Z5514 u96 96),Z1761,Z1761⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6796 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7391,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨(R u84 Z906 84),Z4977,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,(R Z5632 u96 96),Z1931,Z1931⟩,⟨Z2851,Z6866,Z2851,Z2851⟩,⟨(R (R Z4320 u91 91) u96 96),(R Z7588 u28 28),(R (R Z4320 u91 91) u96 96),(R (R Z4320 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4580,(R Z7833 u44 44),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5246 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨Z3255,Z7028,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4805 u76 76) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1579,(R Z5451 u91 91),Z1579,Z1579⟩,⟨Z2415,Z6743,Z2415,Z2415⟩,⟨Z3610,Z7185,Z3610,Z3610⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z4886 u76 76),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨Z2658,(R Z6816 u116 116),Z2658,Z2658⟩,⟨(R Z4042 u76 76),(R (R Z7444 u16 16) u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u84 Z1002 84),Z5001,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z5662,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2872,Z6887,Z2872,Z2872⟩,⟨(R Z4364 u91 91),Z7634,(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4422 u96 96),(R (R Z7737 u28 28) u44 44),(R u65 Z20 65)⟩,⟨Z1060,Z5034,Z1060,Z1060⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6925,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z269,Z4688,Z269,Z269⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5285,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2224 107),Z5842,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3355,(R Z7076 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4827 u76 76) u96 96),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u65 Z1703 65),(R Z5482 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z6765,Z2487,Z2487⟩,⟨Z3754,(R Z7283 u44 44),Z3754,Z3754⟩⟩,⟨⟨Z799,Z4927,Z799,Z799⟩,⟨(R Z1868 u116 116),(R Z5593 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2691 u20 20),Z6838,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4102,(R Z7471 u16 16),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4459 u96 96),(R (R Z7766 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5052,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2062,Z5712,Z2062,Z2062⟩,⟨(R u57 Z3019 57),Z6950,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4736 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z5864,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3422,Z7113,Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),(R Z4846 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1749,(R Z5498 u91 91),Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3868,(R (R Z7360 u28 28) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z853 65),(R Z4961 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z5612 u96 96),Z1903,Z1903⟩,⟨Z2825,(R Z6854 u116 116),Z2825,Z2825⟩,⟨Z4224,Z7516,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4498,Z7809,(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5227,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z6999 u28 28) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4773 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5437 u91 91) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2334,Z6724,Z2334,Z2334⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z4865 u76 76),Z623,Z623⟩,⟨(R Z1787 u43 43),(R Z5519 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6803,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R Z4008 u76 76),(R Z7404 u16 16),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z935,(R Z4983 u96 96),Z935,Z935⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5638 u96 96),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2855,(R Z6870 u44 44),Z2855,Z2855⟩,⟨(R Z4324 u91 91),Z7598,(R Z4324 u91 91),(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4628,(R Z7845 u44 44),(R Z189 u76 76)⟩,⟨Z1197,Z5252,Z1197,Z1197⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z5817,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7035,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4809 u76 76) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5457 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2429,Z6748,Z2429,Z2429⟩,⟨Z3644,(R Z7193 u16 16),Z3644,Z3644⟩⟩,⟨⟨Z679,(R Z4890 u76 76),Z679,Z679⟩,⟨Z1830,Z5566,Z1830,Z1830⟩,⟨(R Z2662 u116 116),Z6820,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4048 u76 76),(R (R Z7448 u16 16) u28 28),(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩,⟨⟨(R u84 Z1010 84),Z5008,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),Z5667,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2876,(R Z6891 u28 28),Z2876,Z2876⟩,⟨Z4374,Z7654,Z4374,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4430 u96 96),(R (R Z7744 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z1072,Z5039,Z1072,Z1072⟩,⟨Z2042,Z5696,Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z6929,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4700,Z288,Z288⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2233 107),Z5849,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R (R Z7080 u16 16) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4832 u76 76) u96 96),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1717,(R Z5486 u91 91),Z1717,Z1717⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6769 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3794,(R Z7298 u16 16),Z3794,Z3794⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4932,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1874,(R Z5597 u96 96),Z1874,Z1874⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6842 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4112,(R (R (R Z7484 u16 16) u44 44) u116 116),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4466 u96 96),(R Z7778 u44 44),(R u1 Z41 1)⟩,⟨Z1114,(R Z5210 u91 91),Z1114,Z1114⟩,⟨Z2070,Z5730,Z2070,Z2070⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4741 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5421 u91 91),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2280,Z5871,Z2280,Z2280⟩,⟨Z3428,(R Z7128 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z499,(R Z4852 u76 76),Z499,Z499⟩,⟨Z1753,(R Z5502 u91 91),Z1753,Z1753⟩,⟨Z2556,(R Z6787 u16 16),Z2556,Z2556⟩,⟨Z3966,Z7367,Z3966,Z3966⟩⟩,⟨⟨Z864,(R Z4965 u91 91),Z864,Z864⟩,⟨Z1919,(R Z5616 u96 96),Z1919,Z1919⟩,⟨Z2830,Z6858,Z2830,Z2830⟩,⟨Z4240,(R Z7524 u28 28),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4510,Z7822,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5236 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7006,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4778 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R (R Z5441 u91 91) u96 96),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z6728,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,(R Z7165 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z635,(R Z4877 u76 76),Z635,Z635⟩,⟨(R Z1791 u43 43),Z5527,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2623,(R Z6808 u28 28),Z2623,Z2623⟩,⟨(R Z4020 u76 76),(R Z7418 u16 16),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z943,Z4992,Z943,Z943⟩,⟨Z1957,(R Z5646 u96 96),Z1957,Z1957⟩,⟨Z2859,Z6875,Z2859,Z2859⟩,⟨(R Z4347 u91 91),Z7613,(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4645,(R Z7852 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),Z5257,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5821,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3318,(R Z7051 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5461 u91 91),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2435,Z6753,Z2435,Z2435⟩,⟨Z3651,(R (R Z7200 u16 16) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u94 Z686 94),(R Z4895 u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1842 u44 44) u164 164),Z5575,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,⟨Z2667,Z6824,Z2667,Z2667⟩,⟨(R Z4064 u91 91),(R Z7454 u16 16),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5013,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),Z5680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z6895,Z2885,Z2885⟩,⟨Z4392,Z7713,Z4392,Z4392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32690 ok32690)
