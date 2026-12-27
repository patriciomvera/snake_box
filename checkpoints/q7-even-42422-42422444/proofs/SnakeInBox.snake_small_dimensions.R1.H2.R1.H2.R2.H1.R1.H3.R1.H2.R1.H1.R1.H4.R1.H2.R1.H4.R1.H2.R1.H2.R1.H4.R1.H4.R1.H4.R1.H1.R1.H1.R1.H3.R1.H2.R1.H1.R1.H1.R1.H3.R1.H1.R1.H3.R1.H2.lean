import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 112163071459386) (lf 15637815461) (lf 15637815461)) (node (lf 1071978771065200842) (lf 16443031590) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884563509310) (lf 1044931877553242160) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 614411) (lf 117657945423896) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 1035933475868033088) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 16846225512) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 936859779073704010) (lf 3178801) (lf 3178801))) (node (node (lf 14295441555) (lf 109962706092090) (lf 14295441555) (lf 14295441555)) (node (lf 175926223028272) (lf 1008923972731666518) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 675614715594063880) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 12819095707) (lf 8265096207105371308084) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 1103475376589717516) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 855766397270605846) (lf 974899) (lf 974899)) (lf 1116991672695062580))) (node (node (node (lf 1597575) (lf 136355146457208) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 14227767354) (lf 129204361715875) (lf 129204361715875)) (node (lf 1008921229322190992) (lf 16443064362) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 720966) (lf 3514795) (lf 3514795))) (node (node (lf 647185) (lf 1409052) (lf 647185) (lf 647185)) (node (lf 169328347856932) (lf 9150548940839411433544) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 1130534361105285182) (lf 122610245066955) (lf 122610245066955)) (lf 3277119)) (node (node (lf 84023517546408279848181766) (lf 14228488276) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 1117012562812010586) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996386) (lf 114358336749576) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3219847)) (node (node (lf 1008911880251703440) (lf 900819985864540214) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 855768597501820954) (lf 1728691) (lf 1728691)) (lf 117656804573242))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (node (lf 846773498580123812) (lf 128658296324154) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 1130534359763107882) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 130857453863016) (lf 3244303) (lf 3244303))) (node (node (lf 1695903) (lf 900825483422728220) (lf 1695903) (lf 1695903)) (node (lf 855784546461073558) (lf 1035944476218802260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701915) (lf 138003608223814) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 153937533673494) (lf 126455380951142) (lf 153937533673494) (lf 153937533673494)) (node (lf 117111478853765) (lf 136355146350712) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411962059) (lf 74772696842248) (lf 131407411962059) (lf 131407411962059)) (lf 3892543499)) (node (node (lf 1351717) (lf 1053947878135300150) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 1130500273828397082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130743) (lf 111061815083046) (lf 16712130743) (lf 16712130743)) (lf 13422878792))) (node (node (node (lf 1368199) (lf 7822320290746845429784) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 9150539929242110165056) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1103512762401538096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3440925) (lf 8560289153779092930622) (lf 3440925) (lf 3440925))) (node (node (lf 14026940553) (lf 1916956) (lf 14026940553) (lf 14026940553)) (node (lf 35738356244535) (lf 981901275455766612) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 1103512764549021776) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490135)) (node (node (lf 981871590588432522) (lf 1035926877187293236) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 134699301781512) (lf 1646665) (lf 1646665)) (node (lf 131407344877742) (lf 855760899712466956) (lf 131407344877742) (lf 131407344877742)) (lf 123156846174304)) (node (node (lf 88859811120685952352403462) (lf 8265123229802647207990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 16845668388) (lf 5436465227) (lf 5436465227)) (node (lf 140754200461544) (lf 8781650069469870669862) (lf 140754200461544) (lf 140754200461544)) (lf 116557293273172)))) (node (node (node (node (lf 286739) (lf 123154363039840) (lf 286739) (lf 286739)) (node (lf 127555161342116) (lf 1008911876090232890) (lf 127555161342116) (lf 127555161342116)) (node (lf 53331750363153) (lf 134701315047462) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248821441) (lf 12751257662) (lf 17248821441) (lf 17248821441))) (node (node (lf 1663115) (lf 8265123213309972791320) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 1035940077903855688) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1130511271360757822) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424565) (lf 1044949469739286608) (lf 3424565) (lf 3424565))) (node (node (lf 14295670937) (lf 15704883258) (lf 14295670937) (lf 14295670937)) (node (lf 21475369008) (lf 14362329174) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 7010501413119470108680) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 14966841503) (lf 8265123228703135580212) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 16442818572) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 1071939182068809750) (lf 2007267) (lf 2007267)) (lf 100064618299446))) (node (node (node (lf 1335443) (lf 10200776728) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 117656200593466) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 1130511270018580522) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 13556711498) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 954862082686615580) (lf 1187979) (lf 1187979)) (node (lf 12685058213) (lf 981894678385999944) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956933029609626) (lf 134703328460868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440961)) (node (node (lf 100615985504407) (lf 1008923975818674262) (lf 100615985504407) (lf 100615985504407)) (node (lf 14161584323) (lf 15033417824) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996326) (lf 130851011411976) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3408255)) (node (node (lf 2885984291) (lf 12214288438) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 16442900502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007221) (lf 11006427172) (lf 2007221) (lf 2007221)) (lf 475147))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 918844288031850560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916741) (lf 1130507971886301232) (lf 14295916741) (lf 14295916741)) (node (lf 3162391) (lf 8191237178713918963774) (lf 3162391) (lf 3162391))) (node (node (lf 1140957193) (lf 12885426204) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 15436709990) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105784551419033653416149022) (lf 138004682096710) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260747)) (node (node (lf 1253513) (lf 7084369478396991160372) (lf 1253513) (lf 1253513)) (node (lf 918844288368394372) (lf 1130488177992351752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1126030764498763978) (lf 999873890375893000) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 9060728860)) (node (node (lf 11611185315) (lf 9150485880549023481910) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 137999044624410) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117028512710705334) (lf 127554489745446) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1671303))) (node (node (node (lf 9740205138888510980100) (lf 1053952274168610840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 8265123235300205346880) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 16443277380) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 107758045675588) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 126452293746716) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 1008922873220038740) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 134706147213400) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 1302559) (lf 918839889179967540) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1130517864806744072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1076488969238724782) (lf 1044912086343942156) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 136350985674872)) (node (node (lf 12282355879) (lf 981884782781349942) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (node (lf 2056413) (lf 127554758180906) (lf 2056413) (lf 2056413)) (lf 14362001419)))) (node (node (node (node (lf 1106053) (lf 15436177510) (lf 1106053) (lf 1106053)) (node (lf 127555161325704) (lf 1116998268757737530) (lf 127555161325704) (lf 127555161325704)) (node (lf 123709085573321) (lf 134701315194918) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 127556100358206) (lf 3195139) (lf 3195139))) (node (node (lf 1206973497100812292) (lf 9150593950447406153752) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170915) (lf 116561655005256) (lf 12148170915) (lf 12148170915)) (node (lf 103971162662587912732344344) (lf 1130517868430622782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3424567) (lf 1071984262045827160) (lf 3424567) (lf 3424567))) (node (node (lf 116560313385106) (lf 105564660023360) (lf 116560313385106) (lf 116560313385106)) (node (lf 141300197744817) (lf 9150593986731289870426) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 96766150443016) (lf 61029942616103) (lf 61029942616103)) (lf 3375481)) (node (node (lf 12953264273) (lf 123157382692916) (lf 12953264273) (lf 12953264273)) (node (lf 128106595131529) (lf 137998105100300) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651)) (lf 963870384875814966))) (node (node (node (lf 1089541) (lf 963864888458526744) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 128657490919482) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 122059750096976) (lf 3326217) (lf 3326217))) (node (node (lf 1695889) (lf 100059450884124) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1008916276150272072) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 1103512763743715396) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 118209782210711) (lf 14631141466) (lf 118209782210711) (lf 118209782210711)) (node (lf 1017928978064244931) (lf 15705358438) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7047274569) (lf 855758701897170952) (lf 7047274569) (lf 7047274569)) (lf 117656804573195)) (node (node (lf 12013838499) (lf 100064014319670) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 137998776188950) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147479) (lf 855774095059959844) (lf 8121147479) (lf 8121147479)) (lf 9060728890))) (node (node (node (lf 13221798021) (lf 112160387055640) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 981896881838440512) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1130514568956166192) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 104459510792254) (lf 3326231) (lf 3326231))) (node (node (lf 5435957257) (lf 109959619084316) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 128658297159782) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 1130525565817438282) (lf 123710025195679) (lf 123710025195679)) (lf 3244369)) (node (node (lf 50031738724379) (lf 819754096684089396) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151028807) (lf 1130494775062216712) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444022773874507946) (lf 693631314334793740) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 11543863354)) (node (node (lf 11611185285) (lf 13691699254) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 1130534358689366042) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307161192) (lf 8191210143922015158310) (lf 206716307161192) (lf 206716307161192)) (lf 963886877818667092))) (node (node (node (lf 10268844169) (lf 7896161310237346398232) (lf 10268844169) (lf 10268844169)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 16845979722) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 999910174259494982) (lf 3227943) (lf 3227943))) (node (node (lf 1466515) (lf 12081004596) (lf 1466515) (lf 1466515)) (node (lf 106115691372703) (lf 14228111444) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556769360) (lf 1103512765488545886) (lf 193520556769360) (lf 193520556769360)) (lf 3539291)) (node (node (lf 4228112407) (lf 105565196386356) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 1103509461182251016) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944145) (lf 747680006213517334) (lf 7449944145) (lf 7449944145)) (lf 900818890580885556)) (node (node (lf 8486322024707295297670) (lf 15704965174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1130525563267301412) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 11811881008) (lf 2105533) (lf 2105533)) (lf 1117010364661170262)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 1342104577880973322) (lf 109959619084346) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085524113) (lf 1103509463195516966) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 13154058308) (lf 3293443) (lf 3293443))) (node (node (lf 918813498284261508) (lf 136349643374616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 819754100241744018) (lf 8043744296414825070664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440955)) (node (node (lf 1237015) (lf 109962706534472) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151792) (lf 14630764634) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805726957799) (lf 104462731952136) (lf 135805726957799) (lf 135805726957799)) (lf 3473785)) (node (node (lf 105563720712336) (lf 136351522422836) (lf 105563720712336) (lf 105563720712336)) (node (lf 1044949476249731208) (lf 1103509461450686476) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056403) (lf 10335338522) (lf 2056403) (lf 2056403)) (lf 12214951990))) (node (node (node (lf 2483134469) (lf 1116987275789402136) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 15435874362) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 1130525563669954602) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 15570108504) (lf 3293453) (lf 3293453))) (node (node (lf 1302663) (lf 1116992771199516700) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 13422805064) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 138002668585030) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 7896026205551489900678) (lf 1917100) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111478853827) (lf 1917054) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712016103) (lf 7674728314962298044424) (lf 16712016103) (lf 16712016103)) (lf 963853892201398296)) (node (node (lf 15235080355) (lf 8043645207327418089526) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 1130525562327777302) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800631) (lf 96768163708966) (lf 8523800631) (lf 8523800631)) (lf 12886007872))) (node (node (node (lf 319495) (lf 83571339903000) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 8043735284817523802176) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1103503966308384816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 936853182003937342) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 14630469660) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 1053959974776651860) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099679) (lf 1103503968455868496) (lf 122610245099679) (lf 122610245099679)) (lf 3424597)) (node (node (lf 120407194820755) (lf 954862082686664756) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 16845438984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 104463000387596) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116559776407636)) (node (node (lf 56628540203047) (lf 8265105215404137693238) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989769868) (lf 1130496975964553252) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058410315284712) (lf 999890383050162214) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 14227767307))) (node (node (node (lf 1138699) (lf 9150539907251877609496) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430800) (lf 15705047104) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106505241) (lf 2056280) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162411) (lf 127550328864838) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 1035927981396901942) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 981902374967394390) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305041) (lf 76974940848136) (lf 15101305041) (lf 15101305041)) (lf 3318163)) (node (node (lf 1302679) (lf 918844287226544180) (lf 1302679) (lf 1302679)) (node (lf 57729796874309) (lf 1130485979237498892) (lf 57729796874309) (lf 57729796874309)) (node (lf 860209) (lf 10067050518) (lf 860209) (lf 860209)) (lf 12080701492)) (node (node (lf 11879637129) (lf 1035927978309894198) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 1103475378334548006) (lf 16040730831) (lf 16040730831)) (node (lf 1153058959936684220) (lf 855780690921766960) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 128657491320922))))) (node (node (node (node (node (lf 286725) (lf 15033171979) (lf 286725) (lf 286725)) (node (lf 15637717129) (lf 954868679756480570) (lf 15637717129) (lf 15637717129)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 1071953475720118320) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1155211) (lf 1053959970750119960) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 128655746383936) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 16443621486) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 1044946171204403274) (lf 3244337) (lf 3244337))) (node (node (lf 14295670931) (lf 13691617338) (lf 14295670931) (lf 14295670931)) (node (lf 175926223028272) (lf 126458199326806) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 675614716802023432) (lf 15504007363) (lf 15504007363)) (lf 3539297)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 1130496974353940492) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 855766398478565398) (lf 679987) (lf 679987)) (lf 98965107228724))) (node (node (node (lf 1204363) (lf 136348502573176) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 981902372551442490) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 16845717546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3547567) (lf 14898937926) (lf 3547567) (lf 3547567))) (node (node (lf 385055) (lf 819754091852234780) (lf 385055) (lf 385055)) (node (lf 20669964324) (lf 963880279876485192) (lf 20669964324) (lf 20669964324)) (node (lf 122610245001371) (lf 134703328313412) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 1035944474071318612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570650179) (lf 126458870415456) (lf 5570650179) (lf 5570650179)) (node (lf 9076870068535266394278) (lf 9127526408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479)) (node (node (lf 123158188458128) (lf 963870381587251254) (lf 123158188458128) (lf 123158188458128)) (node (lf 12175256455500754599946) (lf 1130496975025029142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056518695862450) (lf 84668301492250) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119855827861562))) (node (node (node (lf 11074084997) (lf 810731504266543128) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 126452293746746) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922882998354) (lf 16443113520) (lf 186922882998354) (lf 186922882998354)) (node (lf 3260687) (lf 882809985267433534) (lf 3260687) (lf 3260687))) (node (node (lf 1695919) (lf 954868679756480540) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161190) (lf 981902380201885782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 134705744511046) (lf 69825498701911) (lf 69825498701911)) (lf 3457353)) (node (node (lf 1253527) (lf 136355146727544) (lf 1253527) (lf 1253527)) (node (lf 117111747289221) (lf 1103458883646619656) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962027) (lf 1044909887320539144) (lf 131407411962027) (lf 131407411962027)) (lf 117656804573212)) (node (node (lf 1315079680977813508) (lf 9150449851752004452406) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8634058124478159274122) (lf 16845586458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975)) (lf 13422911560))) (node (node (node (lf 1122313) (lf 7896107267041817853976) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 954868682575216704) (lf 11879702695) (lf 11879702695)) (node (lf 135254360342678) (lf 1130534360165761072) (lf 135254360342678) (lf 135254360342678)) (node (lf 3490077) (lf 8781650082664010203198) (lf 3490077) (lf 3490077))) (node (node (lf 1450129) (lf 16643981340) (lf 1450129) (lf 1450129)) (node (lf 35738356244511) (lf 123159530176596) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926440472734) (lf 1130534362313244752) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178841)) (node (node (lf 19059154970) (lf 1116991671687921716) (lf 19059154970) (lf 19059154970)) (node (lf 44535120453701) (lf 137997836664840) (lf 44535120453701) (lf 44535120453701)) (node (lf 1076488969238724782) (lf 855760900920426508) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1409035)) (node (node (lf 11745419427) (lf 119858981978166) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 1130507971080994852) (lf 5436465223) (lf 5436465223)) (node (lf 2056427) (lf 11409080362) (lf 2056427) (lf 2056427)) (lf 981902375571374166)))) (node (node (node (node (lf 548883) (lf 123154631475296) (lf 548883) (lf 548883)) (node (lf 1044931881714614408) (lf 12885426234) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12396644407632502259728) (lf 137999849930790) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303889002688) (lf 114361960628286) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1155085) (lf 119856968712216) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1117004871196672072) (lf 3959857203) (lf 3959857203)) (node (lf 53332287234073) (lf 134702925660222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3506485) (lf 1071971067906162768) (lf 3506485) (lf 3506485))) (node (node (lf 14295670917) (lf 11543756858) (lf 14295670917) (lf 14295670917)) (node (lf 106115691421873) (lf 1117021364810612822) (lf 106115691421873) (lf 106115691421873)) (node (lf 1053968771877191842) (lf 91268592222216) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3391859)) (node (node (lf 12953313433) (lf 119858847760436) (lf 12953313433) (lf 12953313433)) (node (lf 99135754527527676485861384) (lf 16845471756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007251) (lf 936831191771381782) (lf 2007251) (lf 2007251)) (lf 100059450884107))) (node (node (node (lf 1597587) (lf 83571339657240) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 1008926169741606970) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 134701583482922) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 122059347443786) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 12080021532) (lf 1187975) (lf 1187975)) (node (lf 1098981675319574692) (lf 123158724870216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224362949183415074970) (lf 138001863344196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506497)) (node (node (lf 118208171548823) (lf 14362706006) (lf 118208171548823) (lf 118208171548823)) (node (lf 15235326147) (lf 1035951068054077536) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 7231979435594699227144) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441023)) (node (node (lf 2886000675) (lf 1035927976698921014) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 16845553686) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 11006574628) (lf 2023543) (lf 2023543)) (lf 1138746))) (node (node (node (lf 13221601413) (lf 819738703521300504) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8043681241621995257920) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1103489672657010736) (lf 14832804037) (lf 14832804037)) (node (lf 3227927) (lf 8560172060188781084734) (lf 3227927) (lf 3227927))) (node (node (lf 3288473613) (lf 1116998268757737500) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1917132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 1130517869235929162) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293515)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 1103472077786349576) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1126030764498763946) (lf 1044909887320686600) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 8455946251)) (node (node (lf 12148056227) (lf 900819989488533558) (lf 12148056227) (lf 12148056227)) (node (lf 121509793849485) (lf 1130517866014703642) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 130853024677926) (lf 2039929) (lf 2039929)) (lf 136353133158520))) (node (node (node (lf 9740205143286557491204) (lf 9150485864056349065240) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 2007110) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309861) (lf 1044942872669372484) (lf 3309861) (lf 3309861))) (node (node (lf 1812127763) (lf 15704506396) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 126458065109076) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315920) (lf 138004682096728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 2080595991) (lf 7822284277342989189172) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 134699301928968) (lf 48933703852103) (lf 48933703852103)) (node (lf 909417) (lf 84672461881366) (lf 909417) (lf 909417)) (lf 136350985707640)) (node (node (lf 15503581351) (lf 123157516910646) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1130514568150859812) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 8781505956480817807402) (lf 2056381) (lf 2056381)) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 1917067) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 105561572507706) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 137999850078246) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 130854635290686) (lf 3219847) (lf 3219847))) (node (node (lf 112711552868493) (lf 1008889887871205400) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 1053958874459701320) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 134702925807678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3522871) (lf 8781695136252470034526) (lf 3522871) (lf 3522871))) (node (node (lf 954862087250788484) (lf 954873083708735560) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 17248559295) (lf 126458467762266) (lf 17248559295) (lf 17248559295)) (node (lf 57731273252903) (lf 7010555456314998652936) (lf 57731273252903) (lf 57731273252903)) (lf 3408249)) (node (node (lf 15100747921) (lf 1008905281033994292) (lf 15100747921) (lf 15100747921)) (node (lf 128107132035209) (lf 1130514566540247052) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023635) (lf 91269800181786) (lf 2023635) (lf 2023635)) (lf 981884783653765174))) (node (node (node (lf 872488965) (lf 1008900884732313624) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 119855223881786) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1130517867088445482) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 127557308317776) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 864791188308672540) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 126457259802696) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853197) (lf 1130534361507938372) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 15033794656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 8560145008904202862600) (lf 66527500755017) (lf 66527500755017)) (lf 94568201674776)) (node (node (lf 15235063971) (lf 7379562420672666271798) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 1130514567211335702) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 8191210142822503530532) (lf 8121147447) (lf 8121147447)) (lf 8456192011))) (node (node (node (lf 1105927) (lf 981868287690752024) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 1008918479602712640) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1130517867491098672) (lf 52232775720983) (lf 52232775720983)) (node (lf 3408153) (lf 999903577189695550) (lf 3408153) (lf 3408153))) (node (node (lf 5436219409) (lf 14227767324) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814563866) (lf 126457528434790) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162959) (lf 1103509465611436106) (lf 123710025162959) (lf 123710025162959)) (lf 3342673)) (node (node (lf 50031738740763) (lf 864790088797077556) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 1103478674856214536) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999)) (lf 109962706640968)) (node (node (lf 12148056197) (lf 128656552149046) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 1103473179177041956) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 8560145025396877279270) (lf 206716307161176) (lf 206716307161176)) (lf 1008922873824018516))) (node (node (node (lf 13490069641) (lf 8265096191712208519192) (lf 13490069641) (lf 13490069641)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 16443375696) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 1071967769371164742) (lf 3260711) (lf 3260711))) (node (node (lf 1728659) (lf 100067101327414) (lf 1728659) (lf 1728659)) (node (lf 864796144030826654) (lf 119861129461846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 1130534363252768862) (lf 123710025212113) (lf 123710025212113)) (lf 3162463)) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1130531058946473992) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944113) (lf 104463671476246) (lf 7449944113) (lf 7449944113)) (lf 112162266734644)) (node (node (lf 11879637157) (lf 136351656640566) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1103509463061299236) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 122057602613296) (lf 2007261) (lf 2007261)) (lf 117656804900950)))) (node (node (node (node (lf 1138823) (lf 1106046) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 119860458373178) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322191048) (lf 1130531060959739942) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 10201579544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 8265105225299742343240) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 1103509464806129726) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506491)) (node (node (lf 47832447000599) (lf 1671340) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 1053968771272458330) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 107761266884616) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 123155906756752) (lf 12080627764) (lf 123155906756752) (lf 123155906756752)) (node (lf 127556839309448) (lf 1103512759985618956) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056371) (lf 10335485978) (lf 2056371) (lf 2056371)) (lf 1035927978913873974))) (node (node (node (lf 4630618117) (lf 810731499703140376) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1916986) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103509463463952426) (lf 14430134419) (lf 14430134419)) (node (lf 3326221) (lf 15972810840) (lf 3326221) (lf 3326221))) (node (node (lf 1433735) (lf 100064014286876) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1053968770064498760) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008927827197329612) (lf 16442392646) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 16644407416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 16644030584) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257865) (lf 882780299661443080) (lf 15638257865) (lf 15638257865)) (lf 10200743947)) (node (node (lf 12013887651) (lf 8265006136212335362102) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1130534358420930582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 104464745218086) (lf 7986667575) (lf 7986667575)) (lf 12885426187))) (node (node (node (lf 581639) (lf 8043645190834743672856) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1130525564072607792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 8560226103384309628990) (lf 3277083) (lf 3277083))) (node (node (lf 14026940557) (lf 119855223881756) (lf 14026940557) (lf 14026940557)) (node (lf 12685058221) (lf 9150548947436481200212) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 1130525566220091472) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490133)) (node (node (lf 86871821664394) (lf 981883680853540916) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821732469624815622) (lf 1103486371437723656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411994831) (lf 9395814412) (lf 131407411994831) (lf 131407411994831)) (lf 117659288002646)) (node (node (lf 10846928735012479320070) (lf 117659958689846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 1103478676735262756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058410315284712) (lf 936839987864404006) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 14228217940))) (node (node (node (lf 106507) (lf 954846692342661144) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 16443490398) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 130849266401350) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 128655075672118) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 123159664394326) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821457) (lf 7010393326728413020168) (lf 17248821457) (lf 17248821457)) (lf 3408225)) (node (node (lf 1564831) (lf 109963242962996) (lf 1564831) (lf 1564831)) (node (lf 44535120437257) (lf 1103472078054785036) (lf 44535120437257) (lf 44535120437257)) (node (lf 663601) (lf 122055857782806) (lf 663601) (lf 663601)) (lf 12080021515)) (node (node (lf 15637815463) (lf 128655075295286) (lf 15637815463) (lf 15637815463)) (node (lf 14966972619) (lf 1130496976098770982) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 855780692129726512) (lf 69826438225983) (lf 69826438225983)) (lf 1117012563415990362))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 548869) (lf 548869)) (node (lf 15637815433) (lf 963875879145439290) (lf 15637815433) (lf 15637815433)) (node (lf 5436465225) (lf 1130507971215212582) (lf 5436465225) (lf 5436465225)) (node (lf 17249018081) (lf 8560289146082511536176) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269899) (lf 9150548914451132366872) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 1116998269160849472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 16846274670) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375413) (lf 1071967769371279434) (lf 3375413) (lf 3375413))) (node (node (lf 12147957893) (lf 119858310889530) (lf 12147957893) (lf 12147957893)) (node (lf 21475369022) (lf 15705227350) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 84671522357256) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 12819095703) (lf 954862085505450036) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 1103478675124649996) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 82469278236694) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98964502642699))) (node (node (node (lf 1335435) (lf 810731499300290584) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 14362001466) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229187940496) (lf 1130507971483648042) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 15570108486) (lf 3383707) (lf 3383707))) (node (node (lf 647215) (lf 98959939239964) (lf 647215) (lf 647215)) (node (lf 12685058227) (lf 8265123239698251857992) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956933029675210) (lf 138001863196740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375425)) (node (node (lf 100615582834835) (lf 1117009267364134996) (lf 100615582834835) (lf 100615582834835)) (node (lf 6644392003) (lf 15705309280) (lf 6644392003) (lf 6644392003)) (node (lf 1071984270166999206) (lf 122054918258696) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359103)) (node (node (lf 1335331) (lf 981884780365168694) (lf 1335331) (lf 1335331)) (node (lf 1486230763019452426) (lf 1103478675795738646) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2040053) (lf 936833390794637338) (lf 2040053) (lf 2040053)) (lf 119856096297018))) (node (node (node (lf 13221568645) (lf 819738698957897752) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 15704506426) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 186922681647172) (lf 16845766704) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293455) (lf 7674728344649111994430) (lf 3293455) (lf 3293455))) (node (node (lf 7600842271574581133446) (lf 981890277923356700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220161174) (lf 119860458668122) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364451415) (lf 138004279394374) (lf 69825364451415) (lf 69825364451415)) (lf 3162443)) (node (node (lf 10268893321) (lf 15704883326) (lf 10268893321) (lf 10268893321)) (node (lf 954875284611965122) (lf 1130480481410842632) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407411765419) (lf 936823495189987336) (lf 131407411765419) (lf 131407411765419)) (lf 229387)) (node (node (lf 160531180961796) (lf 864791192469504054) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912724082885) (lf 1130507970409906202) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 11140792358) (lf 16577781943) (lf 16577781943)) (lf 109960223506504))) (node (node (node (lf 9739988966106397196292) (lf 8265042148516679974936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145686) (lf 16443228222) (lf 135254830145686) (lf 135254830145686)) (node (lf 3522845) (lf 8781695118660283990078) (lf 3522845) (lf 3522845))) (node (node (lf 1712273) (lf 1032220) (lf 1712273) (lf 1712273)) (node (lf 69823350956091) (lf 1053965472334872660) (lf 69823350956091) (lf 69823350956091)) (node (lf 1004422578034032798) (lf 138003608223832) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227993)) (node (node (lf 156132597514252) (lf 98964502691892) (lf 156132597514252) (lf 156132597514252)) (node (lf 48933166964805) (lf 1103492968507588616) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344681134) (lf 76971720097804) (lf 131407344681134) (lf 131407344681134)) (lf 1409163)) (node (node (lf 12282290339) (lf 8486484158687564480566) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 1103489671851704356) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 11409227818) (lf 2056411) (lf 2056411)) (lf 1008923973335646294)))) (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (node (lf 127554490237064) (lf 1035933474257109050) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912858317001) (lf 1130514568285077542) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 12751405118) (lf 3162371) (lf 3162371))) (node (node (lf 9887580933094851559428) (lf 981868290106933272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 7896161336625625464904) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 138001460543550) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522869) (lf 1044957166320730200) (lf 3522869) (lf 3522869))) (node (node (lf 98966248243332) (lf 12886310976) (lf 98966248243332) (lf 98966248243332)) (node (lf 12953575613) (lf 1117010363788755030) (lf 12953575613) (lf 12953575613)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 15100797081) (lf 9150566944242804670516) (lf 15100797081) (lf 15100797081)) (node (lf 128107132035269) (lf 1130507969470382092) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007219) (lf 1044917583902081046) (lf 2007219) (lf 2007219)) (lf 112162400952374))) (node (node (node (lf 1597603) (lf 900814493675225112) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 14630469690) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 138000118366250) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 127556905664586) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 1116991671687872540) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1053965471529566280) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1130525565414785092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522881)) (node (node (lf 118209782161559) (lf 1035945573582946390) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161633475) (lf 128657893867616) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 855758700689211400) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 11208532131) (lf 128655074738230) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 1130507970141470742) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523817079) (lf 122056797306916) (lf 8523817079) (lf 8523817079)) (lf 126452897726522))) (node (node (node (lf 1351813) (lf 864774695634288664) (lf 1351813) (lf 1351813)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364932) (lf 134701986136112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3277079) (lf 8781532989073698357310) (lf 3277079) (lf 3277079))) (node (node (lf 5435957261) (lf 105561572507676) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 16644669560) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 138002265997386) (lf 123710025195735) (lf 123710025195735)) (lf 3178833)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (node (lf 954875284410613892) (lf 1130493675550572552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1126030764498567338) (lf 82472767504396) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 9329164316)) (node (node (lf 99517413499043) (lf 963882482657837110) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301381) (lf 1103503964831989786) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528440295513) (lf 855775193363628070) (lf 66528440295513) (lf 66528440295513)) (lf 13691314302))) (node (node (node (lf 9740205143287027277830) (lf 900803496814116888) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 9150566950839874437184) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 2056262) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 936856480538820676) (lf 3162407) (lf 3162407))) (node (node (lf 1237139) (lf 136347898544156) (lf 1237139) (lf 1237139)) (node (lf 96114251527134608588390430) (lf 15705210964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818520) (lf 1103509466953613406) (lf 193520556818520) (lf 193520556818520)) (lf 3440987)) (node (node (lf 4228112411) (lf 8043645206227906461748) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 1103503963624030216) (lf 57729796874311) (lf 57729796874311)) (node (lf 909393) (lf 693636811892932630) (lf 909393) (lf 909393)) (lf 11543863422)) (node (node (lf 15503646887) (lf 1008906380545622070) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 134701180977188) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 1044928579018358826) (lf 2105589) (lf 2105589)) (lf 1035945571099918422)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 981894675969933370) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724066449) (lf 1103503965637296166) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 13153910852) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 126454038577176) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 9150539933640156676168) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 138001460691006) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 116560313335940) (lf 13423181896) (lf 116560313335940) (lf 116560313335940)) (node (lf 12953559217) (lf 15705260122) (lf 12953559217) (lf 12953559217)) (node (lf 61029808136231) (lf 792708307113869320) (lf 61029808136231) (lf 61029808136231)) (lf 3424633)) (node (node (lf 15101075609) (lf 126455917625396) (lf 15101075609) (lf 15101075609)) (node (lf 127557309112516) (lf 1130517865075179532) (lf 127557309112516) (lf 127557309112516)) (node (lf 2023603) (lf 792718202718519322) (lf 2023603) (lf 2023603)) (lf 12214919222))) (node (node (node (lf 2483101701) (lf 11543969816) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 15033172026) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 138000118513706) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 130855843250256) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 112162400288796) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 15705112648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 134703730999366) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 7895918115861830975622) (lf 1117015864433901664) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11953868501719538221060) (lf 15436071014) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032777) (lf 8781505937789120135176) (lf 8121032777) (lf 8121032777)) (lf 112160387686424)) (node (node (lf 11476983971) (lf 7822284278442500816950) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 1130517865746268182) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523800679) (lf 8781505953182282924068) (lf 8523800679) (lf 8523800679)) (lf 112163072073792))) (node (node (node (lf 73735) (lf 10201022488) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 13691781184) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 134701986283568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424537) (lf 1044939574134489150) (lf 3424537) (lf 3424537))) (node (node (lf 9731940489) (lf 116556688949276) (lf 9731940489) (lf 9731940489)) (node (lf 1414162721943142426) (lf 8265105231896812109908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162911) (lf 1130534361910591562) (lf 123710025162911) (lf 123710025162911)) (lf 3375445)) (node (node (lf 85231410240267290920763402) (lf 900818886352912436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687883331) (lf 1130500272620437512) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735143) (lf 7674638245168773726220) (lf 8523735143) (lf 8523735143)) (lf 13691617419)) (node (node (lf 810742502000967812) (lf 116560447045686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989769924) (lf 1130494776941264932) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 206716307046488) (lf 8781505954281794551846) (lf 206716307046488) (lf 206716307046488)) (lf 1008922874092453972))) (node (node (node (lf 13490135177) (lf 116558433779736) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 1008911878103760960) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 16846028880) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309863) (lf 114355115524166) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 864791195556511798) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550638) (lf 1053962173934157910) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345490641) (lf 1103512766159634536) (lf 141302345490641) (lf 141302345490641)) (lf 3244383)) (node (node (lf 6375858207) (lf 9150449850652492824628) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 1103512759717183496) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449747505) (lf 10066903062) (lf 7449747505) (lf 7449747505)) (lf 963869285364187188)) (node (node (lf 11208532105) (lf 12214845494) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1103512761596231716) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 127555160834096) (lf 2007229) (lf 2007229)) (lf 1008926172627337306)))) (node (node (node (node (lf 1204359) (lf 1032203) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 1671226) (lf 129204361732267) (lf 129204361732267)) (node (lf 8265082710607389065360) (lf 1130534359494672422) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3350935) (lf 13556596806) (lf 3350935) (lf 3350935))) (node (node (lf 918828891447050372) (lf 1035911485635477528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 169328347856932) (lf 117661166649416) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 1130531062570352702) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522875)) (node (node (lf 84022336846697872777953286) (lf 963886880033259604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1035947769519194202) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 9127378952) (lf 131407143526567) (lf 131407143526567)) (lf 3539321)) (node (node (lf 123158188507288) (lf 1116991672091082804) (lf 123158188507288) (lf 123158188507288)) (node (lf 127557309112456) (lf 1130534357749841932) (lf 127557309112456) (lf 127557309112456)) (node (lf 1859795) (lf 122056126218266) (lf 1859795) (lf 1859795)) (lf 1116992772206690358))) (node (node (node (lf 4630814725) (lf 7084360455804573614104) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 16643981370) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1130531061228175402) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 127558247841886) (lf 3162383) (lf 3162383))) (node (node (lf 1695879) (lf 105557411708956) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 1117021363871088712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 16845045830) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 1253401) (lf 1409150) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 1117021365884354662) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016073) (lf 8560172030501967134728) (lf 16712016073) (lf 16712016073)) (lf 1116976279532273688)) (node (node (lf 15235113123) (lf 105565330604086) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 1130494776270176282) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791)) (lf 954873081225707592))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (node (lf 135254830145746) (lf 1103509463866605616) (lf 135254830145746) (lf 135254830145746)) (node (lf 3375389) (lf 999903577189843006) (lf 3375389) (lf 3375389))) (node (node (lf 1187977) (lf 15033171996) (lf 1187977) (lf 1187977)) (node (lf 105565801316524) (lf 963886876946251860) (lf 105565801316524) (lf 105565801316524)) (node (lf 8265145767599913156766) (lf 1103509466014089296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539285)) (node (node (lf 119857371897994) (lf 1008905279020417076) (lf 119857371897994) (lf 119857371897994)) (node (lf 98531217821735768226848774) (lf 1130507969201946632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411994799) (lf 9395961868) (lf 131407411994799) (lf 131407411994799)) (lf 117659288035414)) (node (node (lf 10847144907794593103878) (lf 9150548930943806783542) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989720716) (lf 1130500274499485732) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140754200477940) (lf 999890383050309670) (lf 140754200477940) (lf 140754200477940)) (lf 1117009264881107028))) (node (node (node (lf 221195) (lf 8043744270026546003992) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 12885934144) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 16846143582) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 1044957166320730182) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 100067101884470) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 1053965472469090390) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564942032) (lf 630578720528236552) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440993)) (node (node (lf 1826975) (lf 13691682868) (lf 1826975) (lf 1826975)) (node (lf 57730333745221) (lf 1130493675819008012) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047094321) (lf 127553416003606) (lf 7047094321) (lf 7047094321)) (lf 12080734260)) (node (node (lf 15637733513) (lf 1116992771602710582) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 1103478676869480486) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 909823887658270768) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 119855828156506))))) (node (node (node (node (node (lf 286727) (lf 1117015862219309152) (lf 286727) (lf 286727)) (node (lf 96768164659336) (lf 981890277923356730) (lf 96768164659336) (lf 96768164659336)) (node (lf 6510223433) (lf 1130511269750145062) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 107764890763326) (lf 17249018049) (lf 17249018049))) (node (node (lf 1400971) (lf 963853891597418520) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 13691846728) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1103489673596534846) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391797) (lf 999913472794493008) (lf 3391797) (lf 3391797))) (node (node (lf 14295441541) (lf 1409082) (lf 14295441541) (lf 14295441541)) (node (lf 175926223028272) (lf 136353804124246) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 693629115311538184) (lf 15772442819) (lf 15772442819)) (lf 3309935)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 1130500272888872972) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 1044917583901933590) (lf 2023669) (lf 2023669)) (lf 98965375664180))) (node (node (node (lf 1597579) (lf 864774695634042904) (lf 1597579) (lf 1597579)) (node (lf 1053937981860438154) (lf 128657222451258) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 1103489672254357546) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 15972810822) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 864790088797028380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170917) (lf 119860189937736) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029675162) (lf 1130517868833275972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408193)) (node (node (lf 118207768879251) (lf 116559776301140) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185963174) (lf 127552476479496) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3383707)) (node (node (lf 2617548835) (lf 1008906378532044854) (lf 2617548835) (lf 2617548835)) (node (lf 1486237360290619402) (lf 1130500273559961622) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007253) (lf 1044919782925336602) (lf 2007253) (lf 2007253)) (lf 123154362794042))) (node (node (node (lf 1155205) (lf 7084369463003828371480) (lf 1155205) (lf 1155205)) (node (lf 846771849111306380) (lf 136347898544186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 186922882998340) (lf 1103486374122078256) (lf 186922882998340) (lf 186922882998340)) (node (lf 3326223) (lf 882809986475393086) (lf 3326223) (lf 3326223))) (node (node (lf 1187857) (lf 1008911876090232860) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 15034056800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418639) (lf 134706147213382) (lf 69825364418639) (lf 69825364418639)) (lf 3195211)) (node (node (lf 10268893321) (lf 819754092120686644) (lf 10268893321) (lf 10268893321)) (node (lf 7822338331541218279556) (lf 1130485978969063432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129207851638955) (lf 8560226073697495678984) (lf 129207851638955) (lf 129207851638955)) (lf 1138716)) (node (node (lf 1315079680977813508) (lf 109963377180726) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912724082829) (lf 1130511268944838682) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577650871) (lf 122056931524646) (lf 16577650871) (lf 16577650871)) (lf 117661435486294))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 963875881829974080) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 16845881406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 936856480001867844) (lf 3195173) (lf 3195173))) (node (node (lf 14027202705) (lf 128658296324124) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 9150593983432754987092) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 134705744511064) (lf 1843297) (lf 1843297)) (lf 3277145)) (node (node (lf 156132597514252) (lf 7379562419573154644020) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 936825694213242892) (lf 131407076245678) (lf 131407076245678)) (lf 15704883339)) (node (node (lf 15503515811) (lf 9150566945342316298294) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 134701180829732) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 122057199960106) (lf 2105595) (lf 2105595)) (lf 1008923973604081750)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555161342088) (lf 128655745876026) (lf 127555161342088) (lf 127555161342088)) (node (lf 123709085573325) (lf 1130517866820010022) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 122058542137406) (lf 3187075) (lf 3187075))) (node (node (lf 9887580933094851559428) (lf 123155503644696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282405043) (lf 8265096218100487585864) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 1130514569895690302) (lf 66526426767385) (lf 66526426767385)) (node (lf 3359031) (lf 1071978764487606360) (lf 3359031) (lf 3359031))) (node (node (lf 116558434287748) (lf 1116998272247857216) (lf 116558434287748) (lf 116558434287748)) (node (lf 12953575601) (lf 123159932829786) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 747672310840082440) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 15101075615) (lf 981883683269722164) (lf 15101075615) (lf 15101075615)) (node (lf 114912455598217) (lf 134699570216972) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 1071939182068957206) (lf 2056439) (lf 2056439)) (lf 954863185621057590))) (node (node (node (lf 7158066364012550996100) (lf 954857689203769368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 1035947767908483130) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150867) (lf 1103492970789290026) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 13959364688) (lf 3293449) (lf 3293449))) (node (node (lf 1433745) (lf 98964502642716) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 9150593976835685220424) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1103509465208782916) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 118209782145171) (lf 117659287928918) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 1117015861346893920) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 7674701293364533772296) (lf 8121032807) (lf 8121032807)) (lf 3539327)) (node (node (lf 11476967587) (lf 1116992771199549494) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1130511268676403222) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 855774093852000292) (lf 8121147495) (lf 8121147495)) (lf 15704612922))) (node (node (node (lf 1613957) (lf 900803493190123544) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 900825487046672448) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 138000521019440) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 936853181466984510) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 13422362652) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 1671294) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 1103503968053215306) (lf 123710025195727) (lf 123710025195727)) (lf 3211601)) (node (node (lf 50029725442067) (lf 9150404814656219037748) (lf 50029725442067) (lf 50029725442067)) (node (lf 954875284611965060) (lf 1103473177297993736) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1126029114627145898) (lf 7453178237092054122508) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 100067101990966)) (node (node (lf 12148121765) (lf 981896881167351862) (lf 12148121765) (lf 12148121765)) (node (lf 114912724033677) (lf 1130525562596212762) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264484952) (lf 855775194571587622) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 963886877550231636))) (node (node (node (lf 13490004101) (lf 13691453464) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 981890280339488832) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 16443326538) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211559) (lf 1044942872669519940) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 112162267037748) (lf 1269907) (lf 1269907)) (node (lf 106115691372719) (lf 136353669906516) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818512) (lf 1130531064717836382) (lf 193520556818512) (lf 193520556818512)) (lf 3490139)) (node (node (lf 6375596059) (lf 8265006135112823734324) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 1130525561388253192) (lf 44535120453641) (lf 44535120453641)) (node (lf 909361) (lf 91269531746326) (lf 909361) (lf 909361)) (lf 819754097288069172)) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1103503965503078436) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 11811733552) (lf 2105565) (lf 2105565)) (lf 1117010364392734806)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 1342097980609806346) (lf 13422362682) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085556881) (lf 1130525563401519142) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 114362363281476) (lf 3252619) (lf 3252619))) (node (node (lf 774698310208405636) (lf 15704719384) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 954873080621727816) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1103503967247908926) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 116560313385092) (lf 1117002670294368328) (lf 116560313385092) (lf 116560313385092)) (node (lf 17248559281) (lf 136354072559706) (lf 17248559281) (lf 17248559281)) (node (lf 131407277777123) (lf 8781442887394336833544) (lf 131407277777123) (lf 131407277777123)) (lf 3449251)) (node (node (lf 15101075601) (lf 15704948788) (lf 15101075601) (lf 15101075601)) (node (lf 114362699776136) (lf 1130525561656688652) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056419) (lf 104463939911706) (lf 2056419) (lf 2056419)) (lf 12214255627))) (node (node (node (lf 4630585349) (lf 1035922482496585752) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 123153758814266) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 1103503965905731626) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 14898937944) (lf 3244301) (lf 3244301))) (node (node (lf 1695883) (lf 12214255644) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 136352864600136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 138002265882694) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 7896026202252887867526) (lf 15436447846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713432342723) (lf 16644915320) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835915977) (lf 882780298453483528) (lf 136904835915977) (lf 136904835915977)) (lf 954846692946640920)) (node (node (lf 12013854883) (lf 7896071254737473241142) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 1103503964563554326) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800663) (lf 93469628776486) (lf 8523800663) (lf 8523800663)) (lf 963875882433953856))) (node (node (node (lf 188423) (lf 128653061472280) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 112163071967296) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 138000521166896) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 1071961172301365310) (lf 3490073) (lf 3490073))) (node (node (lf 1187981) (lf 14362001436) (lf 1187981) (lf 1187981)) (node (lf 12953559221) (lf 117661971955796) (lf 12953559221) (lf 12953559221)) (node (lf 122610245099727) (lf 138002668650576) (lf 122610245099727) (lf 122610245099727)) (lf 3391829)) (node (node (lf 85232590957989897410068490) (lf 112162266103860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 16442785800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735087) (lf 792710506137124876) (lf 8523735087) (lf 8523735087)) (lf 116559776374868)) (node (node (lf 1368103) (lf 8043744286519220420662) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 1103475378200330276) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956300009) (lf 91265371258918) (lf 141303956300009) (lf 141303956300009)) (lf 14228185172))) (node (node (node (lf 7379382255801213173892) (lf 1053958871238475800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477585) (lf 126456722931776) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882121) (lf 2007128) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 1044949469739221062) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 12215222326) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 9150566962934502342742) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321425) (lf 1130534363923857512) (lf 15101321425) (lf 15101321425)) (lf 3277151)) (node (node (lf 1302683) (lf 864790092957876276) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 1130534357481406472) (lf 48933703852101) (lf 48933703852101)) (node (lf 860241) (lf 114359276273686) (lf 860241) (lf 860241)) (lf 12080021511)) (node (node (lf 15637733541) (lf 1053968768856539190) (lf 15637733541) (lf 15637733541)) (node (lf 14966989007) (lf 1130534359360454692) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 130853695766576) (lf 1810621) (lf 1810621)) (lf 14630469643)))) (node (node (node (node (lf 1335431) (lf 1138814) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 15705145402) (lf 129204227498147) (lf 129204227498147)) (node (lf 941365585509941392) (lf 1130500274902138922) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3449251) (lf 13959299142) (lf 3449251) (lf 3449251))) (node (node (lf 385041) (lf 1117021360649863192) (lf 385041) (lf 385041)) (node (lf 20669964338) (lf 1053959973971345480) (lf 20669964338) (lf 20669964338)) (node (lf 1558295504352788506) (lf 1103512763341062206) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)) (node (node (lf 84023517438318590189256710) (lf 1008922876307046484) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 128657491214426) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 111059801817096) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)) (node (node (lf 123158188507280) (lf 864791188308705334) (lf 123158188507280) (lf 123158188507280)) (node (lf 1044949476249731208) (lf 1130488178931875862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1859763) (lf 127553684439066) (lf 1859763) (lf 1859763)) (lf 100064618856502))) (node (node (node (lf 9463472261) (lf 8043591147639215128600) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 1032250) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1103512761998884906) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535))) (node (node (lf 1433759) (lf 8456192028) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 128656283254856) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 134705073340486) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 48929945346057) (lf 128658296897638) (lf 48929945346057) (lf 48929945346057)) (node (lf 112713432342661) (lf 128658296520806) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093896) (lf 936823494653034504) (lf 136355080093896) (lf 136355080093896)) (lf 11543863324)) (node (node (lf 8338730055520019054755) (lf 8486367065097252634678) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 1130496975293464602) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712130775) (lf 11140644902) (lf 16712130775) (lf 16712130775)) (lf 963880280480464968))) (node (node (node (lf 1237127) (lf 864774699795087384) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1053958873922830400) (lf 7449600047) (lf 7449600047)) (node (lf 122060220809366) (lf 1130531061630828592) (lf 122060220809366) (lf 122060220809366)) (node (lf 3391773) (lf 1044939574134636606) (lf 3391773) (lf 3391773))) (node (node (lf 11879456905) (lf 15435874332) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 1130531063778312272) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359063)) (node (node (lf 119857170497674) (lf 12080070708) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407344877774) (lf 127552744914956) (lf 131407344877774) (lf 131407344877774)) (lf 119858311290970)) (node (node (lf 10847144912193109417990) (lf 963870384271835190) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 16443015204) (lf 1695823) (lf 1695823)) (node (lf 136905708437736) (lf 8560289140584953397286) (lf 136905708437736) (lf 136905708437736)) (lf 1117009265149542484))) (node (node (node (lf 352267) (lf 8265105198911463276568) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 1053968769527627840) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769429) (lf 16443572328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 1071978764487606342) (lf 3309867) (lf 3309867))) (node (node (lf 12147957907) (lf 105564659515450) (lf 12147957907) (lf 12147957907)) (node (lf 1581121) (lf 9150593984532266614870) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 82472499068936) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 10671579287) (lf 8043735278220454035508) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 130851950936086) (lf 974931) (lf 974931)) (lf 1035926879402246196)) (node (node (lf 11879620745) (lf 900825483422728250) (lf 11879620745) (lf 11879620745)) (node (lf 16040845519) (lf 1130500274633703462) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640382) (lf 936845485422542896) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 119856096591962))))))
set_option maxRecDepth 524288 in
private def p31504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ec17e81ed0ac13cf602b8c39185a3cf40b98f789ebf03547af4f4b815a02cc7a54fd18182159233cc71f0cf13f3e38786708c571c3c3154fcd80ae029c7c081229f97034c0534fc98e4e1a52662c5110a2a33127e3c37319993f1606082fc9f8717942f18089077e2e441e38cb894ff178c53f855515053f0679685d09f7f114c57a4fbd8aea31d2774c0411dd13eee79785d09f73166c2c7817b058e0bf27dbcc0d0a2a32da7dac7210c693ece642856f1889184e03f80590c253dee7bd86709f6301647cc4faf8106036c04b46138356184c7cc4fad814e023c7d5c63d0e3e18ca7c4c37318693d7e041803f012d19b62f18a408c8f0fd47af461d87da0fc465b461b8d82029c30e86468c1f19b433a860f0c36189c35f8f888c2f185c7d4c641014d3e9e053863d0c82183c30b86270d763e267c480689f4b1c3c35d4fa3846a089a7d0c6750df21afa7cfc05900b6302a7cec1dd1f3706941154f99835607727cbc45118ad3d7e04185e50bc63d7a7cac32108b20d7a7c6c555163d3dde02c85e303b63d4c0d28c1f04d608aa309c66f0c2619ec10b4f5787e2313a5c5c321092e0ea20b0c08502c1001e642826f000e05a417e82bd188a05a42f28b8b1d6e3d5c7c64b8b82d215d45da816b1eae2f2a003cc851f2a3ddc7b78f5b04de01840bd82f905fa0af46228b8b05fe179400383df07ce0fcc7cb80c501ca065c2708cda9f2f178c3b3400780fe032c0034f959eee3dbc7ad8c229f2717941f383f318663adc61c4f3d81d203ac79e8bbe9f230194000811c9f1f02241fa80c49eef05ec7bb4f858e1e192a7c0c64b1ef71c3c3204f7784de035c7c280831eee018464282f905fa031417f82bd1eae17947bd8f811f1a3adc7c7816b0aea2ed27c7c57517953e367c58bcf02e62e7a7c5c16b02de2ee27bdcf7b18893e2600283589ef73e1c1ef8007019e07d40fb857316e5001e12982791ea21a0400380570c1e3dec5d14f8780fa01fc5df4f8584de020c7bb85eb04823e0e06b8f7e9f032f040b58ba69eff020c7a546498e3e19227a7c065014e3d3c3134f7d84f21a043078f7b8cf2085a7bcc45902453dde2f181b504553d66286835e9e9b17947a68f5119c63d247ac4f7582d60472778c2791de2076a7b9c71f0cd93dc639086589edf17ac2f182450492021c1358f6d835e08aa7b5c5e507920f1c6648cb319c6016c1f1831d06c63d9c67983fb09c21394273844f1d793da638f86b69ecf0f8c02d816f014e18f4320860f0c2e1b3435d840b097e0d5a364c17b04ca0c3c17c465b8cb61c143644f478b36163c02f8061058e3d1a79ec1811e793d9602480968ce703b4099464d8c9a1c143394f63823a01947b0c6490e3e189a7adc5e3010e3d6a7afc3c7077d3d7633a80a70c3619120b0c5e502c13d6e13582269eb33adc6794f578bca3d56042815c9ea706ac0ed416181ea05827a8c279014e1a047a7c71f0c793d3606982790d02183c31e80a707c633227a5c047012d3d261f78cc89e8f02e405d82fc9e8b02b47a1c0af05f93d062d685ff1e7f3a8c2e74f3d8bca3c0e04281609d4f16b475342f78a5e24da17ac2f7017e0bd2349c489080e14d478146238b4e0cf425c844c8bbb188c34941b98b4e17720dbc1b70372168a79dc4430db6174c310c6210e35189631287249e730b442c1849a9e6f04b41634f3582a2058a799c6db05161884345829e9e6316b43004f2f853e3cb638986878e461a1a312c6250e22174a795c5c11e293ca62c1829e9e4f16b42e94f25836200ba791c6250d493c8636c84429e3f10ac24d4f1d8b721802347c305056e1a94393868e8d1313ac36b87230df5187e34483050c3e1aa278dc7250e4e1a1278cc289053d3c5e03a839c9e2b181c789c5a50bb91c3638685849e23198436cc7170db1195e31086568dd31c9c3744f0f8c3e1a4415b46df8e4e1b7a786c6611e171c5c3444f09805200ac2854f0784d6088a782c4b307660f52781c5cf1e0313ac212c7150e2e1bf220dc41b0162109277ec5ef0bee12d477e4eff8bde17dc25b8efd833a066c0bd83189df70a9c078810c9df316a416b82aa9def050c77ac0ed02193bce566852f159134fe69f8d4506da35022f0c6050bc134fe1c18d4706e234fa778c66d1ddf1c7c3404eed85b217e2775c0b10182066a1c1c38306d6350a774c05d01ba052403b4ee78d7a3b96382864c9dc705f427041b3816e02f401741b1836206cc2d14ee18b7e136a76fc0dd02f2051c0cc4edd896e0f6276dc5910b3a118276cc3f702fa137276bc6070bc13b562de85de9da703740bc814703351bce38f86f29da3050c767c0ed021d3b3625b83dc834702ac05c819e833b068c056819c9d9716942f04ec989ee3b1e1fb84229d8b02fc0cf4ec38bc62912760c3151d7f038c1424ebd86ae3aee20586b70e3e1b320e6c0ff039a00ba75cc2670acd1196232859308bd13d627d84f90bf113ce27a84f30bf13ac65b3849716dd137e04483271d61136e26f80c109b53ade0be84f71d6b0fdc2704eb380ba03841c780769d630f141fa83ba9d5f06d41114ead8b32162c25b85f89d57104420c80c49d5316b4293852b0a5a154c753c5d11d4b17fc751c7111d431c9c3924e9f8b6211ec2e94e9d8b66174a74dc433086a00ba74cc28d05c20b3a74bc1b504d207c274ac42d0931) (ReplayFast.packedGroup 6 0x27844e08f4c9d870fcc7ae49c19f0e05a40ae89c1055a3b0c7c9817902fa2e8c61c80eb1f9a3e4622c8c2c9d8705a41668ec30bf6086433d87210c7e029c7aec3f102fa33027acc0a70c7e1c8433d82189e9b40647c3816902fa2f146128c9902f21a845d680a701d618fc390867b0d8e3d3424b83a9001a085a7a6c1690d42029c320870f0d763d641568c8d17c311647e6461d8c3a33241f48cd497b332640c38bac977f18f405349fb8c8e323a4f0d03304a23092385c1ab05d91a861f78c8c8d3f1a7c12e825f18091a7e60e825b1941193e02a8619814e18fc390867b0435131e2f28c25186217ec24b8b1c864b14547cc43238a2a3e42180c5e30bf60b34522403182f200c2176cf5d03b900c65d5859b0b1e0464601803106020b7c15882cb0c321a8419280c902fa31f407582b104b602fc05980550bc60c8c16682ed03b606940d3822b17ba2f647b28b8285db05a42f286750ce21be4387864f0d3e048c17684c3098a281c0c789e0864b0ac430c80eb00fa096c0b4805502fa31f419281a703b619d433886f90e1e1914327869f014e048c26382ec8d43300c0188301056204642cd858f05be0b2c30c8055019e0abc350817d19e601f412d85e30e1630e416689ac8e1705a406080bf016617942f1822b005a0f0c7a883ed19a11a8602a825b0562033c157861900fa05a47a685fb07e61a8230cc25b205205a406080bf0166178c82089fb0ce21c3c34f82ed0bf615945e84325817e0c8c1668bdd184640545f043238bca40fc4d24301a08e319a159c0bf0ac90abe06080bf1fb900c608c9029017e410c0be80311f722f12018c0bf0232410c8228c030182178c8238fe3177e01f40b480c1017e01542f18031192203441f280a70c821c3c338830103b900c682482b3055e2efc07580550646077433a86f90d7e0c9464783eb00610c9606080b30bca178c1e18c8d063611641f7835e8647030405f85e3060314342b48ca10a2a3232018c07d02d201543228619014e033c0188301001e1a9c19183250b0b1c8c3858584a0932efc0b480552092076c33a86f90c9e047409f8c94a093030405f85e31fc709747f15047823202fc7dc50459f723262821c1190b36163c16f82cb138141060be8bcea07f12f408c858f0b3226c42628461134540ae2f2902b05c20b9c5194a078bca26e453782e9140d40e602a9038806302b40598031006600dc5c6903f19112efe05f80b30bc606940d58bbea07f0f3c04c503d80aa01b281dc44f09ce136a81cc03500c940de2868568a06b310480a8bf6a067095c1268c48a063097c6204f59818202fc05c80b30bca178c64783c3191a00b418d84591eb207c2817c45914513e461b483589ec701547c886f90cea076c00480031ec53e4602a862f0c9e3e42816c3f31e913dee7bd81dea05717944f482e513491a8605382ed0c861c143505029829605727b6c18505852f762f18bdd183e021c7b65025a04a2f4280ac1af2029409e35d8356a04b0b34620502384c22fea810c6a30d81407e04185e30462089a80ec2670ac93eae7d580a6a037307c1668c48a033021c8015017a00a0c2280ac5e3010e08b411450138c5618da08ec0eb0239404621684bf0935403e13282f8a01b0b9418150038bc6400a805c7290d2f1c8c34b50098d4618ea803c5ad09821a4a7b2c08301b208ec7b250058e2a1aa2801c1b504d208aa800c67f001e1be430c4fff977217ec5dd4ffd8856121c79d46218c421b6a7fdc42509d93fe62d685d09fef1ca4375c7230dd51c5638b87148dc31b84380872c8daf1c8c36b48fb85160a7a0aec8fb02ba2f0a7f1c56519412efe1158c2482bb2efc2f2815c9fb70b144e0c2ff0bc627047fb8ec29ddf3bbc13c4f2383d20b0a5dfc5eb0bc6021c04182450ecd29fe06b819893f701642f18f5303b63e6c5df49099fa20be247dc59b0b1e178c47d8fe112122f0c0b08fe303020be4163827f03da15847ed893e9213178c59c48fb9212178c47d8bc513f60b9459c49fb921223ec5e289fb04fe270413d859b0b1e29fc541c1ed058529fe2f1856114fe2f424fdc5e3127127062f189c105c20ba454149c18bc627ec17289c08d2b0c0c79186949fe309fc49c48fb82c224242cd858f0bc60b147f8827f128a3fe447d4ff18b36163c16289090bc63fc44e08a831ff30ba46334ff18b36163c16289090bc6319c17282e113f524262cd858f0bc63b0c484827f04f6283c7fc8bc302c20b147f84ff985f206045e14ff785ce26b27fac1f305853fce796829c9fe326b41738c669fdf086c33e870f0ce23fb67cc8feb8a1a157a7f4c5b7098618027f3c28b05393f9664783ed19413f8e7f0818105f905760bb815c82c305fc0b04fe184e63f7e1328fb29fb715546424fd3851a0ba41684f798bc609cc393c3f90ac91c9639387251e613ac67588b4897970ffc2b246cb84ea3ecc13986cb02f60bf2365cf5b1ef209d47d982731e8e166c2c782ad058e061417c82ff02c23e1c7eb8f9f1fa6031c05080cb01a63f6c7ee83fd07f20ffc6078bcb19b6332c65c8f530642125c33a86f90d960e8a7eec5e30ac93f6e5c18c3301063f661fc80c49faf09341278bfa9fa7058413c86830e1e19c47cf8f870bc63f4c0ef8fd58a1a15827e9cf9f0bc62ef42b283df07fe3d440b78c169ef309d47d982730bc6)) (q (ReplayFast.packedGroup 6 0x86e81f827104ce092c06180b5092e05bc03e85e50bc6086c7d683c306360c9c7f5870a994f0da4820470b82de01f43858c531972329c06783ef06d22f42385c16f00fa015406883e510ae1c2c6054fad80aa178c6658c0d01a20f940d58feb05d90abe2f180870456007c7d6421b892e05bc03e85e50bc60abc10d808907fa00841e14fad8bd6178c0438227045603140d78fc28d43113c09e81348437125c0b7807d055e3efc10d8c2c855f332c1f28155196d006e63e815102a601f402a801b055e100c81f824b04e627ec35080c900663eb27a6c02101890abe00d807d0bd217942f18f4d01120ff41df83c306360c9c1ee808b207e092c13989fb055e32327b3c3fd1fb93d3624b8c708037125c2f285e3059a3d9c00f801b004202ec05e822b1e9940fe2f1849718e240061fe85649fb709cc2b24f67892e0b347b38c2d1f7e32da7e1c0db04913efe04385e304da08ac01685e507fa0f0a7c8c50d05d93d9e166849702a2054c03e803100aa0fbc10d840301ca0fe46668c31170602240648033018a023c1258faa84370fbc24b807d006217a42f285e302aa02241fe83bf078600b418d832707ba086c06b8857018a09b4619415580aa178c6188ccb010e400c13680d102a93b0e1258564999b0fe464ac5e3141f09b42b2485780fa0abe068836f1ecd086e2f1824b04a2031411580d9183d0556115836f181a06bc12d8beb013f029c01a903e806305742f285e302f605f404f803102aa328464c4155813e17942f18a310062027c0be817b02f217942c785e30b320b345d684611f7e3252018c0bf018200c47ee809f02fa05ec0bc90190bca30945d18c39188217ec0aa8f9115f105560be81790b1e1664230409f82aa032406880c1013e3f0c0be817b02f200c480c80bf0b1e16646468c2d20020b347ee8cc9043633442fd8461199a114c514421b813e05f401881550192034480c8c2d02f6323416681792002166c2c785e3092e339409f885703163f6c507409f82fa05ec0bc8031203217942f182af013e086c6508ec2a09333cc22c8bba9d8716642c784670bca178c64c89c11759086e2cc858f08ce17946128ba31872310422c85fb15f1027e157859902fa163c0bc846702f6055406880c9019e00c480c8b83200227ec1668ec30436125c04f8c5a9d8740bc7619047972e191c66d502f973a191c671421b99aa33442fd902e813f00c480c8155019203440be8b8302f627ec1668179200203ac04f90291f0e0c8424b821b03e62fc24fdcc9919222e3424b89faa0032f045bc864717692e0e61c8b831866125c3238c308437015401a81a92002086a822c5fb163d410e1668156a06340646114fa7991a3d5e2f285e319430b345184bd9814e18fc390867b059a08625e0cbb9092e2eca30ac70f0c292e2e7ae8bd882ab31b40ae8b8b02aa17942c785e30b3205ec0be8bc11f4e2eb42338459191e125c57a4bd9984a09646504b8b82aa3d5c1579029006240647c3816900aa04640c28bd9184a328412c80a70c7e1c843638fa71716323a7d3d029006240647c38f5702d201540aa82af1942309412c80a7018202cc2f285e3175f0f0c7c983271911270622c8af482ab3d5c1579029006240647c3816900aa3d74053863f0c82190c390870f0e0a196433d86bb0dee27040ae817902fa3ffc8218fa702aa2ebc8184fa782fa05e401890192052030405980550bca178c81282cd1f4e30cc5d18c3918620dbc22c83c306360d5a7ffcf870bca4114519815701d63ffa822d025059a2e8c61c85fb08b2132a821d029006240647c38f5702d201541578f5d014e05740be81790c7e1c8433d8151206240a401890191f0e0862820c0a7207f18f438f862700d140c62cc858f08ce31045d18ec3187132061668157175f002410a49c1a05200c480c8f871eae05a402a82af1eba029c32187050dee2ebc0ae89c118823e9c61849c1855e0574814803120323e1c7ab816900aa3d74053863f0e4219ec1668215055e40a401890191f0e3d5c0b480551eba029c31e871f0c4e27040018c8106ea01a2640c1fb19012f1e02a8bc6a05f166425e858f08ce17945198a29092e3f8e22c8bb29f4f05a40bc817d174630e422c85fb092e132a7aec25720612ebe7ab82af205200c480c8f8702d2030405980550bca178c1df83c5175e3104614825f178f3e4c0534baf9eae0abc814803120323e1c0b4805504ae029c7ae8f9319662f1c2fd82cd02f212f42c7859908ce40bc5d74f938c7a1c7c31380551eb13d76814803120323e1c7ab816900aa095c053863d0e3e189c0be8cad1eb300dc1b480689eaf0abc1f88c849e9b0f0c6184bc182fa05ec64c49c193822f040bd8c489783270406080bf0bc62f047ab856518c52f0601890191382307c12b902917820b347c3816900aa3d627a4c257059a3bbe006821a9d8711642fd8a289383030405f85e30aca27025e8c0551f4d27064e080312032001c4f08eef1d8640a401890191f0e001c4f0816900aa029c4e08bd09ddf40a401890191f0e05a402a817d19e63d247a84bd19dde18f24e0c0312032001c4f090291f0e05a406080b300aa17942f18f4d13822f44812817902fa2eec67980eb1e92029c31f86410e421c3c32c86bb02ae125c66a83c319920c6c193845906ae0da465949c180aa40a401880072032) (ReplayFast.packedGroup 6 0x8ac1af8065176602ec2278c88829f01f402a80a70c821c3c35d80310bca0c840a78beb018613942278b7d06ad2fae043863d0e3e189c02a85e3045606bc5ea803500d22df61b98c12829f0c840438055014e190438786bb006217942f1851506be113c27280c304560694176408d810e01f402a80a70bc6098480a832304560694046863d0e3e18cc03e8fad1721023603e8055014e18fc39086110c7a1c7c319814f006a1eb46068b7f064202323d6c0550f59053e31f87210c2218f438f863300fa01545f58b7d064200cc046c14f0119407e12f807d02da015405386410e1e1aec6188bfb185a00c402a85e5064214541af870b089e30cc1fb84e497ef006c7778cd50c3a3104043900305be1a7c0b6807d00aa029c31e86410e3e1c3c31386bb19920c845fb8fa386e633aa5fbc087006201542f285e306ae01a42278033006a13945ce8bf701863e8a80ec6410e1e19c431e871f0c4e31040439003183a0b7c34f803100aa178c81a8261034e40e411581db027a007c01482ad056204cc5dd4eef8bc60ffc7778fdf84e21592777ccad1ed63e4c7774f9d85623d8a7c9cf93196e30b41f08ccd19713e4e1f483e3186233346654f6b84a2096c5ff4eef87fe05b403e80550bc6029c320870f0d7619c47778c2d1ed609b481b4f6b80aa178c6058c2d010e09b47ce4eef8bca00c41ff84e5089e01542f18cdf06420d7c1ab850d06e615a41368c3499bf30c46668154995b0ffc5c1c5e320391eb628a82ec86031eb403e816d059a0c023d6c0c901a2411a180ccf304b233041f88055014e18f438f86330f5a316c2ba8cdb0c8e0c023d6cb8319e633041f8825900aa029c31e871f0c4e190438786bb0ce21eb431f87210cf600c41318f4d19b632b442b850f03f633ba656c2591ddd1eb6679825919820fc401880550b2e163c60b852b035614540f087ad06b20d7415682b1000a113c5dc8067191304f409c4b838bca33041b4836f195a137c66d4b3f982e33cc2cb858f0bc633044fdc52b0c9f1454520432384c2407a00dc01b18f90c067d68b96829f053c007401b80362cfc191864f06020324068904b13f50c0659f801b0646193c6428259205a05bc03e8055014e18f438f86330602001c62485751f5a27ea180c01b06020c8c642803104c63d342b68c748e0f143c2acc1fb19bd0c8e59f8301003615643278323019e032406889fb04ca3e4a191c01b06022cfc2ac864f011217942f180c307860c9c18d824b205a05bc03e8055014e190438786bb1fbe006c6428055191a30141918c888c9f0b342f18f6b19091566180864f0ab2033c06480d113f61b247c9455980363ecc00d902d00fa05bc59f864f190a096402a80a70c821c3c338863d0e3e1b3418080311e9a1c1c5c1807d02de096402a80a70ab2300a5c1cb8318d91c1e8278cb88ab3413432286f90e0e096428a85589e9b02242f285e31e99413e12c803100aa303c64881ab0a2a0bf415681e0a09b1b24646464f8036178c1808b3f02de01f4166864f1ed717ec522464f8c9e0324068902e8c9f30740d58257205a193a7a6c3f501ce3d341e14b8386de13042054b3f80362cfc5c19019209630925c1c01b190a163c2cb852b11d723ac2f185550cda239e0a888e6967f0c04044801b205a05bc03e80550bca178c5c180c304960f0c1938b3f2032098c6168c29183e00dc1b480cf20812cfe1808b830186092c59f82611ed6033c0688f93970e191c6294f6b8036178c2f2830101120f0c193902d02de01f402a80a70c7a1c7c3138f590bf623ae2f188ea9eb301546648f5919652cfe00d8b3f18812e0e180801b205a05bc03e80550bca2e0c7b59019185a3d740538fef09be3e4c6144fefa03230cc816807d02de01547ae80a70c8a1be43838c410bf615642878c3d03f63f862ba8c1e9707022401885e3018e033c06480d1170608ac00f80c507ea314c80f8b949ed7006c16f869f0bc60c04816816f00fa0154053863d0e3e18cc7b585fb11d723ac0a88a449f5b00cc04848eb8bc623aa5e8c51517a12cfe2fd801b0b1e178c2cb852b185a2fec28a8b3e9ed7022403e80310bca178c620822b005a06bc1e08bf71ed600d40488b9c8603125c1808fe1092e3fbc618801b1f593fbe00d8301092e0984628856f19a90c0600d849719aa3fbc6188259205a05bc03e8055209a029c0678c510d920c04647504d8036125c66a8fef1862096401886410e1e19c47d68c8f05fa0ab47e18c0d20971b24003503f99aa165c2c7903e9fdf006c24b8cd5205a05bc03e8fef019e0324628901f17253f867f08c8ea07f14ac7db8a429fdf01542f18087200608ac60681a504ba3edc1764fc380aa3d4a7d6c30119a93e6610a8069194f18ac33e470b87c20154190870a90af0154385c36f06b1006e00d8c7c8c2f3d4c7ea860e843701542f190030456305c0d7825b013e2fc200dc21b080640fc136827104ce092c06180b5092e05bc00d807d0bca178c42b83bf0c8e0f141e1831b194e2e1c02a85e30abe143430b870b1815185e02a83ef0c2e3e625c3c0cf01922e1a7ccc0550d7619c41ac83691f32301a653c16f00fa01545c18c2d1852032401983ef194d215e13682710496030c02a8c31181a1c2e0d585e31fdd086e81f82730496030c05a84970bca178c10d8c8d191e32441e1831b10ad))) (q (q (ReplayFast.packedGroup 6 0x1f41fe8cb71816096c053863d0c7e1c7c39086330cf61b1c1d180051e9230b419180911721077e00d85e50b2e163c2f181df170614ac1aa83c3980a40ec642435583be2e0c34f836f07c6006c03e814b006201542f2859b0b1e178c0b680a70c7e190432187210e1e1c1432c86bb0dee402422780e306aa02241e180210056031413087ad1ffd0d56320870f0d7618fc39086c70b1e165c29583e3003601f41aa885720a633aa5bfcbfb06462dfa675ccf308a233aa1aac5e506420d546688cd50bf62c72829c3a91f6d40261ab835d06360c848268fb719a9077e00d85e50b2e163c2f181df180a4024828cc85209f14ac81dc5151635402606183e3003601f42f183fd191e0c843608ba19faa1c2a360c6b90e421b1c1d1421b971a0c8c61241df86de0f8c03e805502da077c34f80a70d82113c5d0821a9fbf139c2054ba1817a00c42cd858f01da1eb6161813a843701f40b68055014e190c38286f70c7e1c8432c80c3016e006c0a585e31ffe412410d822b08b206943d68ba08d83190438786bb0c7a1c7c366862701620dbc1f1803100aa0d5c0028067027a102c273819a83bf05b41f1807d00aa1b040ef80a704b6305c609c4511825287e2cd858f058604e2360c3fd02da0dbc1f1807d00aa287c053825704b6337c5fd832106460d5c5bf86c120123eb250fc0550c7e1904390870f0cb21aec046835683bf0ff406183e30bc618fc32087210e1e196435d808d1faa215a046c16d003601f4005832102ae0b3466f401b803602340ef80cf01a218d43648b9c83bf287c0ef86c91f65077e0ef808d19193e060538f81023d287e0468a1f03be3234336c5e31fb5077e33681df1f6518d62f286349d87178c76141df83be287c7ef4c89814e18f4320871f0e1e189c35d8c8906ad3f7e046801b0bca3f7413986359d6e32420efc66d143e02340ef8f891fbe32120efc36f07c619b42f2801b0062287c27084e709ca113c046807d00aa1afc64281df0c6a054c81d80a68c6b163c2cb852b0c691afe1b783e300aa3f74125827304da309460281ab0d7e0d5c18d8321209a323a35fc5e30d7e1be433a8feb03b919b600d808d0cda27ea823c2bd05f93af680c85e509ca163c2cc8c2505fa0af4231466d8cda00c42f2801b143e1384817808d1d7a1b246474ebd80aa287c00d85e50062139422784e109ce0dbc1f18ebc93f7179475b86c9192119b650f8b83190a0fc403e80310cda411c02a801b203e1aec3878641014e054c4fd501f87e2179401884e5089e015480f831b064241347db8fc706b941362f285e3209702241e150478496096412e869f17f6303c04380e71e8f3d1c062501f87e2179401884e5089e01541ab835f06e61454609466d811a287c5c18c850cda14543648c048cdb015450f801b0bca00c427084e7170632141b7903b07e2163c2cb852b00fa407c336503b87e240ec31e4ebd86423af281dc71f0d9a102a80fc153014e09746014a1f80360fdc50f8c749fbf001c652c5751891287e00d83ff0ada321231ac66d0a2a15d45ff41df84a609745ff40a18bd2022c1ec85e3143d023e0198321011e18dc31a870f0e421aec3678b7c811b006c2f2808d01a202840ef4b9587ee32e2050c01b011a03240688b950106033c5ce8707059a031c01880a113f62f6603082630189028600d83fb01412e562f28eb7172927ee2f28b831d6e27ec6714b9d8bca3adc62947078bca3adc2accb95064630ca10ccc4106462e72050c08d01a2032406780a1003601541fb83ff17ee332c6298b9506420c8c61982cd13f6086439086b90ab21c1c1ac4559819e034462983750ab127ee2cb858f0bc627ec607408d8036023412b82cd203e0fec5ec903b194a3f847ccc5e307ce3f7c6644ca5811217942f1801b07f60f0c1938ca500fa302c0ef81ab006e01541bd8f98a0772f6400d901f011a0fc41f1903b120302242f285e307f60f0c193803109c20efc16682130bd62e0c63a8647082609146558900a077179400d8eb719c540e61bd840aa05f02242f285e307860c9c01083bf04c63d3406280d91d9932f665e8385081532ae1b983691955407e00d8bd91f2232dc00d8bd91f220f847f0c5e503bd3e462f283e907c63adc6654f898bc63f7a7b3c2631fb93d762af80551f213bbe02a8c89800a01a25ecc08d04ae01f40b6805517b1086633d82cd04ae01f410c4bf787ee0ffc6714b7d80aa17941b783572076102a046c16d003601f42f285e3011a02241fd83c3005a0c9c5fb8c071f7e08ac1308c8916fa3322644c3f107c632cc8178f59006e404c0484c078bca30b41f18eb718652fde2f2803107f6139422780890bc60f0c193831b005a0b7c02a8bf720063efc115869f04c2029c31e86410e3e1c3c31386bb1eb22df402a835706be0da428a8c0697ef17941fd80890bc60f0c18d8055185a322435d870f0c82029c1258f671eb9023600d8eef0c3a2fdc12f816d003601f402a80a70c821c3c35d808d203230c4616814fa0320c8464483f7029e3f846194c89806201542f284e5089e3e241ab414fa0320fdc619870b0a1e07ec61e408d97ee097c0b6801b203e02340a7801b16fb313c2f2857503bf3adc65c414f810e097c03e816d00aa029c320870f0ce21aec31e871f0c4e00c42f1814f181a3edc0ee81df034a003400182ad0562) (ReplayFast.packedGroup 6 0x40bc65b408f811e05340b686c913f6304a0a6c6c9029a023c0ef82632032018400d803104b22f1c64880e7077e03124e0c5e51882309461985fb01ce1ffc0624259972a30b412c8c8d1ece0c062f282cd0bf628ca12cccc9029f0fe465c414d83be098c00d807d006217940a682df05fa0ab415e814f170632144e080eb060231f42728ebd089e09647e6414f829a077c018826305fa0af40479019003601f402a814f190a27041808c7d07ee0fec6198ccb04b21e92200c401014d0c062c78599097a119c18049c1829a077c018826305fa0af40479019003601f402a8bb517463d3412c8bb30f4b029c66b8401997a18fa180c5e50bc627020a7c5e50b1e178c2cc83ff07f22ebc23389c11769053604781df04c6406400d807d006201542f2814d1fba2e2c053863f0e421b1c7bd8401029e0c04270902f19ae3f1a200c07d00aa077c80c8263011e05347ee8b8b014e018400d80310bca10041668a330f4a17ec06280e719c5053604781df203201f402a814d175e2e2c0538fef19220fdc64c4fef8c7e1c84363808f175e077c80c801b00fa0c041fb83fb19ae332a5d7c3ff07f2336a0a6c08f03be098c80c801b00fa00c402a814d1716029c31f87210d8e2ebc7bdcc911e9a3dea5d7c07d00aa029c00d85e50bc63284200c01b0bca178c822901c829b17942f183f919223284619408f83be098c030801b00fa00c42f28401175e05b436480e31826031404180890f4a32345c68c8f029a023a5d7c6c903be2ebc6468bc7a0322f1a7b3c5e50bc6328461c4baf8802077c80c801b00fa00c402a85e506de2ebc7b38b8b014e18fc39086c7029e326466b84e1205e323a0a7c6410e1e1aec31f87210d8e19640ef9019003601f401880550bca0c0427284e1089e40bc1ab814f0016410a180c01b00fa30e41808cd719a12ebe20081df2032006c03e80550bca178c7f78b8b014e18fc39086c71ffe335c6478089175d3ffe20081df04c64064030801b029600c42f280e3018a1e943ff85fb20493fbe2008f679ece077a7d1c3370731100636484009f370d5c005832102462eca655c5e5146628ac2618a2297ef178c5d04401880232340ef901908022f1e00d85e50bc632aa200c40102da319a200c1df20322fdc5c5801b00fa015405384010c7e1c843638bc719320fec7bdcc8f19af0c841d14bc783be40645fb8b8b00fa0154053863f0e42196431e871f0c4e10041b7801b178e0b34659c157000201a25e3d01918720fec0a7c6410e1e1aec80c901d029e30c2200cbf718ce01f402a80a70c7e1c8432c863d0e3e189c20184bd08020dbc05b801b0bca178c66b82cd14662f1c50a81570bf632cc0748001064e019c1e0813d009e0cf40874cd788063fbc0ef4bf783be406400d85e50bc60ffc6098bf7191a32ae6508c2c982705b40b78c9897ef01f402a8bf7014e304c12b8c66982740c40ef4bf787fa077c13185e30ff33f543d6c6410e1e1aec31f87210cb21c2c42b808d191d1b3607387f90189077e36481de8d833dec05341e184aa3d4a0efc1e10036077c5c1835586aa32321dfc5e50bc61fe21aacc851ffe30120efc1df03c23244602801b0bca165c2c785e307f2414464641e183be006c0f083df06aa2e0c7f085e507be00c4270801b0296178c1f8861d19c602241df8f4d09be104c1308cab204a28521aac355205a33cc1f887ac86ab0f7c5c141e183c2077c1aa816d00fa01545c1869f014e190438786bb0d82407c7f046c18bca00c4272844f00aa33247d1900886ab006c2f285970b1e178c1fb83ff17ee2e548278c0e83c3077c00d80310bca07845c18355182e303c60e85fb01ce28cc3fe87ff018a0b34811435582da01f402a81e117061a7c053801b0bca165c2c785e30a561eb481d86c083c30d5434f8b9102da01f402a80a70c861c1437b801b0b2e163c29581e1182e3074265cc13099507860b6807d00aa029c320870f0ce2030c05b801b0bca178c3668515145e2c7416682e90bf630e47cd81e08d9b05b403e8055014e1b0600d85e50bc6328480e4355818605b40ef807d00aa0ff41fc8ccb181e32e4190825b014e190438786bb06aa0d641b98cd686ab178c7ea41df8d9a0d5460281df00361b045c18c85191a3ffe2f285970b1e178c82746c1803601f41ff83fb191a3214647851506421b043854eef8d7232f639086c686ab0d54366c3df07c60f9c5c18cc886ab077c1aa8b830d3e1b325e8c08704c20312366c5e5006213942278b8300fa05b402a80a70c821c3c35d83a70c7a1c7c36684e109ce32f25bec089077d0e9e02a836f20110d560b681df00fa01541ff83fb0d3e029c31e86410e3e1c3c36686bb06aa302c606832116f90d5603e816d00aa029c31f87210d8e0fec00d835506de0e9c65b435580fa05b402a80a70c7e1c84363863d0e3e189c2c783ff0b2e14ac1fd80bd00360d5465b8eef07450d5603e816d00aa029c320870f0d7618fc39086590c7a1c7c313801b006217941aa82cd02ae28bc074800b000203ac28a835700ce1a845dd435580fa05b402a80a717a240720efc1df06aa32327a4c3e519810d561aa81df00362e0c3d642ed80aa029c31e871f0c4e01a400182ec99d7038c0cd435583be32340ef801b00aa0d545c844cb8bf6132a5c8c01b0f5b17942f18cc1208a33221aac16d07be)) (q (ReplayFast.packedGroup 6 0xc962cd858f05850abe157814f00da001c1f78325074718d464c432580da0fbc1f48007011e006c166832512023e42192c2130bd617946688647048a2412157c14f000e324465c806d000e0fa41f78ccb1202336a0efd02b140d053e0368007029e40b464283f11fc233020aac3f11fc1053e036814f185a0fbc6038c38829f0f7c64a414d98a6307c13682ae80db023c7d985e300da09cc003803105fa077c0a6824d02aa1c9c156807d181e0af47c48bb5029e2ebc075816b17c105560ef814d049a00c4036827305fa0ab4003807d00aa178c7a986750df21914053816f175e15920a6c1df000e01b41398f7900620bf415682f905fe01542f18c33010e400c1158c0f034a093c778406d803605547d38007029a01f402a81df011e01b480c89e1014e18fc39086c70c7a1c7c319801b064a324466b8c8f0c8e3eb45c64325811a0556818806c811b006c7ab406d811a32340468c0b011a001c0a6807d00aa01b434f81df003617942f181551f1a33220aac0a70c7a1c7c34086c1055a40ac13c408d800e053403e805500da1a7c05386410e1e19c40468155059a30141928c8482ab006c2f285e3146102362c7806d0b2e14ac00d85e50bc60f0c00d800700da053403e80550d3e029c32187050dee190438786bb011a30745fd8155203e132c60b415581862faa046c00700da053434f858f0b2e14ac00d85e50bc640ec00d8007011a01f402a80a70c7e1c84363863d0e3e189c2f28f5909be335c66a408d8b1e165c29585e50bc6303c81d8ce280db001c0a6808f00fa178c046814f02aa40cc1d1806d18090e8e03e8055014e18fc390867b0cb2006c6404155800e0534046814f192a30b20a6c16d0c6a304a046c08d029a023c819801b00fa0154053863f0e42196433d8155190230120aac6410e1e19c41fc80550bc63fb20a6c08f2066077c0038c0f192206ac0b6814c811b006c03e80550bca0e9c1fc8ccd1d8630940b680a702aa18fc1b487211852196436384df011a0e8c66f43a783be001c2f18c0f1866324412d808704da08ac0b681a50299077e0478fb303be001c0478f7918a5077e0478c4f011e31240b6807d00aa077c631825f014e190438786bb000e006c2029019074d10166318c530c2e0fdc80f41df800e023c62983f9003617942f18c9503bd0e9e60f864b06e6315a003c00707be0f8c1f38cc91f3219b41d343bf859a0ac44d243a787c60f9c66485e307be15941368c2d0abe006c2f285970b1e323429382cd080a14ec50a414d80fa015405386410e1e19c400d8f5103b60ab4815409fa08a316a003c00718d901b60d58f5c800f023c00d85e50b2e163c2f1814d00da001c642852b0aea40ec5ff406d829a01b480c801b011e0efa036c08f029a027c00d807d00aa1a7c03680a702da3294642406d8d3e0dbc01885e50c7a190438f870f0c4e1aec33883a7089e139430b85752092017c227803100aa3074824806900da000c09e81db055a04e230bc58f0b2e14ac2f28c4917fe318c62d82ed8bf6145458e414d813e178c7ed809f1f1200c42f2814d02da304c272844f0d7d053604f836f011e01f401880550bc6053481980a70c7a18fc320871f0e421c3c31386590d7619c430b82cd180a0bb47a9806900da14341568005027a15a41ab80bb089e046c09c8bac8c9701f402a808f2066029c320870f0d7618fc39086590c7a1c7c3138213003600c42f2901b0f46055c074800b000203ac1ab80670d422e9a0a6c08f029a192c7b5824f1809192e04f836f00fa01542f180a702aa3efc13690370f59055603e85e317f63fac176414d811e312460f8fbf02a9027e00d808f013e40640a68007077f0efc2ba8c848c2f006c03e805519650efe2f285e303bf406c518414d813e030c01883ff029a304c8238f8a829b0ff41ff809f2032030c1b7808f003600c402a85e50b1e178c2cc814d05fa0ab415e846703be185c12683bf15e9185e1b7807d00aa029c320870f0d76192c7cd8c7d0d6e3f8a1dfcc5b08b22e9a0efcc3918622e8c1908f3d08b219448108356829b0ff4061808f00fa01542f186cd07fa027c80c80c3011e01f402a85e3184a307c12883be813f023c04f8fb2814731241808c62813f030c1b7808f006201542f183ff013e028c0b78c13182e316c17c82fd05fe0ab40a686171871053606180b70bc608ac0d28ef0813f0ffc047807d013e053460b8c5b049e077a0a6c08f029a084c3d28fd704aa2ffa3d2c14d0062030c04f82fd055a0ff403e8055014e190438786710d6e3f0c60646b780fa015405386410e1e1aec5fb414d8186027c1fe80b706de023c03e80550bc6053411581af03be1e941278c0d17aa00d403486270e3e1adc5d047a58186023c02a8c5117ba0c8401a80690c4e1c7c35b8f9706ad077e061803105f20bfc02a80a70c821c3c3388f510062030c17e82ad016e3ddc5ff414d8bc6307c5fd824f0299027e1fe80c3016e0dbc047807d00aa178c3fc81df045606bc0aa8c0518922f8c127809e82ab100c047801b00fa01547b587a502a91fe61fe80c3011e01f402a85e30d9b40cc1dfc7f9014d077e061808f00fa178c60f8c2517f609440a6cfd505d9023e00d80310bca178c0ef806104c6023c1ef814d1fba40b464283ed0d9a179466d8ccb205e13820a6c3df0bca0f8c1f08f4909c2) (ReplayFast.packedGroup 6 0x26633858f001203045c185970a56166c2f18031181a33547db809f01822e0c66a8fb70b1e165c29585e5030e33442fd903f163a05444744031801205f42cd858f01420b2c00480c1170602fc05985e3028e01b40188205011e089a050c1790011027e1658153176500c60b08c3880132f0c0048213013e086c80a8be30072301402c80311fca3214647807d0d3e178c04382610456069464683210a2a02845d680eb02d6003c30887210c7e1ae40538f95019a0e8a050c58f000e2d7400485e3010e09841158029003e166c1d3409f82da01f401880090bc6021c130822b003e166c2cb858f0a560bb4165809f064a02846068bb319aa3edc0a9c2b113ed02862f4832307b2021c13085e30456163c2cb852b1f3e069410981530432300c2f483d905622de45d880a10a2a0ba456942198bc6274a0a9c07d1776338c10c9035199203ac1aa409f8b36163c03e816d05da0b2c01885970a56054c6068bb319aa3edc04f8cd082a700242f1808704c208ac00f90150646089c018807d02da054c2c7820505da166c165808f8812023c20244098b1e165c29585e5081230746058c171836125c28789e4881316642c784670bca10244f289d7198a412466444098bc6125c6798cc513ed054e30e8f9f02a60c9403642ed8b1e00c430e8f9f0012178c0438261045600a400f8323202a166c176832502a60e9e161814502650c96073830187ee0312176c0090bc6021c1308301045501b62c785970a56001c2f28b5116ee2d8c75882ed16dd00c600485e3010e098411583230bd2166c2c7859900da0f6419283ff00622f3c5e48bc5177a0c041658b9f08ce0ac422c89cc8063002419283ff0bd20c8c03683d90bc6021c130822b0bca163c2cc8031191e32646468301092e2eb4233845915850c962f182610ac900c603e803100da178c004808704c208ac1918213195a3e4c1808325181a2ecc65b8ccb1726334412d82b101d611640668fcc864b32b42c7859b05963e7c03e832300da178c0438261045606941139015064a03ac1d38497080b09fc0ef43a799b633045f88b9706ab0c8401c80cd0122003c30a8636864b17a41ec85e51782286c56282e9139d0c06014801f0b36163c2cc82c308ba04ea0a9c00716a22da45a68b4504b600e406680a39f560242004c5970b1e178c004803102ba05b46028c850a5632341aa851502a62902018c0a3178a32b401840a3995a304a047c49717820ac460b400998ce028c047815d0b36163c00482cb059a0c042c785970a56300c2f182b11762193c5dd43018bc626b20a3c1470601028e047859b0b1e00241658c2517f62e8c15885970b1e178c616852b014627da047c15d0012023c2cd858f0596319c2cc858f195a119c166832517820e9c6068cb719a20ac422c89a2864b17940ef89a514460c940ca8853077f046c5d543a78b32163c2338bc1092e305c66082b11346115467243258bca26946558c1705622ee2180c59b0b1e0b2c00385e516a22d1c5ae8eb1077d023e2cd858f059630946188bfb17460ac45d185e50b1e16646568c2d08ce30e422c849713ad00266118009011e057212cc27d0189023e2c785970a56023c2f18259059a163c2cb852b0bc608141808a41198a302c2878c1a8603163c2cb852b0bc630746648cf70a2629020a3c2cd0bc6051c52285fb167d051e2c785970a5633246798497040a051a12ccc05191a321428a835511ce29020a3c5e5059a0c045178c1d0a2633da047c0070b2e163c2f18b5116ba2ddc166852b0c9e2d8a004cb8304ce001c2cb858f0bc600245a48205055d00261ff80070b1e16640478009028e2dba047c0070b1e16640a38b6680133e7c1ff83df1846023c7c3858f0b320024390863f0d72029c12c814788ba051a157c5270ac1051e0a3805f143d096624b8f9f07fe0f7c03680070bd217942f38b5d16d22d8c16683211466096427e8a2a84b3130c12c4009892e0f7c363800919ae3232004c3ff0cf61964166800884b310241ab41619882165c2c78c2d0a56028c263408f811e095c12a8c04811f023c6124155892e31f2004c215001206ac0ab8c0d092e305a0a7c3ff1f11001e003815c8147310428a8bfa813f17ec15889f8811f096c5fd408d9ed2189a036c3f9170500c60b88175177205845e7401b80aa020430d870a800f00c400380c7019e034400d806d170e314c0418fb304e60fe47a3406d8d92006e00380d1019e006c036808f011a2e740518c5a811b006c03685e50b2e163c2f1809f011a321464681fb193a14842878b1a813f006c0368355011b0234047c01b000e033c068806d0bca178c0478b9d1892027c631408f8062006c00380cf01920344036808f0b2e163c10c87070436053c030901904c630e47a689c104b207ec61e85210a1e131a0a7c00701922dfc068870700da086400d806d0b2e163c2958b910a2a17942f18b1a811f17942f18c53192232842ac406d800e033c00d85eb0bce01b41fc8b831892023c1d3414d9ee21ae2047c03100da0fe45c1800701a2033c0a68c49059a006c2f280c7170e020c3d180c504e20c92036c00701a231d2003c08f1f66001c03683df0cd9001e00d85e50bc6053c650806d055e40b40038c8502aa3262157c06d055e09c42f183df0ac90abe1578c8d0036023c1e1c5eb0bce0c941d3c31903bd)))) (q (q (q (ReplayFast.packedGroup 6 0x290603a839e94673c843764a3184d60be2367c6190d9d28be37d86fd0dae1c54221857f0ba528ae14f85810ba5288e2bb84f0943f40141824a1b9f92197216ac28b05a9285613f831882cb01f403d8164940f404437689fb8e2a174a4fbc42b093d279604180d7018927862fb83d493af12cc25549d3809602624e7cb7d20960c9c76646bf81ca1afa4e6c0d10192033c6aa49c186420dd44d6c359134b023403449019202344c12f8d16860305f40728300920b1404265490184a6094469a48eb807e0262474c4d7086e1292473c17f01ea056a42bc0fb02b5214e2ec85e1033d1abe06786ae8ff310dc25784cd09490c56077817702b503f60ad8f5501fa129211dc3151f06011c11e823b033a1c042d384f485db142417647ad8a16168a18ac31501c63e0c023823b01321c0425c85a7062d1e9618781988f4702fc0cc4723867a0f52326c26505090476158811d0c9a076a18bc317062a17e2390c42f08991c7e14782aa8d5f00cc357471781b23dfa387c18702651c3613382848e17050c0cc41dd80be0772384c0c900660192383c0e309ea1072382c4b90bf11c06087811701e20aaa37fc5670aca1be6280854e8def10bc31146ef863a0d5a373c0ed02750d560c2805f06a91b9634f834a8db70ffc36146d38a02149a357c1ab04aa1aba0a7c14f0c6d1b3605780ad05f10f4606d83d101311b1e01683488d8b00a40ea46c384e6159a360c4f5033d1afe27b819e8d7703b409946b781e6188a35ac27305f108fe02480d7047e025a359c62b2079026e06d83cf01351abe10b8ca700c91a0603f81a90d011ab6072819a8d470fbc2288356843700e40d4821b042d1a8633183048d3f0cac19485a28c2f01947b086168d3b192c2754691826a0b262e382c285830b042ca82c88d1b3e841ac4681849a3df2051c07b0145006e1f4801a8c1f016c30741cd820a073233fc0d1207119f60408cd68cf70fac7ca46758a5a34fa339c3e310ad19c603d8fac8c2709543094383870a0e0a034c05500d1019602a806480d70154035406780aa019a0edc05903b5024603d8090842f01fc10b415780fa055a1adc05b06b50d6602d8358874b02041d2435780b60d5a1afc05b06bd0d7602d835c8247015c091411f80ae047a090c05702410ea604083a8855f1694157466d8e2e1c32335c7170d21195638b86548cbf1c8c32f46698e1e1b92333c71f177d183638f860c8ccb1c7c36246638d5e1ab232cc6af0d391946357868c8c9f1abc332464b8e021bfa323c7010ddd191638086da8c871c0433146418e121b0a31fc6a30da518f635186b48c6b1be4335461d8e0a1bda30dc7050dcd003e390800e8c331c8435946118e42199a007c611001d1836306800e83c301640f0461781d6015c7ba41b98b7e06e230ac0871e0d17862d285e08bbf169476a45db809a3bea2ecc5a51dad15660728ec8877702241dd409d8106027204dc08301350ef604483bc878302241e0454b8bc6152a0f8c06103e108ae043822a8447021c1114225810e0892113c087044d15460438eae8453021c11444a78bca129a2a7c5e30a9d12a62f284a88957179425544a58bca1292099c05f026504e602f81388277017c09d407780ba01da04cc0830131025e0418096826f017c09b413580be04d2226c5a7089915362f1854c8a93178c2a844cb8bc61522155c5a90555131e2d285da895b16942ef415b810a056a0afc08502bd10262f284ac828f0e840a3440580c23a5a1e1c00716cd0e9e0038b548747001c5b9435584e63f62191c17900be050c33942ed8a0e00ba159c2db04810abe2df85d88437053c33e411d82da0164158811c843313dc76c421582fa13920efc4e109c610dc255415d81ca107a0aac5ef0bee0c620a3c00904ca051c17e80c10bca165c2c785e302aa2c7c0b082050aca148c10a8c8482ab05740048265028e0bf40c48154828f0024132859b0b1e0b1c0c282f9028e09fc7ad414782c200242c7859702ba051c656852b190a17942f188eb0431051e0ae82650bca165c2c785e3040a051c2918c8503be125c10ccb1f042b155458d41df982e30e467782550a22184a0a7c70f0cd20712036c02b069900268148bc318ce002480c85eb03be08540b081fd03ea0904638806d029e08642f28eb71f7a321210ccc5f18c615c45ce406d859a17940368c7c842b40c400441df801207e40b041dd82f203120b0c00716b102860958462801300240ae408f808a3aca004cc67011e00242f280a11d6e32147de8c44814331c4050808f03ba058463e41dd800e166c2c78b7719e6125c0ef8edf0595028600480a082c317942f184972089054e02c81dc811f023c0a98c70811f178c047826d1fa1054e2f580090bc6023c043826d044e08ac0d7824901ae007c06283ff02aa0f0a0a3c5970b1e178c157408f8bc6023c053c0c10565023e6388009011e0f0c2f28eb702a902862f585e70631027e32180a6811f300c0048f6b02da01f402c808f013e0b340d58c45042a19fc37c864518ea0f847e5409f87fe1794272844f1ed605b403e8c1f186630d406983e1014e1904616870f06420dac813408f80b23dac0b6808f059a06ac0508cdb07c2027a050c5e90b1e179c2cc849708ba13f4655409f80fa316c0698618811f30e424b83c280db125c482400980120572018c45313bd) (ReplayFast.packedGroup 6 0xd8405e80ab084633dc63584f499ef36241b0836906e633dc27a4d899b123a4c1b98eaf86de38ba74bd013012139a674b8e69071239aa74bc37f070239e2737c36906ea0dcc7374ddf86e60dbc1ba8e8899e7007400882db02191cf66798ddf06e60dbc717873d19e6377c1b984f71c6d33de67b8ca89bbf33cc6ef8e939c4239f61c28e1e9bc309547d84ddf8e7a13dc7114bdd8b8e2f72679ccf31b1137663928ff89b13017468e8d2306d63482679c73d09ee33ca6c3cd4306ca34f21a8c24f034e028c04883510c6e3f3c0a94d6b96c20d945af4d558b6634fe7e08f18978b09545e24d17803a004408a4cf7804200442d3834a99e701746924cef804200441e6844b068d339605e806100ba00848268147078530ce61988fa8e7b1cf44004ce38e2633563438f18994332841c283871cf1328673a83891ced1cf62738407197a1cf42038cd506c202f4055805d0846351239ec48908fa122c238873d0fba1fbc0848cc50f02171c3ce84ef19423c6266fc59d0b22118a66dc25b1f39335e2aa85fc8a531a1c15145258a5216442924cd5880e0d8405e80ab19aa101c1b080bd01560dcc2118e1e99ab108c7174cd186c23252666c5ad0bf933261d984ca935b05ac5e2400d99923472001c00d000626b2665c4b3163533261b7837b1c291d862e08760997302f405c805f09c632e42704cc580be2f5265ec05d197a349465e805f08ca018471b8e231af6371c1b984550f7e33042de87ed0a2614f471e4cc18a7a12b265ec0bd0172017c27184e10b7e32e621b8462996f32dc6ef8dd90a1e378265bccb71cfa144473f4cb78a2614547494cb38c021a7634e872c995b0b9c78e8cab8606329e331872e994b1a1c14f4ca19e161bf264eceff16353266030805f051e0b1a64ac0bd0156108a648c62d0d7a0dbc1ab800500cd183e3078152991f16742d081be991b0c741b28356990b069c640c25d02a531f61ac80a502a500fe01f80d500ed31d6137904698e30f24636c3270775055e24b8156824705ac075812298cf10e4631c32f0b45317e05580a9064e013c0174c5b828604d262bc4b3075623a2629c4fd17463aaa628c69b0c8e126a627c42f1893171c2d14c458c123bb260dc57f0b02306a61ec43109ee0c542534c3982f62e42612c5ad0b9d2fee1d983da9017171c22e47ff805e04040cc47f589821262036c01500d91e4e17383048ed7022404386f88ecf16f43b0c607098d1d4626e8083010e09fc36fc1cf0485137626e87508b0b1b7c22d44dd89ba18242c28f130ece1d7604480870b22153a3a7c5931e2516162c2876a89bb16143b584dd17c21d723a6cbfb07ad1376227874f016e02d405980850ec2137417e87f51b3a383c174879302a21d323fac80b0fea130c3ff480b897e13144054bfb816e02a42114761889e181c3b08f128edb02dc054808901062fea3b0c0b701660224042859309c610223afcea10bfd1d660448083004e004c61c473f80ea1cce29d839a8b0b30943a787330eb20a342d98023002616143b086090eaa1cfc16b81148e7f1d8425b8c3c8b0b0224043847f0ba61c4c3aa873f0b0a13fc3a9c54f0ecd1cfe0448085084e10ac4eb875e8e671d3c191876d18261d7c04287330e7e05446b5811b0eba10bc6cd848f188a1d4a606c7130d0e23ea3b6c73f18261d7c0a88c0d0e261a5c3b64c0d9d3a06543b08c0d08e61d742178c458c461d523b6cfd30ed931062438c34987b02240418027002617e43aa85a718730f6c1ec8413069530d614f8c338ca21c742e94c31885e30b62e1846298531c4c3438fe6984b02d4059808905fa0022611c481183f10ac2214c13811202142588c12983b10a423784429837110c60bc29f0ca21b72609c4310955303e0418087048d145e28b85a297ff0b6c5ff4c0d8ec212243a947938ffe0ba43c94c0b806627061f489c0980f021c04185f7180b09fc1224bff839e091a2eecf0f0e550ade15b85dd0e392c6e2d48b1a97f7108c1ec4bf78046004c2d485a702292fc621b84aa97d700cc03390130ce11a3e2d9828d05c21a3a310c62108852f8e2df8f128f5f02dc05a8089010e1bfc2a687ae97c316fc78a4bdd825a2f562178462979f17b42f381bb837606f42d14bc989c602b42104bc781ce10825e2c0eb17152f0604083eb0ccd2efe12d81751f512ef60d381c2977716d42ff4bb981c62ed60bd80c49767038c5d8c17d018908b6130822d175f06bc1114bad9bde38240bd8b78975700ac5c18e9b021d2e9e02180768e4b1c943884ba380be11925d0ca1f1d392e7e7fb849a973b361c6c485111ae12e5e1f1836f134a0d725cac49707512e4e30285f89723021c13580c4971b099417d4b8b80ae3e025c3c051005d2e0e28185c50b45085e05880af0ac905fe12681a9042d03d60bf80f502752dfe2e08f1296fb3c2c3544b7984ca0bf25bbc3ff1d712dce75085fc96df10a4234844296d33fa42768b678c961cb25b1c1cf05552d7630385f896b312d42264b55886e129a08bc0ef02b5044608b801502212d4632f86fa969b10c43114b49886211321a7c0db08410d161a28019069d2d1e26084ec8ff30ecc3fc4b4585ca0b4a59fc5c708cd2c7e2e382c4963b182427e4b1b85ae17e234cc6991e1623ea57ac5c7025a0b12569c46d1e752b0e25983b3094929162e3812d08c1)) (q (ReplayFast.packedGroup 6 0x2abc2358afea03b2b6c2388a94a03716b42d985af13f14066293852103d6159280bc48d08e612244315015a02a11ec2478a9aa02b219423b887e9f133e241ed49d98b6216cc4ec500b864e0ef2804c5ad18693ca6794849aa007130c239869d19992a0e2e28a82995732ac2ff4fff9ec60b9c6554ff7898611cc6334ff38a721d9a7f7c5390bbd2d262588b489fdb130c27643c1864e0f025b9c5b50aaa130c5b94feb8a6a2ad27c0c4c11f013f962e285050b453f8e26284c115fd089613582249fc3131457d4fdd9ff6174a7edc4b1086211347ebc3271fab013c1a44fd18b86168a7e5cf0118493f1e028834a9f8711fc4f54fbf8b0e16242904fbd898617f27dcc5c5058d3ede2e28c909f333e6474e4c17982e30727d8c2890539318e1968c629f5b11b423f8afa9f570ff40624049809202627d3c47f18353e861fa84fc992307b42934c1b9836324279fc2e71e7d14a660d85289f3f084447582489f3b2c9c2348b069f37170c2904f9985123fca7cbc4b9078a0fd422684330862412a67fccff08c93e561fa84229f2716f42954f9191f60a7c14489a89e430b647904f8d82a2233a294c5290ba53e2e2b783029f13412c1fa83dc9f0f12242468866884b13b421285ce9f03130c57949fb8b5a27ea7bec2d916b90d4606583509ef7060417c4f79805600640894f77882a03127bac5ad1ff92e4e2d28b929ee310e40174f6ba02e174a7b3c12d08c93d8e2dc82e70bfd3d862e1845c9e5b23ec7968ff89de33bc43954f5d88fe120c5564f5b8b3a164422e4f1b9e323c6c2ff4f598a6a173a7abc5550a5e3d02648c5d30e261a1c36b8c909ea703942114f4d8af20c0a79fc61f1e3128ce79f842b08fe28ca66bc5b519ad3d262de85209e8f11cc2448a8c8a5314a43894f3f88561fd233ac43b0b450e0e33a838295a710a45694f3d803e02ec1154b5d8b4a2d72392c7250ba53cee1728a3c96d3130c23482e516d13cbe322871b18493c8613f824895a716c45694f0f88fa11a454f4f0788da3bfe1448f2f1d393bee2b585fe9de31c547fc4bbb8aaa2eea776c17701893b7e7858f189db3144c633477180021dc276bc47d08fe2ada76ac53b0a493b262388ad89d8706d4134822a9d7b02bc056822b0052056a759c47d08fe11a45504eb188e621c2749c177033d39de14082489cdf0ba47e98e6ba01617fa648cf2908852efe0688c9080b301645df4bc987ee2f225cbc0d1172d006e068801a883b100c20e409180720242007c059001d39a67378e6882af05bc0ab4bfb89662fea61ec4b51879313e2d38c4e977b00d45de4bb984ca2ee2733c3e90cf919ee02d867a87530f841d4473d83061cf23acc4b70eb1316e0bc8c5a98eb061463a4def85ce3c726f1c0db01311afe0be86be8ce303243384ddf8bc602ec02f80210bca02f482580611f7200226d4c60517c50f4602383d08aa309a42a840038a2a000a6c4c07d00fe0b526adc3ff04da03126a3c02d03e134de29785d09a2314f42ec4cff90160c8a67cc59f0a4d33de2d082c686b70c741ad460f87fa09b42a285628007000c3074cef83121382650c04d022928e62978a38957f14bc59845318a6214d4599441d86de107255dcabf0aaa2aea33acca10ce90e0e6508d470706352a650cddf19412ace55b852f156523ae06a88ea99cb01040768145021d336e21884a699a3060c08b4c9d819a0f9c0514c818a0a00ba633c5ad1e7e17f21d4c31f07511c2e0bc80d70e152f1628383b109951b3e00c8c67051e04322b0c1ad03e1157e2af80c30ac11ae602580968c330ddc01d80cd07c60c743678c8d0d723e9430c86d1066a120420546cf86ee00ec066846f08ea0cd4367840a975b11bc23a847b15cd1f96022839100ed1f4e0cd8c4503311f3e3f287d308e61f3a3f2c47f08da1f925c5c51519011d0e2c5858708cd189631285fc8e7b128c7814739861213c432586aa8e63164c2d082ca8c6702e405581988c2f05cc22c811e883b10741bd83811ced107673383871cd50df61c08ca2835705c466d400f80fe06ac00743478b8e0b2a08ec5c30a4d00061b080bd0156008400880011b1204741be83cd068e12d420e437d80ba09de13b8d1d06fe385213bc37306ca346a08ecd8900020d8402e8d231c4233bc1b48e1880a716c42e940019b120d8405e80ab08460004003811d0e7a12f45d1806100be017402982771c4235e46e28df107de33dc0b98459049e033c3988667040e18cc11f86711ab909de39e84bd174602ec05c806100be0dcc6f78d751b7e033c0b9813f08a6093c7b18f9d0e720ab4704819505e5000608e873d097a2e8c1b080bd0156018402f805d02c2344468e8d0b19fe348c1f7845106ca093c0b98d1b19a2107c1e78cf9017202ac00e801109f600040cc8c9d021900063988053027a06543db8277014600045c5425586e20df469b411d8e7a3a4c6c485f519ca09d405d80b90156018402f8743062e3b040cc822f047208f409e8315178a35d46df8da91bc6356c6cc8035034e09540648617023a0ab45d64bc580c2017c1f783731af237146ae8de51b3605cc22c807b01922f123a1c4bd17460d8405e80bb0156017c02e801d0022347467f845908463b043a182db022a30f418a87a10fc605446824e9399ca0d8405e80ab00ba36247498b5709ea108a749cd8919ca) (ReplayFast.packedGroup 6 0xb0487182df1bb23aa428987eca1db1e843f180bd0172138c873c05f21dd1e8605e80b909c610c425887a1094d40463218162800300040d14ed98f3a3cfc4114ddd9bde3646653909a8f9b0b9c70647c780be388422c8d788f8b0b842c247bf8e36192c2bd84f08f130b943c447b78f6e0b9c3c8468d87e2069c34644578742132a000c001017a439c05c84e308ae38da000d0e7000243b23d0c0b9003a056a3bfc15120210006400847300021efc2c987cf0ee3188c3e3458585160b4222bc4bd08ae43b487387e30b0a1fcc3d0828b0b56164c61a80b9003a1f3c258815b094d1dbe2468c348b0b43b4400847300a61c4c36b90e700021f14261859316de1f8431187cc88af20048738775017a02e427187830986388c40090e70eea1e0c26180bd0172138c876847300c237742d580611db21dfc2e2876f0b0a115c3b8852d0a4a154c312477180be364429d87709db3145476c45858e4a0ac42c280529013017c1588d7a8fc7200440484c309821f8a876d0e7100200048768cbd1a221f163df84c30f8943b687387ef100202f405c805f09c643b4877ce231af6115471b50ed9046130c3f750e7a1ce345a875c4b90899439e87390e980021f02873c6f70f911dce37b87729fbb11fc7ee50e58b8e3262871c06100be43862cf8591058d437e29d85268c4318842e74bbf87c62efa830c53b20c10246065809096ab12bc5aa4c5b81da316a5d5c02d17550d4602d83508d83036c360468d8a2a1a345c550dd86f600dc03349ad80fa26b286dc04100ed2d8e16d8b62a1b30d4c71050d785b617e286ac0e51fb13c3679a8f0d11f5287e50f85d09e2310ac2218f111e69434e1338bb296fb2df484d4f5d9eba2a4c2448ae4a1a3130478e50cf8a96154429550cd810602241ed50999cd234ec84c8d4aa19704bc66f50c9825e118a863c12f058d431671b84591c4119f61f584970cf919d68238674824b049416350c3825a29142d08b1ea183167c2c882c4a17f07940df50bd858e0b140f482f89fc7147c2d1484585ca2112588c18905f12bde7f18af71621427684e8a84a07f171c81f50bb851e2e0a5aac4cd16a942e62c08600a153022485448f385ce0b9447950b785ca0b4285ac3f709c542ce1708950a163164c29350af84c2089a0efc1df095142b613082670a9542ae1308222a1530c9c01750a784d608aa826d04d0011429619683baa1470b1c1618185026941b6056906c9e8f3d1c25550a184e615a284fc4591359427652382e113f9426e172830498930a3c62446918d220b0284cc3671a810ade2d682b71e4d422e2e290470b454076845901ca02f098c29149a185ca268280ad0172029425e163909581f2168a33ac5c70ce9424e1488293005d411e14a904695b3018405d8ad88137012c04d4917922e24d423e8924a08f0a5c0174a8fa08e21842468a8ea08f121c23f88649d4b16b47524ded9bda397c1668da68c4b16b4312502584e207c280eca1105d2270a57bc4c315ed2b9e812901d208e2b9a00dce2f1c5237147068e211a4638ec6cd825d0a2a05b400d480990121ff425f87f2a123171c21d82970b45423e09682c09cd7202c2e389a38b420b0a169c2e51cd60b4a444c2e505ce268a42cc2e110b121f643e8889098a21fa846c88d097e221a845c2e705ca26ba59fc131167d422653684c114e5421e335872aa10b03c407985a293bb16b44ee5083852e0b0a778c17d09c51e9e0bd82f88f431e9c26187a0985330a47fc4bbb85ca2eea56cc05f01720be41604a959de23332237ca9508de12142358886952b2b7443d8479152d11be551846f10d921de008802100ba0d341cd486990d221da48eca95210612142378aa09227244c24184871059244e489848f105d21c6241848f10e120c648e846d090e20c248ec91d08f620ba441c883090611b454f4883952611dc56c4869a10a220c2358868a10b12142378a9e90ef2b6443b847915252a5656d887908f22a52841c86b08d62212387c4630e1e1172840c60516fd41fe1428206a0fb0984103507b80ee081a83cc1e5058d41de1078ba7041141d63048b1aa0e7418c155507185ce0c0a4eec5b70b722772837cca70bfd2e7e2db84c5085a2e7c2fe506d81621392835c88f08f62bea834c473091a2202833c47315ad40c62e185a31903140c64046e18a0a40c222dc6e108b525a64b486f712cd1c962d6872493f73fa44fd872aa0cb11cc23f891c8b0b16143884a0788e6281a831c1cb03a600ba830c5c503da417e2818526a0bb171c79b505b8872140c7e8505988722e0a82bc075073540ee243846d10fd187681d8684813f027c30e84c8a0ab16dc21684c5173e1802829c537055d21f626084c310f92df65be829e8ca71a1c3294f77881a3dda828c53d055d413e25f84eca09302c42714ea59d4a174a823c48b1529281e2d88a06a08b0304210504388720cc281fc4390b4540ee374849aa073130c66b503787f60ef281ac403097a13aa819cea1199940c60f38526a05f07d41cd502d890e306a815c5c50a4d3c0678085d2868f04b41a35025a04a4072813c47f0906121c432502589021214557502395d2123443d42b5851216cc15a501f8646117a80ec89110d611f443c4f4787f6138a759d01f1d663d1c80e501fa04a408c80f502595aa2b9c23b8a8ea04711b42418a9aa03f))) (q (q (ReplayFast.packedGroup 6 0x46de280853ea36b3ccc22350d78b52435a15bc2e9051a046c23d82b6a367062427151b18766153a8d7c5ef07aa3ebc1ed51ad82ee3d528d5c59f0b220b0a5dac3e502ea199a42cc27317692116422885905ce0ba442651a98abe159c1fe854e8cf30eb4482463587ea18d20bfc03500d2189c33c817e8c6b0e34886462f8c6a18ba8d3c3fd04ce402a8d2c41f096e108a7ecc0e71fb1076e15881da9fc7412c1de84b3094d147628e8fe28cff18c431f867ea3470f9c12f8fa89fb3099c7ec51a186c61bba8cfc1bb0455460e0c2813aa13b038c0ee509581ee4252813c1890a8a460c272500b80ba037c0624b878d3e2e1a736c187026912861fd84a081a7034c12e836f000534ee1e2900a8a331a642c245178a32145a573cae71a760dbc7364ae786c60da46a24a8f95ce2a3c813848f091221ca79dc2ab1487013408749f991ca2bc451f8f11163126fe243848d15c526ae79d8a7a922329741728a20921726fc52182e113f123fe4fa8a7d05c228fa47ec8f5137a0ba450548f585ce0b944d448f3937e0b9c17289aa90bf217c47a88ff05d2244242fc8f311fa0b844854859908a216442f484b8ac20842422c845109526ee80e909c926b26ec1748a08905f20bc49a519d82f204d28cdc05106992fae0648beaa333011c08a51638096169c8b15197809e04528b1c32722c5211e193834a86af002c1ab4845908a211a4d3c2e505ce269a8cac4e103be0312533c0e121b5268617389a0945328a44ef82e114cd34f61b783631a79464e00b802d06951f9e2178fd08fab07b410747d18fa211b423f87e68fa31f4423987d4902310a423684428ebb204c3ae852f10212ffe041808717fd1e4e3c98deea323022404183d883bf179405b80b3011202140ef518f8106021c2f88246a31b0cf41ed48138ed6204a8c5c5950b3e14828c4c6ff0a992df61458b7ca30f17042565185816a02a4142475d8eba206267cc59519f1460e27184af09551d768c1875d1025460e29684aca3030224043854ea2ff14b433d4c058106021c26e82d91809285616c8a148cf707b4293859f0585053633d814d02ad445e016802b05313cf612382491e7a2f42267c02b087a275c88b84a487570eac26784a4a2fb091c8bdc0d9013141be172906f213545c62c485870b4a14fc0fd852a99bb2dc48b88cdca2f3404c338517781ba2e9a8bac4bd158545ce295853e992316242c38c90a2e30dbc661516f8b5245b62978994963f05ec58f516b97b2148a7d8c5b31f823ec2046c08d044d45a62c3858b09b204c4230514f8be617b48a780c4a2cf069c0a9c24f02a545967b486b09d773aec113516387920d3206ac39b073a03548b0c3cf13a5457e0f88206a2bb01d41cb50dd81a24372791c5870b1a3c8a50fc5b3143d245e2d285a7122d456e5778ed7164d455e2419156a2b32aac76b8a90a2af12245715155890e219a8a9c5a50b4e2bba8a8c5870b1605f40bc8460a29f134c629514d805207c28a5c2411271441e2979106a293169c8a3c52f15d545162c3858b08ba0fdc1ce5143890e220206ac0db01aa0e72846c87d211a224a8a0c5c5059544fe280854aa1ff12e487f44a1865a1284825513d8b4e0b0c1638185212e313c09a513b93ae44e666884a48d8f005c36351378a76083289ac0dd033519d633a802ea1a70ffc8694d0180aa015c02d8d00a267171c898c12d08c544be2608ccc88b716dc22d8600a25b10bc522512b896a44a6027844c859f0ba414682cea1ab03bc07984a69503021c13690d49347164c4d14a0d8b861b8482f802e937f2a0450682e9137d000e1f88002a24f03240344e9984da08aa34ace9905c21a523c9cca70f251b4e07284fc8d9715943698566829f00e40a780908c7318d431c43a7874e3dbc3655125804e0d2208fc0eb023d448e2ae82210a9544860dd82229e0712547814279849a09e288fc45509210c8619083e906b1019e0198066a23b02b4060841ea0170fd48055115802a445288dc28d05a144662b58624a22f060c0ad511580560d22889c02d00560a6434f5111828a35ba887c3f7083d44361e2841ea21736fc1588e08a21317046604eb5830e3ad277ac0411de9044e0208112a20f2c8c575847f1665421e1d989d6826f03b409b4fa1899e3e8425242b9999a421c15c510580a20752881c5bf095932b62bc8cac93f711cc4fd503781fe00ba797c42908da3cbc221432f8b3a129c255832f206d44061fd83ba906716842ca8460905f4404419847f105d24d64928935090220e2880c48d090e247a85dc5a9217543fe2f18b5ca1fb12e41ee50fb88460eb41ed50f985ae1c7a87bc26b05f943d621d846299971794665434f878e0d3a2eec5b90bba3c72879c30108b943c60bb815b003a2792820c055208143be2f08422991b0fbc64650ed87c611546464269810e09a4062422787d20c841ab41bd844e088c0de84ca86270c4c18685f8a1cf151450750e381b60fd41e3809900320eea66dc4b119b53aa66e282b11c1932f60678068901312f427647ed8b6230ca3f1c33d0e691f1e0e0852d04191e863d087f3000220043e3847310463c540d147c78f421fcc05e80b909c61f1c87347a1803a004408a80bd0172138c00080610f421f8c65e90ed0eea1fbc3f687911d5220246e34ea99e62335666a87288fdb018402f8e231b8e) (ReplayFast.packedGroup 6 0x1ba4794478389aa1e8c17c84f71eaa1e0c7868a6e8f071e0c7868ae1236a0ccc7668ac48f07321477b87831b42054451581b916411e0e1708f0d13d212762e38bd485c71f3434c844f05b60b642fb85f50bd6229425e84d509a63d544bb898f0f0e25943c287831e2205444c28c850f4613dc3e9810d1dee2ecc17c8da5018e03a48278f351ada36546d0865d04a20b8c3748fcd07c21272452c7cd0d320b6c16c85f70bd617c48e586d302f205ec4198edb12ee263c4b28f1102a226146d08c4f21651f3616d82d90f9a22bc2f888a5114e1f145f188ac8da71b4c0cc47cd9e66135416c87cd0d9a06623e6c69905b20b6c45f81110be2321477b81b917aa171c91188b10f9a22f2911c28b16fa40244654f338be217ac2fa85f70da61f4c46dc17908c922fe46d88bf05163ccc46a8c85021a0a7c07686510e3a2f542d585bf0ba623b27bac42f08bd28ae18286a70d521a1c38a8a2a9e673ccc60f48c5918a230c4658f75104d472e2fb85f50bd617c436981770fa542ce8598964a263254c7e98948a1733c2c4ba50b7a17242da4bac8fb12e9404617282e111753d3e460847d118d37be2e384628d331a642e384372262472a45bc28b20111f167a78f268bbb12f408c85dc860f0c1c277469985b60b642fb87c50d32274452a8f3f12f91a6634c88b70766265c5be8a3a916f10dc25284ab097a052c6f7894d116e40444d44def9bde1ca434386971fa63c644af4699886e29e450589bd12e2421c0a586991fa51f165678a7d086e28fc4cd89f51672421c7c8814b0d0a3f243e25221947629e48068b38a3d7025408651cb85b245840ce51c183f63b0c12151a78b5a1dba75ecebd048533160008cc4a343165423148ff85ca1c9247ec8fd11fd467e4cb8b25166e3e9c5765011a2a6404434d5161862a2d528a9c2e50b0945264af8a21146a3e9c51e512b8b2a16342cd85a1233d3ef62cf85950b3616840dd8ec31d32148a78dc2e91e3534f68f584aa81f703ec0af49fd85d23c724efc5b30b5a277a2ddc9dd0b7627f242cc101020e00ba12dc0e510b1076e12d81da992316dc7de436d86da34f23f3c5a70fcd133e29d8c90875f0ebc2674279819609e2893c0cf20793e862578fa0a2471674858406581ce0192886c4b72395439e1f191a0a13f170c8e050978112469a1d5c4af07553bd60a28ef4a0bf14148914fe5a292454a033c0c900cd3c9601991269a73170c82f434f87ea0d3a67bc3fd21cd32362288c8c84d301841344c85885e44aa624c0db22c12eae0138baa8d9f171c3674b8b87de427a554c297212d24762d48c4890c3218448e4aa5852a3f9254cca991552130c552484b9096083a4e9c0d713a519de0268f248ce7098c5d9466f821a04440278b48823f05ac08f4005834e2e2c33786110cee19cc00281c48cef15d46f8404b80960c9c1e483488ce71454642867720421a34339836d1a46081471c431187ea4432185c30b062217e2573c59319ed00360068ae706e60dac1b28d38801b003470f51ff8c0e47fa8fbd09b200a47da90fc53b1e2d32ce2618cb2a43b16fc6604fcb8ada3f2a90dc2e91ead109625e84249ff73fec02947678a6e1d9a271c17d09c5486629e85e0994f16dc172900d194e180290bc339089948562aa8ea6a42707b416052118b7a3c4a907c4b509f90c1e2bd830690b30fe442c520d84e2083a80cd01907f23e6a7a7d00521352cf60a882e523d9177e29b85de86bf1b4c20f84fc83b32c840a888ec8243155459e406587f2108a005c0c90066019431386491ed201ec02a817307de185c22c8f4f001604840ec835e9f6b19bc7da809082671a44099520b8a0214141154add876644ec21f810f009e011c5fd4a8d95ba121c44348718a9e132c431c26d0acd2186430847710e12186430847b090e2a32430c86108da218a904c431099a33fa903c46301da1c3a902c11b0ca5480e103920184de07c28ffc2d723f9413e0a882e11e6a286c88d4b519e6a2d4482751fd8556165478951fb886e2b0a8fcd1b10b3a421a8fbc48d1e4d47d68d58522a3e711cc0294fe985ca3fa228fc1ed0a3e14740db8298a2ab455454851f1885216c4310450b95b6142c7848017021947be21883b3227547b67988f398e521a5c3758f38975b0fec5d651eb82b6057c0c184a4a3d3005c014810e8f4702bc3d151e7809e1b928f2c04b0dc9478e17082e9149d47861fa83baa3bf0da48ee4b9587d62e528eec9a5044d476e02a824f1e9d476605480b3033d475e0f2905c9ee303cc7b851d583d20bbc84751d389a6119289cd13917e1378e0238de2a3a3035c04cc0470131194e0a086531e313cde2e181ed1e6e04b4597c5a108c526de44489b695672bdc59745318a622aca8e7c075239b14ec10851cb8b0e163c6224229805a088c114826d178947262f185f8a38f17bc1ee51c5809a43e28e1c28f15e93b560f68ed4a383140c2904de9851e4172166ce111bd20b346cf51bf8b5a2c628dec2db039e1c7a7fac2d7051e43e47fa8318975b0c9c8254adb805600640864ad5975a2b6c243848d15a93eae044806104e23eaa5d8c08907f62ec256dcbad15b62bfa8ddc4131d992b6e5d6848115b540ee0bb91349d63154443cc54b127121ce439889110f211a444248739d6240ec4394eb188fe3ac2271ceeb09c546e62c985a10589)) (q (ReplayFast.packedGroup 6 0x18ec37885f70be2180c25e84ff89fe1b4a301c2e50c06196436484870cda22a232cc98d0cb222b2301c2e511f61a143438ea10d4e180c2b7900c8de3171c642810d01da2f52364c8250dfe20fa336c2e50cb226346c88f308cb30b940a88f350cba3a847e490b68c7717c45f145858222321408643e18f5e0f82299c02b003204521f0c3e109aa13fe0988833163d0f861f085c705b60b6456c84ff190a2b6c086904701da42f227fc8a707c3171c16c818d025a2cbc150caf520ba09bc17c40d38bd60b6406982a107c214cc2f885f505b61a640dc8c8509fe0a7c34286511f921c7431d86590b0a232a32cc29f0ca21c7434586431ff2233479a8a6e8c77284c7fc8a108a670a1c144828b189e267a27fc2d914160b6434c80d30be217ac2fa82db03720a841f08c8511f61a147e484ff0a6616165368a8502a2161480e90910c3b2f74086453381a60b6434c80a5054213fc47d86851f9214cc37b8a548a672934247853310ba29ac53b8f3702a223f42c244ff85b2232224dd1bf1f750f86069859105b6321477b8bd485430b6c16c897081a7034c2fb85f105b2229406983e108c9086e2ae890481a7029434c82db05b217c425e80d30436216c52c8487090a29b48288a4a8437086c501896b0ce6230a10dc5f10436209c4668485118a4144460421b8be2086c150884d090e121450882afa0a227fa150c42b02a2126c37686471e161cb41508975090e23ec41e42a191f620f4242896720a6335c4b9421b8856284c4bb81510541034e05282d90be2034c5f1821b14c62a142418a4f0826295a10dc2d9014a17c45f180d30d32086c5368a590906292c2098a508437086c09685c7055e109c23142af855e0b6c2f88be3097a0b6430e8a6112d6230c2d6828b02a2126c37686f10c8e19b432c872d09fe0b5466682130aa6152c52f461d8be22f8c06980a505b2187431d848314f518ee16c8a4c8c3b0b642098a54855f17c45f182d9014a034c5088a03090627fc2098a0084371a6425e82db05b20abc6d4821a8aaf054421582a18c3a23ea12bc15108561ed210dc2db05b2095c46482a11372086c4da42a185d20a8453086ff14b10a862dc82e9043625b466a860084af0b6c16c899f0c761a1475085571e39086e215815109361bb43788f0b0c9e196489882d50b0a0a2c0b3825704360a82157c9c5119a284c4bb8a6f14c610ac0a8849b1dbe1bb2069c4bd0d320b6c16c86c905b20abc17a80a50d32034c6d487828f6b314488d47839422232c53689c302a2058c50d8fd281a712f416d82d901a63fe46ec87130d0e18ec1748f2d129118ee4cf8f1912a5034e0a482d905b616b425e86990f6a034c31d878281a7034c3ffc5771c1518ee174863b12911ed616d82d9133e254c501828909063eec4ff87878a5a0e723c1c63b12da1bfe0a891ec8d932334509897714de19ce0a887868c7f025419f91ba8c7723ec79686851d4215ac66642af85b2135415785f70326134c31d89e5018a2ec41ec87b48c7704b4134c5c704d10d1e8528462855f04b42e380610176118c17c85a1068d09a623191b904de2b9a052c0a50c7617c42fb82af032613f4269818d17ba0b6456c82db04d21b2417c8a3104de417414b91991942090a134c12d05b617d42f590c1211e42441348115233232840098673048518ee05282af0d320b6c16c8da90be2063417a85f709fa12f47aa863b0c7e267c4a98eff142118fe31f89b1135e16b4312856f1ed518fe3c989651dfe291a31dc63b0c7e0b845d08da11bba076231fc63b0c7e27a445d81511b3518fe47f82e51172279c0a88da08c7718ec4e289c3116e252231dcd9b1c1a034c174815114dd155e16c88fc87c304b419142e38a6238e2157c0a509ee0b641578465025a0bd204fc07d092e0fac04f42af814a13dc8618323024505ae0e481d1005d048e27b846481a7404446682e91165029634c82db05b217dc2f888a7190a04346798adb0052008c07680ef014a35b44588057190a13f46d284d509a61e8c3ff89e505f22ecc06380dd1aa236846ca8d0704a205c401980a307c6368a052c8a705b6321408680ed004600a456d8cf305c61a6416c85f70be21e8c45884fd097a13542698bb30ffe0be406e80a50a5a30c406981b917aa154c2e38c67203a3832069cc85021a03b40148bd50b8e07c47178d231c4238ec6e280d31be1029616c82db0d32229c67987a30be217dc1718c85021a03b445884fd09a613544f282f902d600a456d80230ffe03745d980f10f9a10bc27382af014a048c1f089cf18da1bdc2ab85311a02397c7448e011ad2352c7488251006632722abc5eb0fce482c89f4123985a159a052c0c7089e17ac1d080a5042e1bfc2b385430fcd02960528d671ad215f46ab40a58246029448087830ce218ec31f840b070e155c74847839cb209446ff43e19bfa3a142ba8e80824705ac3c183e1024505ae0b6816b1b05048e6c58d451d1605ac1f681228f07048c6a28d150afa352a091c07d00aa00cc7d487831f0a362c72c8dff02460b9c7a848b19d6e3dd2453c2db02210b8e16c85f70be20b8c452c8db0da51f362178b588f070f8405142e38f9a1a642f885eb0bea17dc16c82db05c613543e980d70f0604446428ef7114e194438e88a51d3a06e452348a79e32229624e89b08f0f058c330865d1e16) (q (ReplayFast.packedGroup 6 0x1a9c35486870e2a0a8c3e385d0917b017c45e8d7308aa383245ec06100be22f2460d0e9117f14f405c80ab10a522f68858d808adb18942b68f00917711646c7483f907e360a45cceb90a9522de3368e64916b107456548b383ee45ca20ec4cb0a9e09b4890436d883a0db46a148af852e2bd2456d065125211b448f48ab8ae215f470148a99c023a242ba8e90914f3b0c12048a591fa3192451cfeb166d22360428eec90e70294124486b80f602046a7483b899620ea42dc15120a9215e05982f886bb0fc41ae48518b8e118c66f85990b4219d2427c5b113bd19d681f8674909b2b54439484380fa2e2a41fc83f08b2114c728483f9ca6115472e483b9d86091221fc43f107520f67b88c2c907710f4017483388aa3822415c17d09f9209e0f28206904b142410f854a8f9f2e8c3e7480b810e356a404c453023d06060c088568ffb032400147bf815a030421147b59fc22ca23d8c4c1097e2a8a3d7c5070a1221623c1cf05206a2b0a382c5a70e091d2674e8ea31ec51c0e022834c8df30af49004461886e1182374c5310dbb14fc71c46d980ea14fa364ce8b0ae637fa35cc2f51c151aae22a82268d4b3b9c08f469981ce108a347c44f202a2abc23a886a800b38ec6d58e2f1c4200146e2466d82422d02330ce671dde089a327d015110a2a842458afe8c7711442298d808c3f16542cf85228b030f6435c83d48aff087c28490be891b01c4103447d876624121f0cb5914820c2621a810c855f10d48f541d9843e14240df40a58c76076447182af014a076434c863b091a3c3418442af8c76076451e40a5891a0764052869905b217dc2f882af141229a44638a7302a206e452d88fb08561a1434586e90c8619144fb8167088a0e84045833307b6294a157c69905b229ac16c81d914f60abc2f881b905b22972157c0a505b212342f8857f08fa0f842df84c7055e3c3429e8f4e87c30764052869905b60b6450888cb02a20f8478f90b90dd915fe0ec82d90afe18ec5088151119515fe2f88be31196307c36e864f02c5123631d848c893f1204788448d85b607644cc43e1a1122a12184cb7d164107661f081d906120a2c052869911f61a143748fc90b02123430f8f2d1f7615fc2d791bf02a20b5424f821307422cb437c8b2a8c3f14d41f0448d91f6194438e848c8b03029446e81d9061223ec328871d07c2123624485350ba90f860ec8309014a1a6416d85f70bd60f842c088fb0d16192c30f86610d1e1a9439086f7085e22d43a3866d10521234404880a8cdb331437b8339068204043368aca8d4b23ec34386a7060a0b94468468f91f61a1c353868b0c86426c79a8b188cc30764184858111f61a2c32183e10d321a3c79a86608d1f07641f08fa711a519867d388fb0d0e1a9c84d8ae08b030f840ec82d91f4e293452e86f705b229521f0c1d90612029434c82d914e22374587815111f61a147e4915316510c260528a3507c20b641848a0a89ff1bdc565430983b213fc33083091ed61a9c2c08ca48cc315e43df85d489ff1234244866103b213fc18286a70d0e2f747c84661909e1bdc42844ff97ba13fc32ac9a1143113fe37b8a1c83b3029434c82db05b219540ec895d12a6256c27f89590cc212244aa86f712ad1986330830517421aac4a3864b101244b2330cbdd128e0b9c4b244ff88fe28bc27f41d9814a0b6c4c8869905b6262c32a868f014a1a6416d82d91e6a198432786430db21c0c35586a103b225ac35284c112ed1a96276848912d1076684d830506120b840ec84bd0d4907660ec912d12a11a962bd84ee8cab1a3c34c82db05b2195441d883f107a05440b186430d56426c421465585b6029434c86a512ba256c24686550dfa13fa32ac0a505b61a944ae848d0d32256c38a86550db2174c0a08c230b5e04644ac8c3112c11a9634780a50d320b6c16c86a512de262479a86430d56426c4c946a58d1e1a6416d82d90d4a25b48fb898e8d4b123479a86610c9e1c543818a230ba91a8623f8c1e8d1f0b6c45541d9930a0b940ec86fe8cdb411c0178509189d180e009912489ff2d1c4b243e1814a172c16d914883b32604260897e81a70ff41dd40a58c06034c05282e1051a36a434c82db09fe0f8414f86851f92446c5be81d887c326744c688ad02a23f4c34d864307c113fe30180d3014a1a646d482db0c3e19b435084ff0d1e12f408c84648d430b84457898f02a2446c34b86a71e9919b61708a1e8c3f0b84146861f053d0296052866d097a19ce19184648cdb28fc16d80d31b520b6405286030ce623f46ec856b0cd919ce5238f3f12c519b66568a948c07034c16d80a50d3236a430189af136216b433686731df60a82339c699014a0b6c0698da90c0623d44d8466d8e5e23d435046038c060b945be894b1146253c0a88f350b5a197475086e91f9217fc1688b450aa6160c1098997093e19661d0854c8c0727a445d8f0d12a1095e3d8879f0fc21d243fe82e104ad09a62e38463237209a417c45578106090a150c305200a3fe2052c2d9014a063415080a5025a171c59744ff85ca2df418286a70d4a197c7508f3107c3263479a88ac814b0f84052869905b60b642fb85f10c761bc430184ff097a155c41588d5090e23b22abc659111a21ec2ab88428cb319642438b211e1a267232cc9850ce62b82301c3e101a60b6c16c8699014a) (ReplayFast.packedGroup 6 0xa341678aa7086212c41768aab13f62a745438ab5076644e2176d161032a208a167c2e90b4e1bfc2608aab122a2ad415bc4b50bc63112146c1a312f6271c55c8f3f1499068e05e8109138e285c0d18ab905d2233c43382b7153a10bc146885122c2407c55384bd0dfd0a36174828c8347271c50b80bd02122ae443382e9056e3fe46ec8a9d0e2612f4543842f156a1a5c56188be817b2adc50b80bd157216b44e3897b1e3615ac79640bd956e02f41678a17157216b455c89c705d2068c3948efa859f2a4405e82cf08da02f4176916115390b3e50b8ab9184a1c4c0d1c697138e3f4c167814b04262a1c8fc8ab4817b2adc44680bd0a5a068c48a40bd911a02f454882ed090e065443340bd938e285c55c8c2505d202f245fc877223522f625b90d6911b285c32a82f5122a2d8c07d8d9710ef3e34553428d8ad63a9205ecaa7051a02f22aec55b0aba031232ac655136619548f189fe8cab195417089a11395208e3fd8822884b11cc212485988ea4812428cab71f0e2aaa41ed0d50cdd0b463fd82d0906715e47b542d1942e2adc5268a9d10ce3a7c411871d0cc60c1448a82e105a1208e55b8a9d0fda25ea40dc27b0502031240acd1917d63562406c0af1d89202e06889c0900302c406081988ffb125c3304549817215223fdcab710ce11ec54e47f3a2260d223f7c53f0fc7083410480df00ed1f862d381e709de147a3eec26724191f5e2ce8fb68f9f0824805820c8f971674295425985060962000c00110151f26000888c8f8f0004428443f800210fa33ac0010ce91f06000883c8f5f00043d74677800219da0b5c00102d51ef6000885884b7000412d47b980022ec23dbc0011ee11e860008c808f3f0004818479d80023e3a3cdc001170d1e560008fd88f2700048a747918002422a3c7c0012329096600082588f1b0004506478980022a023c3c00121e51e0600090368ef300048694775800242a23b8c00121251da600090468eb700047bb47578002418a39bc00118711cd60008bd08dfb00045d546b780022eca347c00117211a360008bb88c9f00044f2430180020c02192c0010649073600081cc818b0004062463380023aaa017c001005d13be0008e9a885302541234425897e3fea07ec0fd09510bb676b8aaa85a346f44e3429d8a02433a0d1c27f039e02ea05ec7130d2e3e3416840bb9dd2084205cc00105d902ae000907280c31a3c327405f867643aa00ed1d1021a1adc088401181da04d2005d0950269000687488bf00020074008805f0016043c6ef80b90156066c25a907480bf004400e80010219017612e87fc80430c7419a401f863a1a32000c42900ba0004005827f003e1d5c08487a0803f000400f800b04fe10a402e80210a5a200423f805f0e261b5c5b7875a80bf30942e785b10fe501760058195017a0004005805d04fe1d5a02ec8010042007c296805f08fe0174030842508c9018687285ad0b661e7a02ec0bd1a2d007e00f80218002002c13f8768803f000402e80210022007c2d481090852200403081a3069642643e040618016377c02e839d073621dc1e68316803f0004005806100ba004400f827f03aa0832000c0bb003a004408680bb0852000205dc0bb053a002c16b8ddf0b5213d214ec0b901560a74084819a853b02ec40a88010e6e14b42018c950e6a0a7427888010f9e12f4277429d8dfa1c543b885ce8347122423f87bc817702ec14e81a30c651dce25b90748347002c3048ddf096a2c6a05dc29d102a43a402e8397073a0ccc39a81a3017614b4400875708fe173c38986d7088d1cd62d58c990e691dc623f87d68e6f018402e820e8e6b16cc2d7853b0f350a763bc881521d20a74030805f00ba1e54160820f05be14b429d881b242a203214ec81521d216cc39a87130d0e0a2414e81c100c20174103473580ba1e1c2e84633801600740088195021d11162d091a08177002c030805d04fe02ea214c1950015095e1448c16835739946ea85131cad068e19e87c88003000402f87a11972119205ec109198902ee0e78206801743a402e86330016068c05d839708261cd205dc633001643a405d87e30e6d002e0d190e900c2017c05e800b03562b9c5ee87708357095c05e800b035643a43dc84290f223cfc3f9442980be017437b8bd508ca16ac35f8445073906ae87481090ee61dd2005c0bd04ae2b6400540bd817602f43f088bd15b21e3a05ec0bd02121de205ec2570b62017c87480610536345c21482c1017a1e040d590c48f03017c6ba8d7908a235ea05ec5b1089e02f405c805d0d7e13941ce8b4d088b14b47dd82890f1906ae3dc844500c218cc02e845508a634746df8e230d7e387c06881aa888b017c51588331ae510a63dc806100ba0b7c3e34257817623043ee88c102121e043dc8ad91db102ee87488c10f72017c05d82570346111421584290ff61fbc2668464888b0c1402e86a70dae1114199839708261f2a12bc06100be0b7c160879d05ce208a05dc8c51002110456c8ad30017017c00580bb08ca095a05dc7b90176095e3db87f2817712f426682570f261e22005c63321d21ee4030805f00ba02ec6b98e091b763464463852d01aa0e746ac86bf0016383a463c2a1143e1e7a05dc0bb01720bea462c4e7034522f63dc80bb01720ab417382fb1179230e7548d788c6704f431947c7860a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0233bc6771fd6104c4ae833d0a5a0e6c03a89668cef234c4b18feb159619dc4b3c33d0972188c5a68433086a47ac7c44677881a1d743118101086605ac3ae87bd03ce323c507867692cb35cc09f8d1892c73fac4ae84131595258600589d492bb172c8cf495b867a0f724acd2170f79204660f881115f1242e7c087b4914f0ca4387414d880a0902075c0eb0299082e453820a91e723cc485461f9f5a187a4abcaf1090e226a419c9bf106525561a083390ee1254e2e18951885e481a233c18908cd253e2d082930e1d252e0c4818508c921de43b82409293035c12249478b9602f2494cb19097e2c2248fc5ad0bfd056621f815913ad24062d98289188123fe05781eb20ed23d677f89f491db03b473648e781620a1246fc28100e2084246ed085021d236e04983d881f303e416248d98876223246ac4ef0899234e2978ad091a30bbc16048cd8eb60e62465c0af01861082463c0e5084123161788129058122362e390c890ef01241224875816203040cf445b88b6450c56b48679e1242420a0c1411691215633d85809067223c23f8874905312bc2fc47fb91e224843f6cfa712651ed63da8b0e8f8f336c1fd84aa8ebf316c16047258a12152a37ec1bd0a9912ae21884b11a7a03bc25546cb80220b1a33dc0ad2091189681581ef0c4919de29685248caf44a401746258b4e13bc3c8439f868201041cf461fa0ce2b8a135c26b241510b600c86fc80a7042c029442589720eac226833b0f790eae21987bc85ef0f548f283d8850f2a34236847b10f509ce0cb80c4834714b40968075032a06340d181e90582403c10741a38eba14b4139400b8016172c143853105ee231c29781a302210c16243883285ef14bc143875d05ee002c2e58531025a01d459a819514ee14b4182899522de041444687c6860b2df451c42878a6a002c2e382f70eba14b479b8287157207b42d68d39060a29342128a1712f630cc8aa8c850ed2431c08643058a5a002c14381ed1a720bdc29a8f3715721d741828c85065e25ec08187570fc50cbe5be8a16860b14d455c85ad22aa20ca168cf3b23d20b2e09787c6850f002c2e3875d0a5a07b48308fb71daa1b8428090cb1eb600bc5e5806f04ce0e6c028820a80a7040c017400b8a5e002c59a852f00162c0c46f82f700a6065444a847b050e0c1458942878a5e06542f284af050e41d44ca42878a5e2c0c44a847b0b6230cc51c42738c663c5a029c52f14ee014c58984c5167a28e20d1d1bd126d014e2e585310a5e2b4c5758b4d1de5002e2e2853505ee1d74029800b11ae2a7458481ed20c20b442d68a25084a22044c381a311f62b5c34582cb0c863cd4579400b8b62014c2e2853505ee172c3ae852d03da09cc0058ab9142e1fec619897b051e1094143832f154d0a1e2f291232175002e0f685c50eba14b4830842500160eac30f8287131610b44af4287850e11ec4458855085b05442164287850e0b7c3f6872514590a1e0f685b10b8a0b0c1438c348c3f16c44cd889b147e11ec61943ab8b8a239441488d908f6131419786250aa6187a005c75d0b8a07b483084250b620b2c17c800b05be0eac4c188110daa15ac3af43ab8756116e23d846d10e90eae60d87ed1441002e25785e503da171490982c32356268c473858d0016134425342f993362bc444d81a3147d09ce29a82d11572285c1398aa710ee10b2139c2f705a217140f6852d22462a1c292867b075609cc36542d18b8a07b4092875d0a5a418443380750b3a165c2c486770419014e29a8053153a299458482f9130e2df451240538a6a0bdc0298ab9119e2934168845b154e131459e8a1688b712bc22d42d18a6a172c168445b83da14b489185e50a6a17140928ad31522169c5a48aa5009e1dd469e442d8ad62e7a197c4c5085a0b0c16382df0232116a0a0c3390f79014e17b8141065e014c53e885d14d611ec182c4c52231014e0a082f7065e014c23d889b1116233442a405380a61c74331830505be232a197d06103da17143ae852d00ea04943ea820d02d60cbc0c98284865f1714469414183da171417b88d105f22b4c165898302822972165c4af0bca169c5a6866f01de4214280832e828321d4578847b1d3e4024462871b050e0b7c32b82cb0232050217cc1ed0b8a0a3c16388cb030a0be41398ed491a341840f685c50eba14b403a820d11a204943ab8ca091a7099413391f4824b0a5c09248d18bca169c21881010ced1c962628724919b13142bc8ca6919717148bf48c78dee3bca462cf270e3a198c75286b58ae60c0a17bc6b505ee2afa35ac2f70a6a2ad446282f703da14b47db8ed52356029c35a48c585ee14d455a81ed0b8a0bdc3ae852d20c210945928a3b118a265c44b828b234e2ce2212c28f084a03b416348c580ea3fc43ea48c19552428a45fc5770ad6400a446c1e50396083217bc5cb05ee230429848678a5a3eda212c75721f10bde17b88bf0b96230421242f78a5a219c44682f690cf14b445f91bd0a5e22344338aea918314b444648bf8a5a14bc591888d83da140481544259de612e437b91ef0a5e2c4c2128b02839b0b6c14781cd0555219e7d3899490a31edc7e8482388721e7a37fc5790ad63ffa176c2e921a213040a88f38859f05ec7a1819a851b2a6426084c51535068e2438c32817b2adc50b89c715720ba40d180bd119e) (ReplayFast.packedGroup 6 0x229c015831b0a0e460c78a8a43068a211c66588711dc246b41ef82b111520a3452386270cca0e9471542b194560ac44e68a4b1a0e350467e8d151a063524065824f1085292e1b78e20939b37fc6a28d8b1cea3694743824f139a210a523cd25139a40f2521c00d122929067108eaf1a4528e64a38a8a945f46a42a54a2b851a38da511c26d044528865068eb92352141c0d94a1f870602f2506c54b0a9a022405c48a3809e2372434c04f06951ab627a86ac8b9b3be41488a088563343c6eb836f1bb508967078d7b0562371a105c2d70416173443482250bb2228c50f8a0c8b9b0654112820b08d628842e685d88417082c112c2ff05360892510c8a31c71089650d8224943f080c71c401980560064087462f815e02fc0cd41c78c5e071a50dc5cb085214fa50cc5030a4a40041984a138b8a0b0a4ffc7950a551b2e14785c505860bc414785c50d951ec616b85a913fd0a361468a990f622ac2508cf530019283e107920106312836020870093f7181c16b8195020a106c7a98f13016e0fd42c9858f0b22229c4fd83309413480c18c4a03874e0c622e6c20323fd0e1e167831886f339a46c3436d8b9a0db41c383791a3522460858076910b2244245847111092246448847915fd258e16b873921d60cec08180ab92c602aa454c8a91a420dac68e48a986e639f20a9c1a71f6a054a1cfc39f11512806281850500a527fe4c485c52109279e4f38e1893f70f345ae43bf81863f12112c99714f20efc11249f78556013476749e98b86253c23182ab0876290a1dfcd11166d089653c83bf044a2cdc0848be1032a11ae2358a9f152611a4556446b93d23c3c2358afc93d33b245724225966e08942ec49e79a460da4710422585ae3c542ca810523fe181c09e819116c608040fb82030396025c6f883191b8a348c6ae86af044a37921dfca79077e2cda4bfceeb1ea50efe303897f03720efc4f2c7610b820a3c87c86071fea0bc40fb86ca8b9b38cc69083811c2d0efe303897f037204dc16b89f10b9a225c1df8b0492ff181c765893905ae09fc0e7897f0e0127864158a7e939f273c52e49df891e11dc44049d780ea104c1cb49cf88da29924cfc33d133d1e465c187a10f21272e2418c1a92d725ac4f849c59f8627524b5c5b305f225aa4e1c47f09e1270621790ea93732bc42368b08936b3c644b849b38ade41c24d8c595129d26be20282069343098c0f8499f88262d642f889e10942483a3c3c0c30f0d267629d8fb68b7716c42dd4141982605023b9c5e30ee50ebe25983ae90d701f4435499380b63222367c02b0d9d263e2598adc931b033c8ed4989851e3cea4c2c3ff204d1e1e05b878686a300e41a848ab806e477a12ec4b32275000e12e80029107013c38047c789ca1b4a214c93908521f1c159c1cf04fe0acc7618149040d1f1e214893905b62b2c5ff81cf01262d8c2cf85950b4204248de8883115626144c48f5d0f8d26262d685b313e9261622e846309aa134c67289850189220e49c91bd109e10a408282db15962ffc45381091312220c3e3c2f90f8d262629d8075066e0e6a4c2c1eb04f6081a049c0931ced260600c8095009e3e224b7d0b106611b7e72a8d3306d2392a214c939039e10a429d896f04fe1b7c4bfc04700824704103497584fe042c36f496f92722b2c4b7897492ef170c2cf852a92eb073c16d8b6305221c0404a89738492091c13d822a8f8f1f1c2e7496f92722b2c4b9896e8dbf073c1598ec30dbd25ce2178bff16c6017c4b1496f927246f417c884f12d717443e3c7110e3a3a8433192210ade23f42ff8b388dbf2d8c0e78207007e01dc36f80af22550ef625583bd0182045c3e3442992d624e45658bff039e0b6c214496d809e0d32214cb6308520064380442985b616a47de84290ee125ae49c8acb17fe2d8c08585a100be1dc24b4c5c3085e1c3a4b3c67716b121ee241848f10f5215e05a88568eaf0a3c2e281ed058e16a409790590ead258e1488052915714ec2e190191e2d229e3b889628e730b5c2d084350d9310cc05546778672014a22dc27f04210e7e45586c884c3079c104820d037e0984039828485f30be400589f0860b41a483542f985f20c147f584ff157e0e7c29685770cee1ce21cfc52d1fd6229c182c2f9157e0c1422d839f1065116e1828aed164a28bc5114305957e116c2d9852d15da225c182867714f1258e3c080290155082e16b8939039e09fc10548a79596104c19e83948f83170c903470396922d342188fa109560ce41de467792720b5c2d481cf04fe2d8c7de82408b9b1c14565445b9fd62b2c209845a873f0be47f5839f08b701d43ae852d159624e45b18291020a3e8c3c0439f9fd60e7c17c43e184fe073c8e7439f8b521d742968acb12720b6c0e78b630b42167c14882931f7a04140178247066e0d3c19842f9932e1f047f582f90a5a19dc1cf83e1067a2b2a17ccabf114e002c4b187c10cee3fac3ae852d0b9a116c1ca839d0b861c0c19b804500e61b84017843b1ec212f426984d5018a07ac29285531f220be4819868492c714b47f586771e2d234e576846d1609229e60d8aec8e0701b41ce85c3114e1c0a3e0cfeb12ba2b2c37b8b250aee15ac3e046778cee24e23e0cb3920062c12093c5c3024d1ce62bc8b2514f22c142398738824f1d7429690570dc20cdc19f802f024e)) (q (ReplayFast.packedGroup 6 0x2a405b91a507ad204e2ce888d01710b462f791af0eda082c16847b18ce6019414791c5107212e4627810312721e7e3b680b88eaf19cc87c806510261d5a2e6c2d70b9919ce47f87510f3e20e403282d70f620aac02685310a7e253c45389251096030c1d78ee30ce5249616b87b1055614c429f894f16c60a0c02682d71249253e5478e388f63019416b85a10b2a0a4c3878105114e0ebc29f894f109602fc06187b0929f019414985950b421c3c08282d7110a073c14189259226025c49c49138a7e287a3d8c4e10ce51e7e03287b10396074c2e185a9054e1edc3cf80ff240d1ec603285c31df216843d848ff90721d444b1483980ca2f8441c88ff0a7e20e48de841b0706245247fc2d721f20a3c03281ed0eae37a47dc89f70a9210a440c483990722f8403248399072106c29f83831471224677c820d052207c241cc8390ea2019450087e70b8604244a7488580ca3be42d085950f6120e620d834513b11ec619184628ee318bc0f842d1851e16a4168437b8b861e84295437993ca359a12ad0991cd209541bc409d8ee202741b4837b1c9d1dc67228d2b06de390a365c5e30a0221422eccc6d10e115262f185010fcd116e4898925090a20e2216c02b069501261e080091ede3d14024436d837e0004295409d9a5a0d8c697406580ca042404e80dd112102764428065013a176422d836d009e10b408190f91df208443a882910ee202f4855827d05060cec2a4442d86da221403281cb085a180c3b989cc885b027416b806506da072c3d886cb041e116c442810900a6141c216884711fe1f0e5d7854e885b141c01585e305ae16a4147842d0f360afc18c86091dd621c23d8c089064e014a365c5d900ca221404e836d04fa0a0c36587510396013c029833b005602f41168549870644742a446cb84fa07cc0e5836d009e2214365806486db02742ec888500ca1ec487c8ef9042208343a885a1052202f413e828300a607c44fd83b50762107c1b647b1813a22142f1806502120b5c2d481d3039625d410787b1108e0a3c3e18103011202e439c85a3057e05542264847941e212c304862e8f87211c04180a9016e272420f836d0f85211e081873900a602e419847b1813a25d40e5888508b601943ea87510e72014c4fd83b507621ec442349fb8a020cc24bac88512ea01940e581d30112014c1da809d07620a0c20f836d0212176413e89fb005622d24fdc9e7017925d613e81f30396074c44280650d961d4439c80530a0e0cc2365c1090d96040c45ac22d1441116e0e7845a8bb3176404ec8850bc601942d4809d009e27ec8db8975020643e477c87510b42165414889630eea14fc45a827f120a282628d820692eb0274032888513f604244ba87510396014c19387390a7e178c2d482a70a2e24124fdc2d7013a019444285e308962d724f2c38506de3592416c8a914810276032809d105a43e477c87510b4202f44b18b5908360032416c09d00ca04240e789750ea21ce44b18b590836290a04ed1ff00ca0b5c44290ff1fe6181c08481cf03a6072c0fb89e509ba0274277813716922d64789862f1dd63b842b38a11051a20b41588d2493cb04244f249e783da1b2a4ecc00d017925d629f81f70d9522164ba893880c32214030497580ca04244ba49cd88960cec3b68052910b405444249c989720f6a032cee900c9204610281f919f10e962038ab313b2173c7a0871315d21b5c40842e395ee2cea105c0890762229a04bc423016e0fe45e288a680cb019404b82d704160b8c87c91e904220e9429f42e3812e074c0e782e304ee24523d8c41b032e107a158c29d056204fc6ba8d4d00ba35fa158cd5d1c42017471d429d9b8a04fc6b7427784ee279a105c065012e082c16b82b11df2084410385950e02146c0238f2105390ac604b81d3039e0b8c158891485c70d2c015810e8563003404b820b0a02178c3d88ff310c20ac43b9834513ce28e2158c09712fd019604b820b05ae09f415890f923d2220c77c85950b3e01940f8820d23fe14fa032c75104fa0a0c7f98861017a426400681fb00ca27fc3b9911c8563025c17188610dd20b8c1588751040207cc13e8283041627240c7855d0a49272650f80658f7e01943ce89049187230c28885131c4d230e6df850f1b95211e1b6891485c708042ec42b1840207cc04b87610d9621841714097820a025c87c87511df21dc4148820b05ae0ac41088207074a06440c589c90a7d0e963038ff314110ac61058105012e3be42cf8293052209fc85583a521f21d443b88847017a0654158800c908f025c8ff43a58eea153a04bc1cb020a082c16b8097074a065410788471d66230c3a881910316229c01589c9109610141388a0c939315740f58905076a0312461c2d70396211c3ea82e2908f181c3b08ff3141d0e9604b810504160b5c0f983a5032a0c3c75982a718b6211c4618751114e0ac41c189471391211e50982e28a93107c1fc879d016e15221d2c1cf074a2452421c0d120790e96105819505ae041404b87610ea2229c1c182b1883601945e24097839e041410582d703ee025c29f82b10322062c1538c5b1f721d44453855d178a0d14521431b8c2a153a158c2d7032a025c29f81050416106c3df876b0322229c2ae8bc4812f0b5c100819503ee073c082813d0416181c4fd8ff31e56064418c8751012e) (ReplayFast.packedGroup 6 0x17e23a8c91b0e7312dc5c947078bca20a2364c55f0c0725ac4dd866d1c2502ae0a384690b5212d40558b63039e16842cd829100a6113402f8565017a20044e982490e0e0bd447e86028acb18148fe40ab88d212d40a382f50206042c2b2844d01560d24363832b064e00243d182230d92153c5c9896b05ea02f444f89bb1c1a11e458546c98646140c6d489531162244a301c8a90b9b3964698836f1ca115962d086c881570cec05545039fb612aa270c9f7136204da24fc0c311cd11a60a3819c87c316fc90343c3817e02b4142432d850a457a18dc551040d0b5e463850285670ee4255414d906a241c49089311266127c4504147829a06540a341df875e12cc0ef802e854f19b471f414d828e0534159814d127108b629d918a836714bc59a414d828e0b5c0a680ff0e3e072c0328761021204140d9822d005e021c05a875d063638e429d82a686371f443ef880708d21fc2116c1b305ae053438f81cb237a01940a38075045a0c6c2a886150aca083a18dc14d0a0e46f41d8891a845b141c830827d045a28ba153c3a7230106ce0a382d7029a03fc38f81cb051e46f42f1810500ca16a48e191d50c2a06cc270414d828e041416b8751114e141c016806500ea05340e782a7065a0c6430a83bf0762231c18d8327072d0cb603a832c854f05342e682a7039e051c08282d70ea2229c2f1806500ea16a430383c3064e318c39985c8865b141c13e828303e6080411683e10a9e0c9c1968603073117361538147020a0b5c3a888a70056178c2d48823039e051c08282d70ea2229c283802d00ca01d41e1820b064e17341cb43e1805600b413e88b4829b01940a3807505ae1ce413f83e1029a081a39cc7511df216542d08147020a0b5c4538507005a178c03280750b521074105832707360e5c29d85cd919619ca0a3c5cd039e24e40a385cd039e1dcc48d46758c660e722e6c1470c120b5c03285a91df21c7c2d0859b0b2a167c1488c0512ce237403785cd04fe19d22e6c2d70e3e01948e685cc8ceb0b5c38f8147180a01942d48ef90b3e168414889670b2a166c46e806f04fa42ac45183a3028e019429d83990826246a317c59f0b2a437a2b2c1f70ebd140e1ca8203072d13861d3843ba30219d20d9c99d03da14ec29285030a0206cc2b243a78a0e28340d98566828f0e9c0e781470e72072c16b82a713ee262407780f30876138430a82ef00ca1d8442689e70c5e1d9c163879b8b220e8a3b3c3a703ee38e2270c0650ec221344f383a7039e430416081f703e615440f4815509c628bc8d484a71c72002c27047618a7a1d8239cc14708760e9c15380650b521e6c19e86230b2616642ce88c103ee40ba270c2e30cda3a3a1d8c3b10a9d10ee0a383a7054e0b5c27089f705ae262421d8dee8c5f002c49d44e1874e073c03286f71235137624388928787141c265854f04da1f0a1c3cf47094d051e0a383a703a60b5c2708739021e1d9c39c84dd028e0e1c77583a7039e18bc5d783c2870f0b5c303838689bb0e9c0e98739021e13840a382d709ba1d9e1c385ef09c6435226ec73909c201943b3884d09b613741718e3689bb10a439c83a700ca1d9c0e784dd0eaf140410d87c28e73051c3a883a70396019416b873900a60ce422685ef070d13861d381d303961d4416b8147070e17bc3ab8065039e0a9c4fb89e909c21e6c4c789388f370e9c0e7891a89c3043c01583870bde3bac3da884700e613847af80bf175e246c3cd808f0f611e6e2c0879b20951ed608785ef0f6a138627084648f6b00ac05f80ad1e962ebc48d87b1071a337c2328581145e2eb23d8cf890f37337c51743c38ace0f0a3abc06500a60ce4390465988420e721e6c98f12350f0e49c86590785051e1d387510eae072c0e980531eca08040ff80650b520e6c1ce834d078a0f340a383168ee31ed47c089288eaf0e9c10081ff03a60194015810f0e9b0ce41cd460380561e842928a1912de0fe41d88420874f019477c860305ae43e43a883a700de16841c387010bde25542264673844628ba301cef9074e09fc2cf8291102209f411183a2874f019477c90f905220e9c10882070a761dc2290ca0d12710e9e1d3806505ae1484441839a8a4343e413e88911df20a442cf85a10ea2019402989550732462c198872707f20ec45e344dd87420f0e4988933127a2484519893a874f09fc77c829104fa088c032853b0b3e0e8e517893885fb406c2e840659dd20192168c26f18ea119c17e406585ae0e9c2cd82ab039e0b5c1688609074e166c1558f831406051c1d382d70b360aac03282d11b52178c2cb858f04fa080480083a30a4214c21d3c3a700ca171c16883c309ba0b5c0ca8bd511b2262226ec2d70c120c640328197032a43e42e3828f1b5216a409789f7057a10bc3e681b10f36180c3b99077143620621e1c065074e171c1688609061e3fd21d3c885039e0b441d384dd110a013416b8609064601946d481cb0f6e30b429f8a0e874f137413e82d1032e0194191818f23a60312168c16105a1051e00483c3074e07cc0a342d180ca2f8433991bd05a11b963b586ca85a31d5c33980650b8e0a3c8e290f910720b5c2d481cb0f621b941688867131204b44098083810602243a648138b8e1edc23142d180ca171c14782d70b52471437290f903960b442fc8f8311fe204c33a48ff8112))) (q (q (ReplayFast.packedGroup 6 0x21d47a94701865a19cc2a590ad06350cde19b854a88d711ac04b82db127118ee7ca83da88d71c5c04b85f70b9a1db40a382db033a03fc08280b90e02025c2e6846b028e17dc16d819d020a03fc31d876d0172081c8568ec08e2f051c084819c8e1f42b432c46e59ebe299c1ee463b880a17dc3cf8a0d04e228ba235c147012e17c4908863b0dca0bd4759846a8e033d7c0388701045221a2380c5f721f60f72372c147012e0bd416d810900c2217c706463b828e025c2f89211054a17dc2e682f505b617ac30588fd0ea2170c2d491e7028e18ec08286e520be079c32c82071ebe01c41ee83db0f7e1e7232cc717050a039c1ee463b951e3832305c2a50a92182a1d3c3a70171184685682068c1725ac15285eb0fce042c08188210f4117e606180b1145e0a140da82068b9b025c16d891a8b2b025c16d87d08acb1c348128208865b082c386832d04e2081a27ac2f508d512ee302921088d723f470643cb8a22143c6e643b98a723d221d8c0e108410e96283822984520ec21a3c03510150b8651b8a7505c227b2149c871018619ca148c7270731082e05780b10acd073e3ee856711ce212a0e1ca29136e0ba44448a04815745648ab915a812f02ac14981cf02122d8c1488595028e0bd40828097198215940e180930e02082c1a3855f11fa17e40a38b6311fa16542d082f507720e940a2846308d50e9623585950b420e921dcc1470292067c3df85cc874b11742318eb511510d1e7f78096841702ac082829303862d8c0e780970aca051c2cf820b1fde21d4438422d8c76383a0e1c293039e2d8c2ca80970aca330456580ab020a0a4c0e780a116c616542cf8109012e2ffc4538fef080a051c17a8345083623f425681c309960ee41da822d11d61d9a116c2070502003439a822d09b60a346d98e531c92398c00f8dd0845b04ac1a341c38b3e16842a28330812f025c0a3896b166d025e05581050526073c04b8b630b3608b445e918f114e0a441d283cb01560a4c0e7809716c6166c11688bd020a463c4538bc50126070a19bca09042108b6055822d00ea051c14981cf020a028447e8337080a081c8bd8361027a0bd440a433781560a4c5b1822d012e01d42cd85a90a7613d41ce422d828e08b44b58acc845b051c0558293039e042405e88fd068a025c5b1829105ea04145ff88a707960cdc05e88fd068a0bd4140822d120a0ed4408841f01390f2e29f814908390cde12488eb1bc60272116c281038706342ae40a1a2fa090204bc0ab020a0a4c25d8bff114e2d8c148859f0b3616840e7814705ea04f414d860b21ae025c1b08075066e0e944b580a1137608b43368db51c9a34d401e81c2874b0cdc2cf85a104160cc204bc29316c6166c25d81470c16435c055810517fe229c1488701039e042417a88fd012e25ac1d283cb07a625ca1e5c2910b3e16840e780a10796177e29f8531116d0f2e2cf85a1039e427c4bb8331079647021d2ceb309b60b8c72e40a19d32091c1e58330812f051c0558293039e042408284bb017a23f45b1859b0c16435c5ff88a705221c04049859f0b2a168417a820b178a025c2a9833107a609240508b770a7e14c422e8e611cb63acc1d240a1817a23f42ca85a105ea157440885cd01423aca0e1c06b0c5218440e18bbd035237542028dea89772b2c055810505262ffc45381cf02122d8c2cf859b0b42051c30590d709760ee426585df0cb221c406083ff022e102232cc0750996156c29d88df0cb1177e5b1859f0b36051c30590d709760ee42d0834506610a4e0558293123624e4155c109020a082c3ac82ab114e072c28384e084c714ec03a91cf04c60832149c293127111a603a853d0bbe1c3c42980e50739107610889a104190a4e14980ab08d2246c041c0830557178c15581050b4216542cf841c88d311a40a3853d0bbe12b42ca85910556072c406867288d3051c3a8891b015611a40e981cb0416138428385010f0203fc1d3c087016a0e9a3e8c14710bd1c060ef83af00461e02041c5e303a6072c2d4820b09c2167c2c8850723ce020c3c044e18a9e288c26544698556167c2ca859b0b4202ac0828469123610744a14469828e25ac48d841d8b52082c20e4293821202ae0558469052613840e788830e02011c8dd886f01560a4c27081cf0e0201bc5b1814705ea26c409b88fd0fbd138641a82930fa2051c17a84690156138442f87df04060bd43f841b383662cea3f8c91b08261ffc70847df92ca38323e8c2930156220c380804708d21f0e8dd891a8f6f1e8c75f8207042214ec0f847b1909a3832387c0bf0786212a2ccc82f1c190a4e055870f0396074c23487b10166051c2cc829300e606623d8c4ef12cd0a4e14987b08b3311a4055870f03a6072c0a382030b311ed62ce918109dd16662d48599052619da2cccb590b3213bc05986ad072d1ec63a680528ee7017c48d475192d6250a387c0ab028e0aac08185a10b2a0a443a88469096a259c05980b71826463c38786d28ecf0814124475181560aac2d086231235098e131828481573ba4055470f8e1e13922fccabb1c2513ee29a8898815702ac0a38293816602a40cc40ab828e0bd423480ab09f62d8c0e785a10b2a0a4c2b288fd1c1a1c3c43044fb81560064234886909f61814789858f0ea113ee0a380ab00320bd423485a913b2200427c84fb209a) (ReplayFast.packedGroup 6 0x79419e87ee83c7006438f85f70bd601c4081810b05560a3c2e581470b92460411481e30442079489e81bf0b2611342ec80c114621a42110c10b020617248c0831b0cee0a4a0f1c5cb003201c408581030e3e17248c082290bee17c4234814705560a3c2188d3d0566140c0f181e5141a088411183048567304c159805285570424038c019051e051c2a68070829b0a3c1618147201e1662087c3c3215e403c8d581be80e324e42d4801908d201c4418828f0bc6043c0e581d3087623642e4410f828e006423480711062172c38f85f70556053446c810f1236013c02082db0a7e16540f4820c85570f34038c5e300320a3c0a385a9020a01c40e580ff0556470c21d885701710aae03882a908d20aac30f40718032041423485cb028e03fc1d385c90bf219cc0f2861f0b6214fc106820900e20cda2fcc1e9215a081c36c82088b6301d40c9907e85570aac48d4599858e339410344298b8a07b421485e30a02042489e45958dca19641084263a0da1502114c71f0bd60424085828f0452014c0f2913d0fde164c311422388622d6411182628acb10c412ec3b304b915362e281ed1f7210a416181850a02215c3668a310aba152a28bc5b1161113861ff887088d73ebc1ea446980320a3c0a385a908d217140f68a131f7210a40c285e30a02168c42b86cd0aba1f2a1d3c5e3020a0a3c2d48de903ca10ec07f83a688d3006400581470baa1c44750890d120e24f45dd8936874b14bc4f742e185c2269c49a43818a023e6a1bcc33d21f90b6e027804723750a96280854b0aa2148a0f5c53f04a902761bc8cfc812f1b7c04b8d2b06ea390a04bc38106ce34b200cc0970552051c04b82db03d6027400c807508d21d441d282a5009e03fc30585c90bf221c40f1854b0aa20884131cebf040d09860bc86e683d7051c04b85f124220b6c3a8809703d6074c04e8019021214ec1d282db0eae0c9c1a683c51e2d07ae04e81470032025c16d8263239e039c90f4019812e0aa404e8019028e025c2f885f7074a11ac11182db0c21006600c8147013a11ac90c82f50d92025c15483a5013a0d0419e8019028e025c2f885f708d6088c90c82db0bd616a41528103089217242ca860a8033051c04b85f10bee02741d2846b04460b6c00c82a92432145c29d820d042207ac1e186748033025c1548018844701cc04785408033025c2358261013a0e94280876b0a760b6c2f581470b520a94027801923d2043c1a680f309c20eb43d182230a96147410483c30f9d098604e9219074a025c16d81470672153428b89550cee1414130454d86721dac28089550cee09860e5826088d7027404b85f108d615340a3809705ea0b6c42f85988a9b0e9404e809705b60cf448d42618a76051c1308052874b0e9404e80970be211ae29e8eca874b15341d2855f028e0bd430143a5812e0b6c04e83a508d6246c11f91ba88d70e9404e809705b61594235454190560662235c097054a15341d2809d05b6051c2a0861101fe041430580250a1217e4438846b072e152c0c682210c6518468f487b68a83025c152854d074a0b6c2fb81470216040c5ac8b490c16167421985f910e211ac2a083ba8a9b025c16d809d074a15342b2cf5f0f850e960a382f5074a1b240a3809d012e0bd416d871710be159438080750f61173608b83868acb1c5c3808ce519be025c04e87010e2e01d48f48073028e0b6c1d282a90bee18442b285cc8e03051c04b82db0e2e217c17a8701020a1662380c09705520a941d2809d05b617dc0a3819d01fe182c28485f910e211ac50685410aa2081c5e383968c233d7c48d839307b9182e1d387008b9b0cdc2a585510411172628483a68a9b1ccc04e43a5812e0b6c1d2893889eb19ec07e43a5812e0aa4152809d0a760b6c2fb85eb028e16a43b5850104c20c6c1cd807500de214442684f4866f42b4142431b8216235204ec097013a0b6c48a409d813a0aa404b41cf8eea3b7204ec1cf066e027404b82db12720b6c1d282db0be2051c0848ee91e2616443d18a2f1d820c6a196c353037b11e4710409d812e0b6c49c81cf066e051c04b82db0bee17c41528ee910be0bd404e85c9065a15342a8907d03790cb619683f90a1221c22e4c2f510be027423583f50b92164478945c98a9615042a8841f01ce081a2a0c54b0aa21c3c103446b8a82078c19641cf866e051c17a846b039e1b220f1ccf72352078c0df41cf839e025c16d83a5868a0e9443441cf866e14fc0e745958b4617e42e491610bb1073e19b809705b6051c08581091dd21f8c20e81cf080a1c92235c337028e14fc29882f511fa392c72a83651cbd0cde0a3833712d611ac25d809705b6250a28bc96b10410cde04b82a90a2e051c04b85010ed60b6c2fb85cd045221a419b80ff020a00bc82f81e70cb23ba410343378a021b942ca81eb0aa2196419b45958dca18443c04517812e17c42f585f705b611ac15282a9028e12ec30585a90212042c3b3905f03ce145c17a87a10b2a1f4228bc10b021214040a385a90f02112428b890519920eb41e28215241d1f463638e068f43025c08482a9021616a42f582db054a1d9c0f3905f028e17dc199891b0f03196437282068ecf14043b584ef0a2e152c2a88223215602bc83d45178a3a145c3f1446b812e0aa42354507a16a2152149c349222a1dd428382928e4f)) (q (ReplayFast.packedGroup 6 0x5543b082ff0aba3e0c12d80c102ee05f42a68adb044215447f1868105c64634305425b82aa07942ae821103d23bac327819b01ca256c3b081f704f10186774825b061e01840f6820718b6176c7dc427989ba2b320f0c5751c65018612d80611e56065c18781e10a7e41da0f0cee903ca096c030830d061e182479586e90a7e218410884b503c20744382870084b701840c7825b0b8a07b490990830269096e7748061031e3cac12d86e90a7e14c44308c7f096a0c5a12dc609142a096c1608207026a09ae014801503a9096e0f281e18a7e157410841039b7e0fbc6e340619e56040c03082f12269018603087070dd1040e795806102061ba20c0c00b1d4d040e63b85c503da1b6438382ef03c23794135822b1182040c2d081810a8a261412d84090519078638382f103da371417f82ad03c23f3c3418ceb0336035c6f882791ab91a066928df3019e37cc6f386811b591b565938b331676078c5838b730da913962728b3a8f430b64187894910ed1a262608689183d1e7e7fb84731f9506ee5a681410862005c0d881ba8f0317942598f7c8eeb05ac12146fd8b8e1bf22fcc3f910e103e607c85a289cb2c9c583889916660aa45b3903887af104c25b920f07ae20ac2fc84e48ce7088446886728ee712cc1d98d3c89d7130c2758b6719ad1d9e2aa8b388eaf242c4728a3f16522c645a88b088dbf171436f470f8b420a5c894810c8c7718ec20d46fd852e431a1cac0b1075a0e5437e454d89c61532235c29508d50ed613f893a86630ed419c83308de3006437845f981620eb420785808a4716742d088c0852301d400c85c503da1c3c3a685f90a762314141827d0a461b8476a910505211d4620385988e4b082c386457f89621c92291c5010a4506ee0dd80a088d707242bf4183897211ac4e44001958633248d890870cf6060c000474d8a761f52392c431070d138656183b309c1157602681d48a4717140f6853b0aba148a36fcfb901da428a269c193031a1b7c0f480c509a63d9a38fc29523ad1c5e1d98f05081a21c42ce90871586060c85a4415882a0e5a010d16500411c3e2e281ed024a41840b585f88e1344fc2a7855b21491c1e0f685c52426420c8ce470189de1732372c013004e0d2c86646df80ea1b7c847900f040d1b7e2e38019024a32822abc0870aad1b66014829503ca428a184c3090c451b362778958855f006419e86232376275c15746c58a021b12364c5010a761b162ae8f9a89c31384265469fa0263c9233ac3bd1ab9145669383bd1abd0d7e1af9022835f06bc10343af9caa14546e943ab89720eac4ac421b8a0212cc33a83b3075e086c48291b1043e00bc0ac855d0eb6236a250c14b210d0f5e209833d241e2d642508f8307ad1a4616c86091d5a2d6233bc07504fe0b6412091cf135d19d604a833f17f5115e89784570fe919c602686c5021919662d3842f0e9a04042e181b1020e00ba26ec01912fa2b3c3058a550cb2274400584dc8cb31bfc6aa46399aaa27aa308c6391321182e308852d0c150e9600583a48c733c644f54611959e006426e897c8c17246c16c827f1f3d17e60f685f88c0700644be45f980ea44da2ecc99b132a261c420847b1ead1736894844d222a04320acc01502b116ee22785ba80bf10cc02f451f80321f820b7c0190a3d027e0b7809e82b302cc0ac401d808e00722d8c1f7238116662db8cb28b2b12c441e454d82ee336a26ecff90e261a1c47d8a1c856f169c15b44578aa6115a246cbdd0de1120621884b10b9911d62179129111a0432234cec3214e0b0a146c4db1c6e38847178d2306de0a3221dc27f1f6510a61c684fc879b0fe41ff8b1c81fb0ecc66484b310e20ffc06080fc838b00e469181c50c7219c21ded1790e110ec60e1865506a623ca1d3c5f704910e561fc8580829f053c6f8435f88fe137218dc87b152e121c43642b38c121c1a155c4af094d0aa623a8fec852702b482240ff8d3e03fa0a3c75b07b9042e49d893308fe2482082c5a3037e13ba081c5010a5503fe0d887ac81733e745774083872a0e6c1fa83b080a7104c8f0401980323fbc0294019810600648de89388107014c00c85c1198202e418d8293003246f402985c10206041404180ff0bee0aa43cf8221028d040e2e082ab230e2dfc0fb82b2817300640299109052612e418d80530032170414785a90eda040c085810901710c6e00c908100a700648de8053127505360fa814d00ed0ace2f8871e855700641478147058e0aa44fb4293803246f448d40b981720a4a131c4b504c6483a149c5e3227a168c0f287b4844726ac59d422183ca07a433941e3960e2bbc5b78b2683a72bbc2408b2680a7014c8de80188397072c836910f0a81072e1af80c10da5053636682c2828f0a3c1638f6d0299043e7bd8b11094d01c624680c480a700641478071085224e400c807100a6040c085828f0bc6172462740539272043c0e981cb028e0aac00c80710206014c0598857230204d486040538f6a1dcc029410f88d2051c155801900e2172c147871f0216040c2f885f703c608840878223016602dc27286d30609043e0f2810f21461fbc10382090b2608a61c8844c8447172c00c846900e20aac08581030e3e17dc0f182210be2051c18d86770a7e40543f78ee903d208441e1828520da1b4a110c431169234f41938775077a) (ReplayFast.packedGroup 6 0x27c056821880af014c26d805682b7027c056815b04330fd4210415b82b60e3c685809f015a36fc6e28dc10432371c1fb84208433014c228813523a2354a0adc41b013f027c6df413586e60232099c11f1b25027e6e28053013e0f3c19e8449078a354c6e081331dd2050c6858d6f06e61154046c08d00cd04ce6e28053015a023c6858373033605dc0be817910da336c6e3845f10f9027e6e280531b7a43ac5a4842f043246b462d8dc71b2635bc22986a51919015e8468dc680a702b409e80571b8604d46858dc5053a05e462d83230b8e014c04f81a11e562a3c21787871ea5027e09a8d0b053a316c02980ad027a05e4076819900ca1612029c1351a160a74076817902b60f4c6dc81351a160a740bc80571b8608ec20880ad06ba1a3c6db824d09ee371c2738c5b089e0c8c0998d530192015409e8c011806364c5aa809f1b821b3c029435d80ae370c1ae823a87cf05e40cd43d3826a342c14e8179027a02b411d87a500ae370c1aec4f7026a342c14e8c5b1cd60c8a11dc1351a160a740bc813d015a066a09ac0571b8604f4047813509f2010400c8138826b015c6e1813d14ce010409a413982220434079844c826b006477581110612231a099c0571b8604f405681331a1604e40cd829d23a2104c09a41398266342c02a80571b8631246de813d180605a40bb817d02f6364c6e38dbb00fa08ec8e88db9078e033c1288dc1063e0fac2008b94826704f409c405780ae04f40998139807e006400e4135808e1c2c0328ef68267015c7c1804723a2342c099813d015a04d40bc870b1da21a440cd413380ae02b46008c03027a47447c183d30fa605e414e40578266015c09ac29d1a15015e02b817d1b8e05dc6c980c1026635bc30b8dbd027a02b402280771b8a00641b084531b7e044419e8cdb18da1ff46e04057826635bc30586171b7a354c09e80ad026a371414e8d0b0fca3ba46e4836100ae2de46dd40579b7e11543ae83e700ae033403d81710272371c3bc8dcb1186468c7d2835c827336fc06684e90d02425c75d8dc0826b04f405687a5058104ce099813d02f204d40118c03027202b400c8011033104ce0bc813d0d761bf40bc860b0c2e36f409e80ad009e0664086830f051e04ca341c04f18060ca4195891d1ded182e6dc86171b7a04f405686830fca182a341c6171b7a0064685820700a23bdc14e46179aa6185c6e246818ae2372a1f3c3e707ca372c3bc8dc68bb3006408640c780320442056c0ad015e02c43278d5301ba342c01985d9018e3a5c7924673a35a125425183a91b8118be00c81148c2f18646df460b8afa37222ecc0e51b8637141b58dbe8aff1cf46c945758032260a2a6c35316150b263b482c88a8f082c75c88768a470f1418886c7222a317a272c55f04e2138e2028a2e845b08b441f445985ca257a22bc9b30e9110b626188bf0f3d0f36261869d19210eee00c8996872b128c88043578032266a186c49509b501c612c8070861700bc3b4907885e300640ca85e306160bc4008430b832a0064009802302190bc63788110857f36447f442bb88a211646c642b19bae114c6b8408180b602041f48fa8854f347c69284971a0901766dd8d191c12356402e8e128547324439486d716dd0a360528699049109ce38987110dd63a8422b425b8c923da422c83ef06ae185a114c479038507a600a842c83c321b444e8353110d063e25c891a828f0fe42b34061833a0046088814700c21d842d384b50e1e004420486df0c4644a4086802901da0b0416382df05de0bc42d5863304e60c3c1e6818f045208242ae82b703d219b400581e11be907a66fb8e410afa38d20c7d1d106c2081c10781c10aba14b415b818f0bb23f04151418f913219b41588d288023051c25a85a70626182450a81ed03d2063c00885510ae9051e0888061028e01bc12d906103da1da436f425b8b4e01840a380730ec2096c14681f91dea0c2c160428d851a01840a3876100e6096c2d3840904521d7c17881170afe136c272800b054e38f2146c061028e169c03781e503d207f40fa84ef061a0aec15f85a300e60bc4062876104b6142c1ca82d904823e7c2a3828c872b0e5413c430d98b607d40fe84e320760c340f287610aa2430433983bb09c9096e25c8efd03fe09e20a3c061028e17140f6874d0a761b6413f820d03aa005431790a2828f0444291825b04fa0a0c13f80610ec2169c204854d05e23dfc338827909720cf40a3454d858203b43b084e5021a0134311860a8a47096c030876103f6148c4268e3900161b52291c25b03e607ec13f80610aa209f413f87610a460bc42a6893a8a471d842914575a1820e8a2a6c60b067a2332291c3151dd6138c62d8eb9218213942a583bb80161a0212dc11100c21d8412d82f1022e15fc1dd44098b26148a1ddceeb03361b0c07284e509b60a9c6f98e310aea38fa153c3050ead0a363ad872284b71d7c088806118b643040f4876104b60a34060817702fa15342b3840904220eec11a8a2f0d02002c3b882a68d03389471e8d7d059a116451343bb98b603043b081e90a9a2b6c680856702fa05a416c90c110760eec272833d0016386c7088df51a4e389471e8d5f0076033c12883ef014510260fb830d803a3c82146c06104b60b640f4828d0b4e1ab41ce428d83ee3c84775864e84b7316c86091b903ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23c44908765026604d47d38c1b15a624cc241892b122a24f420985ad243e24dc2978d3f09a623da09ac01911e2248449c81330b9604d447b8eff032a042a09ac2f10fd904ce08f86030032047c42089971306266c24385ad1e4e1c4c38d86d70c963ff460e8443088e262c4c3842706661fe43c189908247109c561411f85360442066c00b0199040e067817e81e70b940c040cd83023fe438e86631f15031e0bd9134815b12dc26e40ab804600a41654099815e099c8b54067892a412a02bc4b50689014e24a84de804336fc0998dbd1b8a0084273805306ca015c22084b5089a03cc0338d6f08aa447c3718f690c92096c113811f1b8e15fc6e040678042015c09987cd18b5015e02b8d5300ce06846b74067813200846e281331b7a0d9422a8067153a104c063839680cf371422a8119015a015c6a98f7f026636f401080531802300c23284cd09aa02947aa84f31b2602ac6e14057813237140998dbd06ca008402b8dc30826019c6b7845502462a7204cc0ad0132354c02b8dc30042019c6b780cd09ee040a033c0571b8637140998dbd06ca00840298ce51a16019c3138f69191a05da066cdc5026636f41b2802109ce014c22a86ef0d7a3b9430d811f0926364c26e80ef030d015e6e281331b7a0d9401084e707c6033402b840b1a161b446728fa521da35ba099cdc50042014c6df81331b8631246a981431b82056c685813508a205de27b8dc682b704cc6e1838f1dd1050e0998dc31b7e371405681431a160dcc05681331b86050c6858327078a31246a98dbf009e014c033862d0c36056c220834c82b7371401084e700a6447c2488d6f089e316a0a1c38f062104ce6df8dc500a602b41b5814302b61b4431581331b8205cc6a98067018e342a0b9c3c90131056e6df8dc506d60f8c01084e702e6056c68541738286031e0a480c682b7034420541339b8a0dac7d28227089e04ca0a1cdbf1b8a0dac0ad81731a1603440a180d11b8a0dac1f18fdf004105ce6df8dc500a608640a4888082b711242208dbf1b8a0dac1f1802109ce014c22784910dc619a47b486d1044e370467f84cd07f631c46a980cd0815050e0ad86d080af0084273805302ed00860b98143015a00841e380988043015c010819b1a1601d4063419b9aa6066c02b4187803232820b9c173030e354a0d0c0ed003246620b9c02102e6339402b8d0b03370d840298bea830f011c0108ed102e7370402b836100a635bc6e28dbf08aa089c35e8ee5023e068433041438042050c6de804f1da235bc6e18dc502e6371c0a18dbd00ae0d840298dbf08aa061c1c88d0b04762efc24a8ee5023e364c25186611b81061e02b81731b8e05f4056839d0292066a0b9cdc307ca371427484bd028636f402780570042014c7688d6f08a605cc0c38d0b0292119443f418786c2014c0c3417388a605cc02986490de6202426481a19b2612548d6418781a2189c81e41778cfe43720a1cdc3030e371c1f28dc509d2014c05681431ade114c0d081731b2646b40bb8495033613240a486f51a1618ac86e41a1830e371c6e28dc3028635bc2298053015636fa0a1c0ad02860f9a0c3c17d030e052489a41878042015c19981871ade370c0298d0b21ba189c32486650ce6364c08f844f0341061e672839682b7342c02986b281571a948734057804237140558dc500ae36f4056815b030e3b1c6e18377153a068410c8dbe8343136c24a80531a1643743138665075237041fd8ef0830f056c0568be30c0e05f40cf415b8b9602b46e3815b17c616fc2f785f10c0e061c685804100ee051423241879b8e371402b80ad1802300c0c384e91b8618ec3df86c0830f014c6e2844f00ae36f41bf88650926050c3718d6f08c219240d0415b9b8a015c6de8ee918b6342c6b7837f08a62a7202bc057009e00843174057804207a201dc019232d00866df8dc500ae370c056802102b613a46e3817d0286066a010c1870076113c02b8dc3004235bc11d8ee91a1508ee0298bbf1dca068608f91ad1b25061e01d844f00ae370c1f1802100a602b460981871ade119426c84d7018a092c7748d0b01a226b46688d92830f2d240278c130076371402b8dc3015a056c2748dc702fa050c19184d703421a0c06282ef0591056e01d844f1b8a015c6e1836b0042110402988650922051430d8bbf1a1500ee6e280571b860dac0108a9d08a211546e38d6f030e120426d40219b8a015c010803b1b7e0e5c0ad821988aa444410c415b9b7e00ec6de83611b8a015c6e1844100a6439c1cb86bd0c3612442748dc70292056a01dc02104760d846e280571b861104056833d06720e446858dbf007602646a9403b807604ce22a8c5b1add00ee02980670c5a186c3138649026a12446e084e91b8e316c1ca81331add008602b823b1b7e1bdc22783611b8a370c2208053015a02646a980211b7a0ce41c88d0b177e04d4772861b1b8212442748dc702fa0e540cd8d930286047c6b74021a1ce00ec010423b9b92015c2bb8dc28433114422a8dc711da35ba0adc17d2269027e297889880af027c20d815b1b7a08646e0831f013e110402980ad06c2371402b81090132354c01d83350d6218f47b4863100ce342c77a8dbf0d5635ba02bc15b0432370411d8b4900ad08ee1b08dbd063e1104227872107a2354c01d83350d623da41138dbe8433) (ReplayFast.packedGroup 6 0x1b4c0ee824316b205ec10281fb0e620a92075c2d90be217ac3d1819d0bee435c052917703a203ac61e84df027103ae0fb882d017a1e9c3af40a782ee03ac11f85f10bd60b643d18801033a17dc86b80a518b6013409c81cd09ee023c369817b054617c42f585f721ae2b6c82591ad0be217dc2f590d705b21b4c11980a5014e053425d8b7f0ac2055a0a6c14d03ee0b04152414d809a0434074814d0a4a07b415241cd8be217dc2f590d701d60b64400817715b6412c11f819d1dba2b2a0bbc0eb047208fc2f882d90f4620040ce85f7014a10c43818c3d021e45dc62d85db02ee172c4b5815f058a17142b4853f073d05de2f885f70e0610c416c810f0be2029416c81771d96420425d81f70ad2055a0bbc82d157903ae2f885eb05b21e8c400819d0bee435c0bb80eb1826336c26886b70c9e090c11580290cdd03ae07585f10bd617dc86b813913022b2a075c1cd0be20b6440087a302ee06742fb823109ee039426f86d302f205ec15180eb05460b6404782c1054a17c42fb82d90da6029c25d80a502af017432a81c311e6055c86c405d842601720abc845045219520a6c531029a057c6f68156829b088c19740eb85b202940478ec30b6243bc15281ed0a621ba47168d9f1c4a0b346be8e3d029a089c07542a5817a23f410942a3933e2b2a118c2d90be206740528262839b47442f882d90f462004327817d033a02540e68c49241d07362f885eb0bee435c09c41778f9243c40718ebc82bf2c1423b815f11a62ad407e8aca82bf2c142398b24829b2c1423d889681fb0abc0bb40fb91f628d207cd14715dd027e04f8894800303e4000842d166d03e607c8001162a0544176905513e20b947958a7881f30004183842d01f22cdc5768b6914f21e0449c40f9800210b459b80f900020c1c5a682cb080e11c42cc82e51fe629e207cc2a3166200061518307098603e4000815f039a03f407d872913fa053207ec44f09ce12cc1d9871701fa0cfc2ce831115860564283878114ed07360af800105460c1c7f48b690e5203ec5a68aea82bf0afc07c80010a6e16f4183876b0a02057c10d91b10aa2149a0afc0f9000214dc2de85010986113c27384db02be05443bf8b9f0dd6154c37d854b1f260a9415484c70ade15ac3038e0510ba08c40fc81cc82bf14dc2de84c70c0e29aa000c0f90002057c28082cb080e11c41e685530771057e15184c301f61ca44fe8fe9029b29dc79589ee81f70a8c375877f1625000607c85a5060e178c22784e709660ecc00080fd0b3a167c2c88ac30cf63b1c2b282f680030ecc25985a50bc614040a685bd0002168421882f708461efc27a40f9860e178c151842d089e139c599850101f603e425983b308fa00042a9858b0b26168421882f71d66100c1e640f9885a130c2db844f09ce03e207dc307054610b459985010bc6130c2db844f09ce0e5407cc4db073a1ca430089fd05be2c5c4f981510b8a367463d815f01f603e21cec42d0dd61dfc58b43958ed6086c49d42a3860e10b4227850d0aaa40e4394872d0d0e1bac325877f05520a8c1ca839d15de159458b439d873a2b7c445810911f6262a1cec4e701fa16742c88ac3210e3c5433d8e92872b0cd481c87290aaa0a8c375877f05960c1c5768b4d16290c1e1ca839d060e0ea47f98ac8873b0e741d4c2bf14a90e761ce8ff3072b10b45664307a0721cac38a8395159a40e4396864b0e5e198c2618d1114aa0b94183439d8b6e0e745448555207241bc3948a490d0e019447d8978873b0cd456443958b6e11cc45f85ce866b11c419a438f8052008c21281e886db457429f41579b4e3a0c7468e7902ae196c33e40618b8201842f38f1286bb002c2e841cb8c0a140c0e5434d8bde06e219ac40709d502ae00a80aa866310cc1984159805205620a6c55b0cf1010e021814c865f157c2ef431f8a0a0db2024c5e50091074e4df81d2862314042e442ef86c2116a173c00b1ff10b2e16a89c705962934032897b15720b9c55b800b1e5a285a173c2d5138e0b2c7958a4c85ab0ab44a38ab705962934032897b05aa285c4678519122a2a1c0a88781154d0b5655c82e9142d0b2e00c897b065e2ae2164c5af1a6d0a763e28a3484e73c644cd4177867a1bdc20981771f06471a126c5351f61092e26d817d090108ee5b88cc306d232ba113c54d1579086610c83eb07e639ca10cce7107da39fa109ce0d1c120dcc68c41cd827a14520d0c05f0cad06062e190f512d105fe06e807682ef2d341eb4135885609ca066c13302fe03340c38143026a006460d894c826b050c005813516723cbc5824135826603340058195026a05dc5944135826604d4066800b032a061c2ea87130d2e06045848a25039a1fac0d041cd8b5a15b20d0c4bd0ee22b0c25983b30b3a10f42a784a9039a084c0a582d5130d060609980cd0016061c8f88143819a05fc0998ad712c22bc40ca814315c503360bf80cd13aa2b4c4ed40cd82b6297457889110199056e005801902b626e42368ff9130e3034512415b9836056a0bfc01902fe16cc0d085d30e261c743438663136a115c0c041a182fe273c4dc819b85ce1bfc1504187832a187a0bfc17f026600640ca861f03033bfc4cd417f826600640ca861f02fe3bfc4c8417f885a2b5c7d3898682ef06545718f2f15f5056e8f889868287130c3cf41358032)) (q (ReplayFast.packedGroup 6 0xce400486f7014a169c10f88250a9e034c1db81bb0b86151a021c21f01a5002637b802b0bc617942f487210782002417a80430cee178c2f283c1001201244a58b78808700ac2f186f70bca17a439083c100120bd41df842f0f82428421d402b809e046c0788bdd005601440ab402b8e4217a40268c4f02de10bc0978c2c804f009c5ee80f10236013c015804302de313a021c5c700860582015c02717ba0194246802b0bce2854063816080572f7408d804f0a16313a013c0f103a2046c013802b00460532015cbdd0bb1009e0788bdd009a05dc013802b02c2080c0fa878c82ef165c2e38197209a05dc5ea419781622e9c0b04177857a0584101852681e32f74078416f8032142a078c0f10939053621785a711b21e42078c0f102de013c5a4812f029a12e44c0412f825e17620b7cbdd069a10bc894815780322364086414d89ba2cda08dc28f091a0a5414b804f159610bc37b84b90eda0682027c019029a0a5c30e804f009a011c642811b0dee12e44e483dd075a0a3208dc04f0236013413c40d38a96034c2a7414d8bc6313c46c8311085e013c02690eb04f2046e39085ef17c503c600c80ef8222112c23a40eb89f60b2a053c5c3002e0c7c10b837a812f27742dd8b0c8083010409c40578916101c278404580320114795894d1a22181c5f18057008a261a02bc0a705aa025c022805710820cd405dc1951321029e022899a80af344409e8045012e181c5f18f2b130e0b2c08d835308f204dc6c2404581de03ac053829b0c0e3b2c5f180f1097a14f416a80570176011457988d71e1a2892022c6071d9614f47898593094a148c193882d008a16541a540bb8c0e2f8c14d80a701d603c4765853d00ae03bc16a84bd0176025c7898593098613141a981bd111e222c58e85230949015e25e814d0ee212dc02b414d8b2a12cc1a240f1812e02ec66b87290d0e3c64077cd110c0e2f8c07580971e560b2c424832d13b503ae07580bb012e181c7658be31e5614f40ca82cb13b60cd44f540eb8c0e3b2c29e8ee90c0e3b2c29e80a7053603ac30380bd1e26163c2d2919708960c5a075c607014e3b2c29e80bd05363c4c2c785a5232e112c189860717c63cac0538ecb0a7a02f414d9197032a3c4c2c88ff30316285462d8481049603ac0fb8771044903ae103840509ca21e205dcd11012e181c5f180bb01d60b2c0778b01065a224a077c60717c602ec07582cb012e101c0778887091625fc71740ef86a611c471040eb814e0a6c3038f130b1e02f48cb844b1efa24f205ec38f222902ee77480bd0c0e2f8c7f980a701760a6c78985931d963cac0ca804f026e04340778e2103c235e46cd819702362a7441684f70c6a0aac71b8e29092e2be205ec1950c0e3c4c2c9829b17c611bc25a85cd221a226c4978479123102ee79589f4814f344477482770595025e7f98b350c0e2f8c7f98ecb012e14f4591893716060b2c50a82df08e21d4204bc0970536181c789858f0b26029c25a819501760b643828d110b9902ee30380971d963fcc5f18f2b0a7a3ba405d8b0313de2254165811b1152194a05dc0a70c0e3c4c2c98ecb0a7a12d404b829b0b9a2d642c88ff3081e148c438893e814f3fcc3038f13014e2b2404b8ff30c0e3c4c5f18f2b221a24b447c819504ae20da053cac1221a248a04bc0191fe6265201fc2d9033a0294400803f017612ac774831518b6029c3d182150be217dc2f590d7014a025c027810d00520b642558263189221ac3e381690b4e4624119822f017a24145bf81f101d6070c0788dcf1a1a0dcc6e640f181e2055c0a68daf06e634220abcd6106e633ea0a6c039029a08646fc8d2d1b0204fc4c6414d86a20dcc68940f19b6237ec6b183511ca103ae47e822c817b051c2a185bd2109025e16c85f10bd602942fb90d7012e072a05dc5f10bee17ac86b82d9033a00fc05d817d1056165426f874f16b102ee16c85f10bd606742fb80a5014e169c3e980e504c61594281403f814e0b6440087a3007e462405d8233046e067476e827881770b642f885eb0f461e9c01f80a7100206742fb90d7014a30f40ae87c715b602cc0bc80970686023c05d82a50bd602f48608870817b140431240bb8a7e484c1524097827202544e4403f85b21e8c3d38ee9054a03ac0788ee9014e0ecc04b803f01120b643d18801017a02ec10840bd85b21e9c84e90c1017902ee2f885eb05b21e8c40080bb014a17dc86b8adb0f4e06740e88769058a05e43e340bb814e0b643d188010b2202f405d8233145d03c62f885eb0bee435c2e640eb812e00fc04482d9100210c4852859d05b2029c3d18a2f043e13bc1a18ee904aa0b2a05ec22f1171025e01f808905b2029c2f587a3100214043d380eb19ee053407186b704721f2466d80f10b2610d43eb87090a4e147c0fc80bd11fa0d0c04b40f181e23ba4106414d814e00fc0758cf70bd61404044814d03ce03c42188433086a13bc38480950ee905361049177041d03c62d3851d01e205ba075c0a70a02152c119822f017500fe16c87a3007e053407581570a7e07b43d382a482af05341178206829b037486d403f81d6053401f8205048505360a680eb01120b640ab82430be2035c2fb85410339055e16c87a31002427434681fb058220b405e414d81d602242f882d90f4620040ce85f709ee039461e90e309be) (ReplayFast.packedGroup 6 0x37e3b88c7a81b32d5c1b08c731086189c0608c7f18d60e6406c802902762ea42b8825b19060ffc63d40d98b52441420e4071818200142f985890b0e162c28685271f7e07cc3ca83ff1f5612943b88b6d19da32fc5f78cd9068e333a002c00500e204b40d1407180e200142c3858d058d0016002807181b207ec63f875d01be2d5c6358375059607640d1400581be00142c481970596039c05b80c100e20732073c0d922a2301412c40df800a16242c381f9040a149a06cc12102620364073864d1149036600280d90a760b2c10281cc81b304c41e19185000a14342278589030a06cc14280df01b204740f98c7316ae2e245ef8c6b00722e5a0d9c5890b0e030c04c4185878646142c4858701ce1e5480b8284826304c409081b3031206143a141b384f60bea09ac20118fd04c64528121824204c400285870b1a162c0f6846722810486002858d01c607b482e819880e316242c389fe800b00140fd8071024204d42c485870b1a169413290ad04ce059e16189bb0cda327a09ac071026a4544071819e826b1694002820100e2072c0b3853e82431694002820100e2072c10281fb0a7e048409a8167a2a2077475f41358b4a14fc2c6813520ba01fc63b41358b4e0d842968bdf00422d5c0b38035034e1c4c3438c77137e27140358f19038d04862c485870b1a09940eb40718b4e16a4038811080ff169c419407180fe0014141827f04fa07ec10085f30b0e16342c5905d03163014038845d064a0fec2c084dc80ff09fc0d940058b4a04d41da8c7f026a00142d2807f171a26ec632407f8b4a2ccc2c480bf01823ae464185110cda138c010400583c209ec140812117ee161c2c6858b000a03140989169167e33bc16240058b4a14c409085870b4e162c8a2845d226607fc0fc8b7707ee01fc00241e18b4a04d449d41218242068a0eec28104f61e4a0d9c5a51275068e2d385a9022104862d28135166631fc0d985b50a622fdc13a858900ea06340d18193228a1cd475c881b0a96048480e8cab121d076603a818b228a096209acbf703b2077463f8589215a169c2d28531026a078409985770ad60634779875b19c107862d48fe522da3e9c59141358b4e1624856800b0b4a06cc7f285310be617b42b38b7707fa03044748c53162604d459141dd8a5e31fa09ac1350375076617c855f19ea1d9c59841d7a15a074e161896a839b2d5c639836f18d5072e2fa8c0f230907167d889d0837b26444f58b230a5e35520ddd01b0ba6172c88341b9819a246a055c1c1015506c626e81c10d0e25f47f38a1c8357070433b41978a7604720c0c4dd038225f47cc89d082ef0be426e81c11f6227c2055c0ab11dd05be22888ba82af08b458181570355059e05382fc82cb36ac01081a70389055e1e583ae81573f9c48140a780163fe4053851706b9029e053802b00163fe449e40a786ba16bc0058ff9166a002c2ea8ff9014e3cdc18d40a7a0c2002c2ea8ff902ca055c0558957014a303c1ae85ab025a3d9c22290f509aa059c01781ef03b2029a0b3c63f09b902ae0058ff902ae133c055881f02d5059600585d51ff23cdc1af415786ba16bc0058ff91282055c00585d51ff214044938483133a24620abc00b1ff225120a6c5a7036215720a0c58922e501e603c8992825f01e45da411b80f2410202cc07900b1046603c860c81f701e433340f780f23ea2078c3ff2365034e21b84d708b9031e59d88e3164e0bb451e409f82f21e2203fc1d3013d01f62dc8e6e80f712141654079818e01ec38980d3103a01ec38980c701e23fe403e807f00f2031c2d682d300f61a9c2b9900c81e301ec38980c700f21e2c7fc87291ec61a9c2b9907080f7006403d877a80f3031c3dd80f101f60d7407b807900fa174c2e8852d05f214bc29a85e3101e1fdc4a3811900ea1d8c0ca8803140e11fc3f487d90cb219da08cc0c70e763a7c24387e912a61f6207dc0c70b5a207207bc0c701e203dc164880e81ef03ec07b80f1023610dc0638797103a16cc1448ff90a5a0be42808c2d1ec20e0408e8119097a154c0eb82b88237031c3dd80f10fd23a7c8f9873b032a200a07dc0190ef503de06380f101a70b9c40e407b8d2e197c03e807b1b12034a078c7450e26197c0b240d382ce1d02063c0d3018e1eca069c0c70e9601f403d80d31b12031c00c8784818f031c3dd807d00fe1d140b2865d1f922d143d440d38d36190c0b340c7808a205a050c0fb1321020e12e8fd480bb021c04480b5016e4622027c02b0646010c23286bf1dd2012641682ca808700ac2d386f70012010c1a0804912d20604014802301ee1b2c56540498092006437b802b159a25f47798d5513a10126004802b085e0f82021c00900861f3400480490e4200ac1678154809309fc00480438f9a0672004c4ff00922d2437b8009005a010a004c0490e42013c60387bd00921c840278c070f5e0cc43e686f705ae0022027c0490f9a47640248b490dee013c02187bc809f01d402487cd0dee1ebc82183310e42042401580a5072e0f4414988cb178e09141798545222e152420288fd00b9002602487210bde06e408081090f9a041c00486f7005602942d38c0f01421ebc10e821f0f7a0a6482d9043080a020c1b68075040e0a04149879c80871424021404989fe0ce408386f702020c440248141005e021c069404989fe))) (q (q (ReplayFast.packedGroup 6 0x1ae1b085a900d201ac060813d0039016e1b0850d000a339c5b58c5519760e3401a80cf195201a418e86271ed23dcc1ac83f119d2146c6088059834e31f201cc00f0596016463b82cb001e00142d3807916a62d6c5b0825100b60d945af8345078a0f3c5b28b4307d200e406580a302ea15645b64079859600142fa85a50b4e0dfc1b98ca3068a0f3c1248b8f077a04f4177405996962f9c1b98bec803f0b2c2d39157122d000e054800f010e000c00f8ced193605d45b88bf3006a001462e8251019e339c0198cc2806f040c61d403386e600da00fc5ed0b0e003c00285f30b4a162c29f8361082610a422e803d003e01640198bef18b232fc128807902d205c40b68633176e2f3479180f480f3001462c80cf00d218ac08d808107e2333c678860f020630da019c00502ea00cc6258ca31952033c12883ef08a201e202cc005188e02cc06789a4806700140ba803318aa32ec0678251006f0fbc08d403382ea0154002803700d2189c7b48c8d189a2f9c12880331782331c65a860f020630aa01bd1d10181007e0028b5316be2d6c5b58b6116da094402d83ef191a05d47d280f7019647445a140038b0e02a400785a50b4e162c001841b11960d840a3805908ba007c0388b6a803f003c20d838d007a232c0a38361003e0d3c06080690c4e3da4059809b04be00cc63d401f813e2b2a001c00f000a17d42d28003049209041e7834f013e007c2c380a90abe003c002858b06c2016422e80371d8602d406780c318c101660028b7118ba2fcc64d8ced19ea033c01a8251006705d41f9811a800700cc2c485a5127221c41e28003003f0b2c29f823a80071624019893910e20d3c007800506c2000c5b88c5d17e62e6434f809080070d842c48587015200cc49c8871069e0f142c584e1001e00142d2845d0006007c517854b04e2016462a8c59021e0b8a02cc58b0b0e11742d285a700b22d2c5f68bd716f62b543578bd280b3022c5a181031701007e002886318c22fd40458b9a800700f42c485530a961544061801f04a6000a00fcb5f16c22d2c00f8b4e8007030403486270c563da40598003197e30241f98058800701541f8800301f605d460a40c3800a312c6268bdb003e2ff2060c005019e03245c240b586c2157c00785870b4a162c1c6803d08ba01a43138f69013619b40af8cbb0006304204dccc719d232c4678831d0d4500ce05480050b4a0f7c20682cb0a7e026c5b88c5d193633b401980cb00aa09440ba80a2806f157c2d28b6b006e2dd2059cc871916324c6468c96810f00142c48087016a155c1d140a9801e17cc2c485a50b4e0fdc0608087011202a405980b50a9e1e3c3ac84dd1041030618084f7000a17d42f68319101900f606c8b5f007a2d2a045c5a70b4a14fc1b080050bea022c04882490c6e18ac792810b16d5027e2c485f90995003e00780050bea16a45ab8c69018207dc0d68c7f220a31ac1ba80c30a1a143c64183f904e2158c04f91630c1e091204fcc7716ae001462180cf0b1231bc2a78235171200cc8ee8455013e2ea2061cc6918d60dd40028c430b4e16a4061919b064e31bc19090211ef218c409e91268187001462180cf18d20f1408e8c0b18dd03060078c6916ae0014107838d059631ac1b98c76801f003c0028c43190603042b98c7e81832d5c00781f70042001462180cf190616242c385a5116631ac1b08002806f057c336400f800a030410785870b1a169c2d48c4316ae00846358037049e0da418e82cb197a14ec313862918ee3da46468c7b0db60b0c061860f1842003c0748ca0818731dc5ab8369006e001462180cf18de0fa4455811b089e05a422a86e7175103060fb80b7800a310c2bc8c7e800b02dc060852d000a16242c385a5018502de05b80de818302dc06040df83f22d5a05bcc6b000a0b2c1b78c73000a0b2c1b480df016e45c43ca911d01ce0ef408ecc69079e2e22073c13d0345037e00282cb01be330c1b98ce681bf0014165838906ea32ea06cc037006a2f9204dc0d9013608ec06f837d16c1037e1b3837516bd03665cc8b8f06ea2d0a060c0c118fd030e2938530816f00142d385f30dca1d5405b80050b4e17cc372875d01520b2c2fa8c0f083e08040ff8cdc800b17d4002875d018604d460740c3800a021c2c480890ea502e603a81a280e3187c05c400581b2068c09e807106c2001403a81fb04022d5c0108bdf034e00d403586271ee6037c63281db0185037e13287a681b3068c0ca818b0b0e0c3c09e807106c200142f9858d0b1631940a48b5703f60804161802117be069c01a806b0c4e3dcc0ed8ba901ea0e1c26d80de8187316c5d440c1840a2d5a038c071034502662d28b3680e3001403880c10162030c2c485a51e2e1e543ce84cb166e057c17c8ce680e301c42c485870b1a03640c9809901ce0f0c326833717b2074a073c0e701b1026606c819300e20264073c18d103502662c485870b1a16941e182850c9a1c3419b8bd90132059a06cc5a501b2206c073893a821f169c45640e7800a169c0dc40d980e200142f985870b1a16942c580bf01b204a463f82c50016062408782e318f50366038817b114901c6038818b04b101c60ca8c7f04fe01d409e85890b4a01c4148800b166631ac287851319060084110855e80e30304141827f04fa00142f9858b00e203643ce8325094a) (ReplayFast.packedGroup 6 0x11342138b4d00661bdc3b884990dda3c2c7c8405b821223c402cc4b9067a43341d5810901fa005437b805b166e057c02c8eff132d016e07e86f7002a2d3419e8109097211342ce8427043e20942a7855307421dc4019805b012e1264323872d0bfa2cea02dc03300b2126437686471e161cb4666827280ab0c143088f0108060f541d084991d2a160c4c3876f1101011e4cc89f3164e21645834015867a12e4866805b002a01d45a48101089a017c02a84251f12164c2ce85a103ca3dfc1cb82c302d6103439b81be802b006419e84b9008e005409c4047803212e419e805b021a011c1bc8f9707b5016e02d80a70e36192c38986870dee01a4201841300ca01ac00c80a080d70c14278406980d20cf425c801900ca04e2034c33d00de0e5a02dc01900b6019437b85e309720cf4866801106120b6c0ce406589720cf486687af020e1094226805503ca11ac4d18ae71efe060c1bc83ad06aa1cdc2a5405ba2122cda02ac33d00e61052027c383059500f600289bc807300f447b8039003201541658005129a27d44d48c0d1e4e11dc02789da80ab00e41658019000a25344e589d4807b001401cc0550072172c165803d091e21240758d5480b327d44f5842d13b5015602a803d807a016c01c405580b20194218805500720b2c244805f1692020c17c815f241218e2032c2cb00ca06548ab406580723bfc01c8c1b13a901660ca805880b73bfc47b4059806600f401c82cb1266122477f900713e9015648d803d80720194165803d00aa13740e08181091209344f5405580ca00e401e8055059625748ab80591dfe27d44ea85ad0a6a101c34986890c4212f4091803280b33bfc4f54055807a00e4165805513d614d46aa40558596016c02a90070065015602d85ad059600e4218805500b21a4a02dc2cb091223d401c4059a2ea27c202ac2cb0912338c793403d807a0be401c8d55000600e401e88e105b205dc1598033096e311481489a902a22f0a01ec0390596000c29a860905b2472405681c1096e071201cc00300ca0b2c4a685b300723d6438986d7007a0b644cb8055056e0acc4c18c1f006501564a685b31336265c4c88693097a130c2608987006610dc561897c807b01944784039891e122405d8840806f122c16540358e221c7475086631f16247a019c03314d600d458c8b7d145900ce01a8045162e00cc0058a2d0516126a01ac019131500ce0228b1713c624c400c898b00660be429a82cb006a2b7c8168fa71116065458740359632010c15b8af3085a2c3a019c01913160a2424d40058066001452a403380320ab400288c9006629944b88f0714ba25ac53e8a0b11fa159442d8a6a806700142d9803314ba00644b8828912023e9c61a885d14e23eec241852f059629dc209921e80671bdc16585351aaa00644b84005855a066c0198019000900ce6aa819b06ad008600c894c803f16b4172828b053e1a143438ea10d4e1ad42ff401d8a5e4852002c8fd133629f44fa8a3f0a5e15e434a83030c261aa433582b48007001405c8002800b0b2c63b8c6b06e231fc00280030b0e16940fe8140800b001400e80030b0e16942d385a90b1631dc00f884d08c603b4089401f80ea000a002c005003b0b2c00f8c7318d60dac63b4005803e31cc2a980030be617b42d285a9000a31fc1c88c6b18ee13f46348149097a008444c8619003a2e22010c00318ee161c2d3858b152a0a1c6728462800b0014621801f0afa31ca00fc003003e0e4c05b401f87f2000c070800518861694165841f003e080c29f8bdf18d607f4286802102a604741b28c76803f0b2c63f8c6b06e231da007c3770595000e0018c73000a15ec6214003801e000c29680388007000c2c483f5003e0fe4265840d1595000e63b8b57003e0d84001800f006600d41c6803d006e016c02a80051ed23dcc034805922ce040c5fc406997a637845eb4059989a2ff4625831d00b100de007801f00062d5c0198035071a00f401b805b81ca1cda01bc03700ab189c035403784de0e341b08f6900aa00dc6138c2b06b6323418e8321089e30dc1ac8c2f03120fc4044863301e230fa02ac36117ce2f941908c8d17d22fbc0448300806f3da402a8361000a06a401b8c4d18960c741ad8119089e11540748ba5057a460a01bc361020500d61b0800518ba2fcc067803500d2189c7b99167183200dc00285f5036a1cdc06d82490c2900ce019800f0073001410840338b4a169c01c80710072003c001850d006616242c3858b08c6016c03c86f9013206d42a54079800a081a02dc003001e162c03f9133000a161c2c582d1040d00e60078003003e143401984190072062434785890a9600142fa914a8073007c20c8b570006003c00285890b0e16942c5845d010e05ec39b86330a9609bc05a815f019e19b463040338a1a1b0a00fc003001e169416580330a7e143401c8b6b1ad62d2c5b5800516a60b2c2f985f50b4a169c1a283cf0dca09245a1801f0122103c20b82ef0c6e06347e780c522ce09bc5a74039801e01e463b403396e201e467340038006003c01c80330a762fca019c039000600cc29d8b70806700e400180330a76330a019c035000600e402d83610a1a00142c4858701020e3462e8c9b0a4e3efc067825104e201a401980e50c4e33b47b487b90642334a040c0030e6600e2019c1750065)) (q (ReplayFast.packedGroup 6 0x5416584770fd61092003c00900b6005401382cb000e00d44ef4007801212e4017919100b6002c003802b0046109471c8dab034a08140a7402b801200540244023801200ac00a817e800f001c01c8d5c800f001c004805b0056017c25c802f23221da40118019084a31e46ae8d2303ca1c1411b81bf1dea4382003c009097200bc8c8802300b6005403180070e0a00f411e8039104e109201ec09d059500e600c8009005612e409c802f0046016c00a801113c2012c2558056805f002400a82cb00b6009c01c89df005600bc0478c490b9635740b281ed0dd100e6015800900b600540178c490666100c05387190c82002c165813d006a19d41c540358012017c02d8015004e0b2c23b815f0fd611ac3de402f8012017c00a82cb00b612e400c90cd21d604e42c984350616051413b402b8012005416584b90032041c1a1804104ed008e004805b004607b48c7802b06860cec3b48015004e1b7c004805b0046463c015833b0bce0054212807900c9008e004802b068617c4011918f00b6005401385cb005e01dc212846b02be1ba2017c009002a172c01a853f005d00d6004801500b6009c00582cb0b96277c36e402f8012016c0058015059604f41c18c490a2900ae2f8918f0046002402d802b08d600bc00480150596172c21290db03d500be004805b005611ac8c785e7002a009c0f690eb084a01ba015c00900b600ac0f685c5231e179c25c801121d62d242ce85a1130201a42958a8304da2422015c009002a172c29f800900b60054013815f001638e200fc43100650046008802b006624e4008801f014e1c4c343802f0aca0022015c0110056007c05387130d0e00240178015059624cc803893c805f006405584dc8057004400f82f11271007e0088009003b016c48d40118022002402d801909ba070401e80090022016c00c801d0072010c15b83050301007600880090072301402d827f09ba07240e886cd02aa062c87b87a08023007c0088195014e1c4c34388fb003a28d200fc011032a00240158019130e0d5c2168990803b00240158a25085a28fa008c0090056006400e85e300ba004200ec0090056002c00c815f003a070400f87ab0efa30a440f401f801200ac00c8c790021007616c827f0032155c008858f0b36090436c8468801300bc08f806b0012007401c80350cee070400c8195005e3e9c29489eb037a2b1c0c381271f61007600c8195005e029c38986871f4e0282004c06b00fa00140178009137a007400f89a8801301ac004815a80fb2b4c0048b0880d700240a14035924200d4099846d001224aa01acc1b005f00bc00c88f0805f00642ba877d06ae16b403f81c903a20eec01a82d900d62644017807d006610fc4be80cd11b21dca035c01900d606540198ffd108100be00c894d00721df44c8807d08fe00cc017821b12f901fe00c857506ae265c2f184dd003200d413f82d91e4201fc1208093012a264410f821d00fa10b40198987076612cc0ef91fb18ae05643c74035803200144b8894d014e116401a407d88fe3c9c38986d70d4101d6806856f01e5015e053871b0c9601d401583050ee213b402b4075806620cc4fc8b4700ad016e00a8038807b0be44be8acf185228ea017c9952436257a009c4a5006500260048013032a063409682688047024c26e4013802620340048019007a1e9c4578ca10026002440687a7025a46e402d80a509ba024c0cf817d1489004e004871f00b6004c0e8827f09ba02544394013801223640048013005e10e48994013803200f400980230229016e00c87fb007b2f74004c039001206340c9819512d600143cc89f50d9226f41d2801d91fa0a82004c01d00720024010c0151235007601c8361027a008401e81910316006402d807d0eee260c4a6899b08fe16cc2e98fdd0e3612f4260864b0066270c21b8f61132a01d469180d11086007431382eb025d01f6010803d0322062c00c805b00fa3e9c4ea407d804200f40c8818b0032016c03e8fa70fb501f601c8075004200f40c8818b0032016c1b0844f027a3e9c03e921f0a761cfc36280d505f234ec7128d5f1c5a0234693407d8b9600e407c8fb10356248202dc9eb1322201478c8d550ca214b417c871d0d8a06ea010c2ff000a27544f58fa70041015e538829d16510006000805b01010006040805700fa2c1c5938a3d16760004471407d80fa171c0408a3d010e29ec40c91d50322238c0c580c51e1a034c019407d93e6031c019843701122ccc51e8b3b159a155459b84a100f9022651e8b3b13e60ba4040828b086e3d842ee8c2c810f2cec51e8b7d0101020e0a8803280b7020c2f28b3b095e28f447d86870d4e426c53d805b1275020e0198a3d1e1a238a02bca3d051622645938b37159a238c7868033053e12cc1d9868b0c861914325816300ae052c1658bf1002a078a040c019133101fe25b805a80f31124434400d801a0e5c1654073868a01440f481ce8007000c3f94071800603fa037c003081101ae00182b280d3000c082406580062a9202dc0031889016600181b680ab000c2d1404785ea055c0e182e111e612fc65b4015802a188c2c98cc0802b005437b80fd008e213c5a68059060a0064019833d09721dc42e987130d0e1bac02a404780321bdc00a80fd00b2011c44c405980b6005407e833d020e01640c183a10972) (q (ReplayFast.packedGroup 6 0x6400280510006002c7748001077e01e401e40038002003c0038003000200140288037077e00240488042801300140288ee8800f00140288e21000e00ac7748d1c800f3884002805100060004003855907f2003415683bf0012388c7138e091aea17ec2298b08801b000400383f9000a01442ac8e211c46389c006800f80e201f2006c003077e00247048d750bf600c2004c00304c10006000800500a200640048f530ab206340068013006a052400780bd0a46465c024801080270014028800d031a15640a48e23003234740198e15017a148c8cb8e1d0022125c7818d98801f00bc01a8d1a801b063400280510ab238dc00c8ee9003602f429191971c52004424b8f031b350026000800500a2001c0a480171a4600e4710400180aa0004004800500a201c4006806502f620ac25b8345001d003601b800500a200040048071003e01ec0f8805d0c9e038c06e820700e60032000c009006e001402880190046015403d806500e201fc00080e301ba00840f88671040d0026002805100323d4c0ae806500b2163c004808b0119002600280511ea6019402c858f02ba0064046801d02210016035805500b6164c03485ef011201ac0a480270012039400a8005004a10347788013078a0e6a012c8cb05262f243ce8012802b005403e88c6800b0224035830d00ea00dc0a4802700120e6c01288cb052601b40a3813b000a351c4b6402580ea00dc035808900b600940a4802700120e6c029830d01ca164400c840d079e21c42af8029017e05e4002914d232d00a601b806900b61644438855f0be23cf401481f3107500a6044806b061a01d401b83230089009e047804e804b009c012805b0b2201d401b808709ca00a2013c075011201ac01b80270106015c071808517b23bc400280191da6012c09d4027804e0064012804d03aa06b4014c149041d009e02d85911d620822012c06b00a9001602f8004803f464c02f800f80f2003c7288e590082391a007c00f1c9e00bc722400f801e00fc721400582ae01dc0408005196d005e015803f1a39000607280dd005a02c40238003001a005c01d804f0692008c07180d704160094032806307b23bc400f81e50db20004103401f81ba038c0588061004600b40148017141a019c00f8315004d0096016803b01c6035c014802500de024c3ba80af0f360162049c03b01ba038c030c405035d011e07280dd2326003201dc06100761b82005c53310d100060058000808b01140234091808a0ec2047c0450e4d023639c80008117011416e4089a2060002043c0450e4902160229184810701141e14081808a070a03fc0450a8101f6022887480f701143d14079808a23f203bc04511e501d68c3800080e34204000406f96fe0002035c5e1000101a6765800080cb181400040638bae0002030c5bd0001017e02282f480bb01140cc405b895a000202ccf130001015e022849e80ab01140ce400980aa0002003c001000e442402280570012211435c40578002001c02ac53d1e2d001e70f8e2f006a001a01bcfef0001002602a80090002015462d80031b5238bc03d803715c5015600080551a4204f490e853d243238cc3ae80571aee04fc717405780020064030813680ab000406e813d00aa486486d4055808a04f40ce40518a7a0002025c02904d61072024cf03054d01160228000807b012401e8d2d0066394201ec02f007a34c2024ce471a5600d472140439a32383401a8e08804700040c785ef1e26164c2258022807714e4000402396b211348758023000217bc765800d11d6080c10283a6804700042f78ecb0a7a106a00ec01d000100860008021003b011400e87a30f4d0086000860500323c4c0008605096a164c2c787050b99006e6918e19007a3882008c01f0045002e8c38539230e07dc005805102c21704008859d0b3e0c44038401180a24204008801b1f8e1da425c876c8037461c0fb800b067600ea008c1610b82004402a400380060002004cd771c5e04fc003cee91a41000e2df800712a236a47f78043014a040421780210b7e0114003800309722704231876d025605140048be303922f3c2f38093048e090402c817318922e3408b80210b7e10bc22e8b770036012470f802b1a39012601f80351a41000e00385bf17c617bc39081070042179c00c80028087041c2178021003216fc0038be31fde179c2f7814d0e42010c02483491fae118c1958145040e139426589388093010c21780190b7e2f8c2f3814d0bde36a408080210eda118c004814500b2081a021cbe30b7e3fbc21780450202041c8c28725123600245e785208043010c0104007803201242f78be3009212e400340498e422f7407740238046004a020c363059500fe1b582ca807b0da4165403986de0b2a01ac373059500ce1bf82ca805f0d94165402b870a0b2a013c4a70065008e2588032803b00fc1654011865201e2005c5c10249002625c81a0800b002400580051739002e28782ba801305bc5ce84531cf5001615884530a2239e2000c0050001001e5668005800a002400e8011014e1c743318005127a243403a8906800b00640038005014e06c438940058022001c00289d0800f002400a805b004e002c00380230596277c2e58e3903ee176c36f86e88047002402d8015004e001c0e48023084a021460987470f56020c6cd40238012) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31504 : (runProg 6 (evenMask 217) (s31504,get4 s31504 0) p31504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h80 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s31504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4650 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),(R (R Z5510 u38 38) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2024 u99 99),(R (R Z6410 u28 28) u92 92),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7728 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4870 u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1220 84),(R Z5646 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2255,(R (R Z6564 u28 28) u92 92),Z2255,Z2255⟩,⟨Z3545,(R Z7833 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z5223 u22 22) u93 93),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5801 u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u121 Z2544 121),(R Z6757 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),Z5375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨(R u57 Z2941 57),(R Z7258 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4716 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1062,(R (R (R Z5545 u50 50) u93 93) u114 114),Z1062,Z1062⟩,⟨(R Z2080 u120 120),(R (R Z6454 u28 28) u92 92),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5678,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2332,Z6600,Z2332,Z2332⟩,Z3610⟩,⟨⟨Z518,(R (R (R Z5271 u22 22) u50 50) u114 114),Z518,Z518⟩,⟨(R u1 Z1672 1),(R Z5837 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u99 99),(R (R Z6843 u28 28) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3868⟩,⟨⟨(R u80 Z809 80),(R Z5419 u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7366 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4793 u50 50) u114 114),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1124 u118 118),(R (R Z5577 u53 53) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨Z3385,(R (R Z7768 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z331 71),(R Z4979 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u92 92),(R Z5712 u38 38),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2404,(R Z6644 u99 99),Z2404,Z2404⟩,Z3651⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),(R (R Z5306 u22 22) u127 127),(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨Z1753,(R (R Z5871 u53 53) u127 127),Z1753,Z1753⟩,⟨Z2757,(R (R Z6865 u99 99) u108 108),Z2757,Z2757⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z864,(R Z5439 u53 53),Z864,Z864⟩,⟨Z1922,Z6252,Z1922,Z1922⟩,⟨(R u121 Z3048 121),(R (R Z7591 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4490 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5615,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),Z6530,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3454,Z7794,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1554,(R Z5767 u127 127),Z1554,Z1554⟩,⟨(R Z2451 u127 127),Z6686,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3722⟩,⟨⟨(R Z651 u93 93),(R Z5335 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R Z6002 u99 99),Z1818,Z1818⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7002 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4228 u22 22)⟩,⟨⟨Z943,Z5481,Z943,Z943⟩,⟨(R u7 Z1981 7),(R (R Z6364 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7631,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4670 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5514 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2048,(R Z6422 u99 99),Z2048,Z2048⟩,⟨(R u126 Z3306 126),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5658 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6572,Z2259,Z2259⟩,⟨Z3566,(R Z7844 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u74 Z482 74),(R (R (R Z5231 u22 22) u53 53) u93 93),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5806 u50 50) u114 114) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6797,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R u71 Z751 71),Z5390,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R (R Z6062 u28 28) u92 92),Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R Z7277 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),(R (R Z5558 u93 93) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2086 57),Z6464,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),(R Z4942 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u74 Z1331 74),(R Z5686 u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2345,(R Z6614 u108 108),Z2345,Z2345⟩,Z3616⟩,⟨⟨Z525,(R Z5278 u22 22),Z525,Z525⟩,⟨(R u65 Z1694 65),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u99 99),(R (R Z6847 u28 28) u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5425 u50 50) u93 93) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u53 53),(R (R Z6194 u28 28) u92 92),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7524 u28 28) u92 92) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R (R Z4399 u50 50) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4807 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),(R Z5587 u38 38),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u74 Z2171 74),Z6500,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1392 u92 92),(R (R (R Z5738 u38 38) u50 50) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2423,(R Z6652 u99 99),Z2423,Z2423⟩,Z3666⟩,⟨⟨(R u80 (R u74 Z583 74) 80),Z5314,(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨(R Z1761 u114 114),Z5968,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2766 u118 118),(R Z6878 u108 108),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R Z4118 u78 78) u127 127)⟩,⟨⟨(R u84 Z891 84),Z5452,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,(R Z6268 u99 99),Z1957,Z1957⟩,⟨(R Z3069 u127 127),(R (R Z7595 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R (R Z4530 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4845 u53 53),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),Z5625,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R Z6538 u28 28) u92 92),Z2243,Z2243⟩,⟨Z3491,(R (R Z7799 u99 99) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z387,(R (R Z5050 u78 78) u127 127),Z387,Z387⟩,⟨Z1566,(R Z5773 u127 127),Z1566,Z1566⟩,⟨Z2459,(R Z6698 u108 108),Z2459,Z2459⟩,Z3733⟩,⟨⟨Z705,(R Z5341 u38 38),Z705,Z705⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R Z2877 u127 127),(R Z7032 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4246 u22 22)⟩,⟨⟨(R u84 Z948 84),(R Z5487 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3198 126),(R (R Z7650 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4599 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4676 u50 50) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5519 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2061,(R Z6434 u108 108),Z2061,Z2061⟩,⟨Z3319,(R (R Z7739 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4887,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1270 121),(R (R Z5666 u50 50) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2264,Z6584,Z2264,Z2264⟩,⟨Z3575,(R Z7851 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R Z5246 u22 22) u127 127),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨Z1641,Z5821,Z1641,Z1641⟩,⟨Z2620,(R (R Z6829 u28 28) u92 92),Z2620,Z2620⟩,Z3858⟩,⟨⟨(R u80 Z801 80),(R (R Z5397 u50 50) u114 114),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1860,(R Z6076 u99 99),Z1860,Z1860⟩,⟨(R u121 Z2955 121),Z7290,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4334⟩⟩,⟨⟨⟨Z35,(R Z4775 u22 22),Z35,Z35⟩,⟨Z1105,(R (R Z5562 u53 53) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R (R Z7760 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4952 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5692 u127 127),Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6626,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨Z538,(R (R (R Z5286 u22 22) u50 50) u114 114),Z538,Z538⟩,⟨(R Z1706 u99 99),(R (R (R Z5853 u50 50) u53 53) u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u56 Z2672 56),(R Z6852 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3939⟩,⟨⟨(R u65 Z845 65),(R (R Z5430 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R Z6208 u99 99),Z1903,Z1903⟩,⟨(R u57 Z3021 57),(R Z7535 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4815 u38 38) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5600 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6512,Z2194,Z2194⟩,⟨Z3430,(R (R Z7778 u99 99) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5001 u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5743 u38 38) u53 53),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z6664,Z2431,Z2431⟩,Z3691⟩,⟨⟨Z609,(R Z5326 u127 127),Z609,Z609⟩,⟨Z1771,Z5980,Z1771,Z1771⟩,⟨Z2771,(R Z6928 u108 108),Z2771,Z2771⟩,(R (R Z4200 u22 22) u93 93)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1965,Z6292,Z1965,Z1965⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7602,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4556⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4859,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1174 71),(R (R Z5632 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R (R Z6548 u28 28) u92 92),Z2247,Z2247⟩,⟨Z3501,(R Z7820 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1585,(R (R (R Z5778 u50 50) u114 114) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6706,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3741⟩,⟨⟨(R u7 Z722 7),(R (R Z5346 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,Z6022,Z1826,Z1826⟩,⟨(R u56 Z2884 56),(R Z7220 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4266⟩,⟨⟨Z969,(R (R (R Z5495 u50 50) u53 53) u114 114),Z969,Z969⟩,⟨(R u7 Z1996 7),Z6392,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4688 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5531 u93 93) u127 127),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2074,Z6442,Z2074,Z2074⟩,⟨Z3325,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4892 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1282 u93 93),Z5672,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z493,(R (R Z5257 u22 22) u127 127),Z493,Z493⟩,⟨(R Z1654 u92 92),(R (R (R Z5827 u50 50) u114 114) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2644,(R (R Z6839 u28 28) u92 92),Z2644,Z2644⟩,Z3862⟩,⟨⟨(R u80 (R Z805 u78 78) 80),(R (R Z5406 u50 50) u114 114),(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨(R Z1867 u99 99),Z6094,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2959 121),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4782 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R (R (R Z5572 u50 50) u93 93) u114 114),Z1113,Z1113⟩,⟨(R u121 Z2123 121),Z6484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,(R (R (R Z7764 u28 28) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z327 71),(R Z4964 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5697 u50 50) u114 114) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6636 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨Z544,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),Z544,Z544⟩,⟨Z1740,(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),Z1740,Z1740⟩,⟨(R u84 Z2701 84),Z6858,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4014⟩,⟨⟨(R u65 Z853 65),Z5435,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z6224,Z1914,Z1914⟩,⟨(R u57 Z3031 57),(R (R Z7578 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4446 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4825 u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5609,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6522,Z2207,Z2207⟩,⟨Z3443,(R Z7787 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5030 u50 50) u78 78) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R Z5757 u53 53),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2440,Z6678,Z2440,Z2440⟩,Z3710⟩,⟨⟨Z638,(R Z5330 u93 93),Z638,Z638⟩,⟨Z1788,(R (R Z5992 u28 28) u92 92),Z1788,Z1788⟩,⟨(R Z2851 u53 53),(R (R Z6992 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4216 u22 22)⟩,⟨⟨Z935,Z5474,Z935,Z935⟩,⟨(R Z1974 u118 118),Z6356,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3118 u108 108),(R Z7615 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4567 u50 50) u114 114)⟩⟩,⟨⟨⟨Z194,Z4866,Z194,Z194⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5639 u50 50) u53 53) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2251,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2251,Z2251⟩,⟨Z3517,(R (R Z7828 u99 99) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R Z5217 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5795 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2495 80),(R (R Z6721 u28 28) u92 92),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5352 u38 38),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1830,Z6036,Z1830,Z1830⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4290 u50 50) u114 114)⟩,⟨⟨(R u84 Z1002 84),(R Z5502 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),Z6402,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7698 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4636 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4651 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1012 84),(R Z5511 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2030,(R (R Z6412 u28 28) u92 92),Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7729 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4872 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1225 84),(R (R Z5649 u53 53) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,(R (R Z6566 u28 28) u92 92),Z2256,Z2256⟩,⟨Z3547,(R Z7838 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u74 Z476 74),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5802 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6760 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩,⟨⟨(R u71 Z746 71),(R (R Z5376 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,Z6056,Z1835,Z1835⟩,⟨(R u57 Z2947 57),(R Z7261 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4730 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R Z5551 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2081 u120 120),(R (R Z6456 u28 28) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3339,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z314 7),(R Z4937 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5679 u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6602 u99 99),Z2336,Z2336⟩,Z3613⟩,⟨⟨Z519,(R Z5272 u22 22),Z519,Z519⟩,⟨(R u1 Z1677 1),(R (R Z5838 u50 50) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2661,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2661,Z2661⟩,Z3875⟩,⟨⟨(R u80 (R Z810 u78 78) 80),(R Z5422 u93 93),(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨(R Z1893 u38 38),Z6188,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2964 121),(R (R Z7379 u99 99) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4798 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),(R (R Z5580 u93 93) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z6494 u28 28) u92 92),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3386,(R Z7769 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z332 71),(R Z4981 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u92 92),(R Z5717 u38 38),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,(R Z6646 u99 99),Z2407,Z2407⟩,Z3656⟩,⟨⟨(R u80 (R u74 Z573 74) 80),(R (R Z5308 u22 22) u53 53),(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨Z2758,(R Z6867 u99 99),Z2758,Z2758⟩,(R Z4086 u78 78)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5441,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1923,(R (R Z6256 u28 28) u92 92),Z1923,Z1923⟩,⟨(R u121 Z3058 121),(R (R Z7592 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4492 u50 50) u114 114)⟩⟩,⟨⟨⟨Z141,Z4840,Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5616 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6532,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3456,Z7795,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1556,(R (R Z5768 u50 50) u114 114),Z1556,Z1556⟩,⟨(R Z2452 u127 127),Z6688,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3725⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z5338 u93 93),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1819,(R Z6004 u99 99),Z1819,Z1819⟩,⟨(R Z2874 u120 120),(R Z7005 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨(R u84 Z944 84),(R (R Z5482 u50 50) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1984 7),Z6368,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4672 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z5515 u50 50) u93 93) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2052 u38 38),(R Z6424 u99 99),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7736 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4877 u50 50) u114 114),Z247,Z247⟩,⟨(R u57 Z1242 57),(R Z5661 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2260,(R Z6574 u99 99),Z2260,Z2260⟩,⟨Z3569,(R Z7845 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u74 Z486 74),(R (R (R Z5234 u22 22) u93 93) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1634,(R Z5812 u53 53),Z1634,Z1634⟩,⟨(R Z2556 u114 114),(R (R Z6808 u28 28) u92 92),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3835⟩,⟨⟨(R u80 Z790 80),(R (R Z5391 u50 50) u114 114),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1844,(R (R Z6064 u28 28) u92 92),Z1844,Z1844⟩,⟨(R u121 Z2952 121),(R Z7283 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4750 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),(R Z5559 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2089 57),(R Z6466 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R (R Z7756 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1336 u92 92),(R (R Z5687 u50 50) u114 114),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2346,(R Z6616 u108 108),Z2346,Z2346⟩,Z3618⟩,⟨⟨Z526,(R (R (R Z5279 u22 22) u50 50) u114 114),Z526,Z526⟩,⟨(R u65 Z1695 65),(R Z5846 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2665 u99 99),Z6848,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R Z5426 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R (R Z6196 u28 28) u92 92),Z1899,Z1899⟩,⟨Z3018,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3018,Z3018⟩,(R (R (R Z4400 u50 50) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4812 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5590,Z1129,Z1129⟩,⟨(R u74 Z2180 74),Z6502,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3425,Z7774,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z337 7),(R Z4989 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z1393,Z1393⟩,⟨Z2427,Z6656,Z2427,Z2427⟩,Z3668⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R Z1762 u114 114),Z5974,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2767 u118 118),(R Z6879 u108 108),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5453 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1959,Z6276,Z1959,Z1959⟩,⟨Z3071,(R (R Z7596 u28 28) u92 92),Z3071,Z3071⟩,(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4847,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1169 71),(R (R Z5626 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2244,Z2244⟩,⟨Z3495,(R Z7801 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5053 u53 53) u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,(R (R Z5774 u50 50) u114 114),Z1571,Z1571⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6700 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),Z5342,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z6014 u108 108),Z1823,Z1823⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z7178 u28 28) u92 92),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4248 u22 22)⟩,⟨⟨(R u84 Z950 84),(R (R Z5488 u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z6380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),Z7659,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4600 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5520 u93 93) u127 127),Z1023,Z1023⟩,⟨Z2067,(R Z6436 u108 108),Z2067,Z2067⟩,⟨Z3320,(R (R Z7740 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z289,(R Z4888 u127 127),Z289,Z289⟩,⟨(R u121 Z1271 121),(R Z5668 u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,(R Z6586 u108 108),Z2267,Z2267⟩,⟨Z3579,Z7852,Z3579,Z3579⟩⟩,⟨⟨(R u74 Z490 74),(R Z5248 u22 22),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u80 Z1642 80),(R (R Z5823 u50 50) u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2623,Z6830,Z2623,Z2623⟩,Z3859⟩,⟨⟨(R u80 Z802 80),(R Z5402 u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R u121 Z2956 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4777 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z5565 u93 93) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2117 121),Z6476,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R (R Z7761 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),(R Z4953 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R (R Z5693 u50 50) u114 114),Z1361,Z1361⟩,⟨(R u126 Z2382 126),Z6628,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨Z540,(R (R (R Z5292 u22 22) u50 50) u114 114),Z540,Z540⟩,⟨Z1712,(R (R Z5855 u50 50) u114 114),Z1712,Z1712⟩,⟨Z2674,Z6854,Z2674,Z2674⟩,(R Z3984 u22 22)⟩,⟨⟨(R u65 Z847 65),Z5431,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z6212,Z1905,Z1905⟩,⟨(R u57 Z3022 57),Z7536,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4818 u93 93),Z88,Z88⟩,⟨(R u7 Z1139 7),(R Z5601 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6516,Z2196,Z2196⟩,⟨Z3433,(R Z7779 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5746 u38 38) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2432,Z6666,Z2432,Z2432⟩,Z3696⟩,⟨⟨Z615,(R Z5327 u93 93),Z615,Z615⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨Z2825,(R (R Z6961 u28 28) u92 92),Z2825,Z2825⟩,(R Z4208 u22 22)⟩,⟨⟨(R u84 Z904 84),(R (R Z5460 u38 38) u53 53),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7603,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4562⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R (R Z6550 u28 28) u92 92),Z2248,Z2248⟩,⟨Z3503,(R Z7822 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5208 u22 22) u93 93),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1600 u93 93),(R (R Z5790 u50 50) u114 114),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2482,Z6708,Z2482,Z2482⟩,Z3750⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,⟨(R u56 Z2885 56),(R (R Z7248 u28 28) u92 92),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4270 u38 38)⟩,⟨⟨(R u84 Z997 84),(R (R Z5497 u50 50) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z6394,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),(R (R Z7694 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4690 u50 50) u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u53 53),(R (R Z5534 u38 38) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2077 u120 120),Z6444,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3326,(R (R Z7746 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z296,(R (R (R Z4893 u50 50) u114 114) u127 127),Z296,Z296⟩,⟨Z1288,Z5673,Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z6594,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z503,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z503,Z503⟩,⟨Z1659,(R Z5828 u53 53),Z1659,Z1659⟩,⟨Z2646,(R (R Z6840 u28 28) u92 92),Z2646,Z2646⟩,Z3863⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6098,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2960 121),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4785 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6486,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3380,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4965 u78 78) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5698 u53 53),Z1378,Z1378⟩,⟨(R Z2396 u78 78),(R (R Z6638 u99 99) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3645⟩,⟨⟨Z545,(R (R (R Z5301 u22 22) u50 50) u114 114),Z545,Z545⟩,⟨Z1743,(R (R (R Z5862 u50 50) u114 114) u127 127),Z1743,Z1743⟩,⟨(R u84 Z2702 84),(R Z6859 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R (R Z4027 u50 50) u114 114)⟩,⟨⟨(R u65 Z854 65),Z5436,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z6232,Z1919,Z1919⟩,⟨(R u57 Z3034 57),(R (R Z7588 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4447 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨Z3446,Z7789,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5035 u78 78) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1544 126),Z5759,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2448 u127 127),Z6680,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3713⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5332 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨Z2863,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2863,Z2863⟩,(R Z4218 u22 22)⟩,⟨⟨(R Z938 u20 20),(R (R Z5475 u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u118 118),Z6358,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3119 u92 92),(R Z7623 u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R (R Z4568 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4867 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1209 84),(R (R Z5641 u50 50) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,(R (R Z6558 u28 28) u92 92),Z2252,Z2252⟩,⟨Z3519,(R (R Z7829 u99 99) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5218 u22 22) u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),(R (R Z5796 u50 50) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2500 80),Z6722,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3759⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5357 u50 50) u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z7254 u28 28) u92 92),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4291 u50 50) u114 114)⟩,⟨⟨(R u84 Z1003 84),(R (R Z5505 u53 53) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2018 71),Z6404,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z7701 u108 108),Z3231,Z3231⟩,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4652 u50 50) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1015 84),(R Z5512 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u56 Z2036 56),Z6416,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3302 126),Z7730,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5652 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2257,(R (R Z6568 u28 28) u92 92),Z2257,Z2257⟩,⟨Z3563,(R Z7839 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z5227 u22 22) u93 93),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5803 u50 50) u53 53) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6769 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u71 Z748 71),(R Z5381 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z6058,Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7274 u99 99) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4735 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R (R (R Z5553 u50 50) u93 93) u114 114),Z1072,Z1072⟩,⟨(R Z2082 u120 120),Z6460,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4938 u78 78) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u74 Z1320 74),Z5680,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2342,(R Z6604 u99 99),Z2342,Z2342⟩,Z3614⟩,⟨⟨Z522,(R Z5275 u22 22),Z522,Z522⟩,⟨(R u1 Z1678 1),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2662 u99 99),(R (R Z6845 u28 28) u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3880⟩,⟨⟨Z811,(R Z5423 u93 93),Z811,Z811⟩,⟨(R (R Z1894 u38 38) u53 53),Z6190,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7388 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4799 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5583 u53 53) u93 93) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z6496 u28 28) u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z333 71),(R Z4983 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u92 92),(R (R Z5731 u38 38) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2413,(R Z6648 u99 99),Z2413,Z2413⟩,Z3661⟩,⟨⟨(R u74 Z574 74),(R (R (R Z5309 u22 22) u53 53) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1759 u114 114),Z5956,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2761,(R Z6874 u108 108),Z2761,Z2761⟩,(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5442 u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R u121 Z3059 121),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4842,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R (R Z5619 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6534 u28 28) u92 92),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3458,Z7796,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1557,(R Z5770 u53 53),Z1557,Z1557⟩,⟨(R Z2453 u127 127),(R Z6692 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3727⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5339 u93 93) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7018 u99 99) u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R (R Z4232 u22 22) u50 50) u114 114)⟩,⟨⟨(R u84 Z945 84),Z5483,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),Z6370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4674 u50 50) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5516 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2057,Z6428,Z2057,Z2057⟩,⟨Z3317,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z268 u22 22),(R Z4882 u127 127),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u57 Z1248 57),Z5663,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R Z6576 u99 99),Z2261,Z2261⟩,⟨Z3570,(R Z7849 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R (R Z5241 u22 22) u50 50) u114 114),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R u80 Z1635 80),(R Z5816 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2613,Z6809,Z2613,Z2613⟩,Z3837⟩,⟨⟨(R u80 Z791 80),Z5395,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1856,Z6068,Z1856,Z1856⟩,⟨(R u121 Z2953 121),(R Z7288 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4772 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R (R Z5560 u50 50) u93 93) u114 114),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z6468 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R (R Z7757 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z320 71),(R Z4950 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5689 u53 53),Z1341,Z1341⟩,⟨Z2347,Z6620,Z2347,Z2347⟩,Z3619⟩,⟨⟨Z529,(R Z5280 u22 22),Z529,Z529⟩,⟨(R u65 Z1703 65),(R (R Z5849 u53 53) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,(R Z6849 u99 99),Z2666,Z2666⟩,Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z5427 u53 53) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z6200,Z1900,Z1900⟩,⟨(R u57 Z3019 57),(R (R Z7528 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4813 u93 93),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1132 7),(R (R Z5592 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u108 108),(R Z6506 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3427,Z7775,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4990 u78 78) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1461,Z1461⟩,⟨Z2428,(R Z6660 u108 108),Z2428,Z2428⟩,Z3689⟩,⟨⟨Z602,(R (R Z5321 u50 50) u114 114),Z602,Z602⟩,⟨(R Z1763 u114 114),Z5976,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2769 u118 118),(R (R Z6907 u28 28) u92 92),(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨Z895,(R Z5455 u38 38),Z895,Z895⟩,⟨Z1961,Z6282,Z1961,Z1961⟩,⟨Z3079,(R Z7598 u99 99),Z3079,Z3079⟩,(R (R Z4550 u38 38) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4848 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1171 71),Z5630,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2245,Z2245⟩,⟨Z3498,(R Z7808 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5056 u78 78) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1578,(R (R (R Z5775 u50 50) u53 53) u114 114),Z1578,Z1578⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6702,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),Z5344,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z6018,Z1824,Z1824⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7184 u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4252 u22 22) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5493 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R Z6386 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z7683 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4686 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u22 22),(R Z5524 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2069,Z6438,Z2069,Z2069⟩,⟨Z3321,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z292,(R (R Z4889 u50 50) u114 114),Z292,Z292⟩,⟨(R u121 Z1276 121),Z5670,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6588 u108 108),Z2295,Z2295⟩,Z3589⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R (R (R Z5252 u22 22) u50 50) u114 114),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R u80 Z1646 80),(R (R (R Z5824 u50 50) u53 53) u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2632,(R Z6835 u108 108),Z2632,Z2632⟩,Z3860⟩,⟨⟨(R u80 Z803 80),(R (R Z5403 u50 50) u114 114),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6084,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2957 121),(R Z7349 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4346 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4778 u22 22) u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R (R Z5566 u50 50) u93 93) u114 114),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6480 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R (R Z7762 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4955 u38 38) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5694 u50 50) u53 53) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6630 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨Z541,(R Z5296 u22 22),Z541,Z541⟩,⟨(R Z1734 u38 38),(R (R (R Z5856 u50 50) u114 114) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2683 56),Z6855,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4006 u38 38)⟩,⟨⟨(R u65 Z849 65),Z5433,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z6216,Z1909,Z1909⟩,⟨(R u57 Z3029 57),Z7538,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4428 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4820 u50 50) u93 93) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z6518 u108 108),Z2198,Z2198⟩,⟨Z3434,(R Z7780 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5020 u78 78) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5754,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2434,Z6672,Z2434,Z2434⟩,Z3707⟩,⟨⟨Z620,(R Z5328 u93 93),Z620,Z620⟩,⟨Z1779,Z5988,Z1779,Z1779⟩,⟨(R u56 Z2830 56),Z6987,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R Z915 u114 114),(R (R Z5467 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1971 u118 118),Z6352,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7604,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4564⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4862 u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1182,(R Z5637 u127 127),Z1182,Z1182⟩,⟨Z2249,(R (R Z6552 u28 28) u92 92),Z2249,Z2249⟩,⟨Z3505,(R (R Z7823 u99 99) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R Z5209 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5792 u53 53),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2488,Z6710,Z2488,Z2488⟩,Z3753⟩,⟨⟨(R u7 Z725 7),Z5350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z6026,Z1828,Z1828⟩,⟨(R u56 Z2888 56),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4278⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),Z6398,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R (R Z7695 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4691 u50 50) u114 114) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R (R (R Z5536 u38 38) u50 50) u93 93) u114 114),Z1053,Z1053⟩,⟨Z2078,Z6448,Z2078,Z2078⟩,⟨Z3328,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R Z298 u78 78),(R Z4897 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5674 u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6596,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z514,(R Z5268 u22 22),Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z5831 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2652,Z2652⟩,Z3864⟩,⟨⟨(R u80 (R Z807 u78 78) 80),(R Z5417 u127 127),(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6100,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z7359 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R (R Z5575 u50 50) u93 93) u114 114),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6488,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R (R Z7766 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4966 u78 78) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z5703 u53 53),Z1384,Z1384⟩,⟨Z2401,(R (R Z6640 u99 99) u108 108),Z2401,Z2401⟩,Z3647⟩,⟨⟨Z546,(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),Z546,Z546⟩,⟨Z1749,(R Z5864 u53 53),Z1749,Z1749⟩,⟨(R u84 Z2712 84),Z6861,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4042⟩,⟨⟨(R u65 Z856 65),(R (R Z5437 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z6244,Z1920,Z1920⟩,⟨(R u121 Z3046 121),(R (R Z7589 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4832 u50 50) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5611 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6526,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3451,(R Z7791 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5036 u50 50) u78 78) u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5760 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2449,Z6682,Z2449,Z2449⟩,Z3715⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5333 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1790,Z5996,Z1790,Z1790⟩,⟨Z2864,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2864,Z2864⟩,(R Z4220 u22 22)⟩,⟨⟨(R Z940 u20 20),Z5479,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u118 118),Z6360,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7627 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1213 84),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R (R Z6560 u28 28) u92 92),Z2253,Z2253⟩,⟨Z3521,(R Z7830 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5221 u22 22) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5798 u53 53),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2501 u108 108),(R Z6727 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3760⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1832,Z6048,Z1832,Z1832⟩,⟨(R u56 Z2897 56),(R (R Z7255 u28 28) u92 92),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4292 u50 50) u114 114)⟩,⟨⟨(R u84 Z1006 84),(R Z5508 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2019 71),Z6406,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7719 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5513 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u56 Z2047 56),Z6420,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4875 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R (R Z5657 u38 38) u50 50) u114 114),Z1235,Z1235⟩,⟨Z2258,Z6570,Z2258,Z2258⟩,⟨Z3564,(R Z7843 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u74 Z481 74),(R (R (R (R Z5229 u22 22) u50 50) u93 93) u114 114),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5805 u50 50) u114 114),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6775 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩,⟨⟨(R u71 Z749 71),(R (R Z5384 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z6060,Z1837,Z1837⟩,⟨(R u121 Z2949 121),(R Z7276 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4738 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u93 93),(R (R Z5555 u53 53) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨Z3351,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R Z4939 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u74 Z1322 74),(R (R Z5681 u50 50) u114 114),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2344,Z6612,Z2344,Z2344⟩,Z3615⟩,⟨⟨Z523,(R (R Z5276 u22 22) u127 127),Z523,Z523⟩,⟨(R u65 Z1692 65),(R (R Z5841 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u99 99),(R (R Z6846 u28 28) u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5424 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6192,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7393 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4800,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1127 u118 118),(R (R Z5586 u93 93) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6498,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3390,(R Z7772 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z334,(R Z4984 u78 78),Z334,Z334⟩,⟨(R Z1391 u92 92),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2418,(R Z6650 u99 99),Z2418,Z2418⟩,Z3663⟩,⟨⟨(R u80 Z577 80),(R Z5313 u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1760,Z5964,Z1760,Z1760⟩,⟨Z2764,Z6876,Z2764,Z2764⟩,(R (R (R Z4100 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5448 u50 50) u114 114),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1954,Z6264,Z1954,Z1954⟩,⟨(R u121 Z3060 121),(R (R Z7594 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4518 u38 38)⟩⟩,⟨⟨⟨Z163,(R (R Z4843 u50 50) u114 114),Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z5624 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),(R (R Z6536 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3489,(R Z7798 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5047 u53 53) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,Z5772,Z1560,Z1560⟩,⟨Z2454,(R Z6694 u108 108),Z2454,Z2454⟩,Z3729⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5340,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7027 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4240 u22 22) u53 53)⟩,⟨⟨(R u84 Z947 84),Z5486,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R Z6374 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R (R Z7649 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4675 u50 50) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5517 u53 53) u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2058,Z6432,Z2058,Z2058⟩,⟨Z3318,(R (R Z7738 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4883 u50 50) u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1265 121),Z5665,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,Z6580,Z2262,Z2262⟩,⟨Z3572,(R Z7850 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R Z5245 u22 22),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R u80 Z1640 80),(R (R Z5817 u50 50) u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2619,(R Z6814 u108 108),Z2619,Z2619⟩,Z3854⟩,⟨⟨(R u80 Z794 80),(R Z5396 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1857,(R Z6074 u99 99),Z1857,Z1857⟩,⟨(R u121 Z2954 121),(R Z7289 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4774 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R Z5561 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2112 121),Z6470,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4951 u78 78) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,Z5691,Z1355,Z1355⟩,⟨(R u126 Z2377 126),Z6622,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3620⟩,⟨⟨Z535,(R (R Z5284 u22 22) u127 127),Z535,Z535⟩,⟨(R u65 Z1704 65),(R Z5852 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2671 56),Z6851,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3886⟩,⟨⟨(R u65 Z843 65),(R Z5429 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6204,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7532 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4408 u53 53) u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4814 u93 93),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1135 7),(R Z5597 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,(R Z6508 u99 99),Z2189,Z2189⟩,⟨Z3428,(R Z7777 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,Z6662,Z2429,Z2429⟩,Z3690⟩,⟨⟨Z606,Z5325,Z606,Z606⟩,⟨(R Z1764 u114 114),Z5978,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2770 u118 118),Z6926,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4196 u22 22)⟩,⟨⟨(R u84 Z901 84),(R Z5456 u38 38),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7601 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4554⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1172 71),(R Z5631 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,(R (R Z6546 u28 28) u92 92),Z2246,Z2246⟩,⟨Z3500,(R Z7813 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5197 u22 22) u38 38),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1584,(R (R Z5777 u50 50) u114 114),Z1584,Z1584⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6704,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u7 Z720 7),Z5345,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z6020,Z1825,Z1825⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7217 u28 28) u92 92),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4254⟩,⟨⟨Z958,(R (R Z5494 u50 50) u114 114),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6390,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4687 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5526 u50 50) u93 93) u114 114),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2071,Z6440,Z2071,Z2071⟩,⟨Z3322,(R (R Z7743 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4890 u50 50) u53 53) u114 114),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5671 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6590,Z2310,Z2310⟩,Z3591⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z5256 u22 22),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨(R u80 Z1652 80),(R (R Z5826 u50 50) u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2640,Z6838,Z2640,Z2640⟩,Z3861⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5404 u50 50) u53 53) u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6092,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2958 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4779 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z5571 u93 93) u127 127),Z1110,Z1110⟩,⟨(R u121 Z2121 121),Z6482,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4960 u50 50) u78 78) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5696 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),(R Z6632 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨Z543,(R (R (R Z5298 u22 22) u50 50) u114 114),Z543,Z543⟩,⟨Z1739,(R (R (R Z5858 u50 50) u53 53) u114 114),Z1739,Z1739⟩,⟨Z2700,(R Z6856 u99 99),Z2700,Z2700⟩,Z4010⟩,⟨⟨(R u65 Z851 65),Z5434,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z6222,Z1911,Z1911⟩,⟨(R u57 Z3030 57),(R (R Z7568 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4822 u53 53) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5607 u38 38) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z6520 u108 108),Z2204,Z2204⟩,⟨Z3437,(R Z7781 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5023 u50 50) u78 78) u114 114),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1539 126),(R (R Z5755 u50 50) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2438,(R Z6676 u108 108),Z2438,Z2438⟩,Z3708⟩,⟨⟨Z625,(R (R Z5329 u38 38) u93 93),Z625,Z625⟩,⟨Z1787,(R (R Z5990 u28 28) u92 92),Z1787,Z1787⟩,⟨(R u56 Z2834 56),(R Z6988 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4214 u22 22)⟩,⟨⟨Z917,Z5473,Z917,Z917⟩,⟨(R Z1973 u118 118),Z6354,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3102,(R (R Z7614 u99 99) u108 108),Z3102,Z3102⟩,(R (R Z4566 u50 50) u114 114)⟩⟩,⟨⟨⟨Z189,(R Z4864 u53 53),Z189,Z189⟩,⟨(R u56 Z1202 56),(R (R Z5638 u50 50) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2250,(R (R (R Z6554 u28 28) u92 92) u108 108),Z2250,Z2250⟩,⟨Z3506,(R Z7825 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5794,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2489 80),Z6712,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3754⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5351 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1829,Z6028,Z1829,Z1829⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z7252 u28 28) u92 92),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4289 u50 50) u114 114)⟩,⟨⟨(R u84 Z1000 84),(R Z5499 u53 53),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2012 71),Z6400,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R (R Z7696 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4627 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4692 u50 50) u114 114) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R (R (R Z5538 u38 38) u53 53) u93 93),Z1056,Z1056⟩,⟨(R Z2079 u120 120),Z6452,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3333,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z305 7),(R Z4899 u53 53),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5676 u53 53),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6598,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z515,(R Z5270 u22 22),Z515,Z515⟩,⟨(R u1 Z1666 1),(R (R Z5834 u53 53) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R (R Z6842 u28 28) u92 92),Z2657,Z2657⟩,Z3866⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z5418 u93 93),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨(R Z1870 u108 108),Z6172,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2962 121),(R (R Z7360 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4791,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R (R (R Z5576 u50 50) u93 93) u114 114) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z6490,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7767 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,(R (R Z5704 u53 53) u127 127),Z1385,Z1385⟩,⟨Z2402,(R Z6642 u99 99),Z2402,Z2402⟩,Z3649⟩,⟨⟨Z555,(R (R Z5303 u22 22) u53 53),Z555,Z555⟩,⟨Z1751,(R (R Z5865 u53 53) u127 127),Z1751,Z1751⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6864 u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,(R (R Z4056 u22 22) u78 78)⟩,⟨⟨Z859,Z5438,Z859,Z859⟩,⟨Z1921,Z6248,Z1921,Z1921⟩,⟨(R u121 Z3047 121),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4837 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5613 u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6528,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3452,(R Z7792 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R Z5762 u50 50) u114 114),Z1553,Z1553⟩,⟨(R Z2450 u127 127),Z6684,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3716⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5334 u50 50) u93 93) u114 114),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6999 u28 28) u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4224 u22 22)⟩,⟨⟨(R Z942 u20 20),(R Z5480 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R (R Z6362 u28 28) u92 92),Z1977,Z1977⟩,⟨(R (R Z3121 u92 92) u108 108),Z7630,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4869,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5643 u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2254,(R (R Z6562 u28 28) u92 92),Z2254,Z2254⟩,⟨Z3524,(R Z7831 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z5222 u22 22) u93 93),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨Z2507,(R (R Z6754 u28 28) u92 92),Z2507,Z2507⟩,Z3762⟩,⟨⟨(R u71 Z742 71),Z5374,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R u57 Z2940 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4294⟩,⟨⟨(R u84 Z1008 84),(R Z5509 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2023 71),Z6408,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7723 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4648 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31504 ok31504)
