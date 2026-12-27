import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 6051207677487115059220) (lf 57349)) (node (lf 87046200935750735069642768) (lf 131950724497520) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 981883680853688372) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130496974353940492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9740205143287027277830) (lf 1026904286984699928) (lf 7010483408616565243930) (lf 9740205143287027277830)) (node (lf 819750800901554310) (lf 1026904284635693080) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 8412724203990356328502) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 137999447556128) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 98965375664180) (lf 8781442903887011250214) (lf 1543675923)) (node (lf 12819226795) (lf 900805692481929244) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 9150566955237920948296) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 1103490773510832196) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 9060384844) (lf 13288407110) (lf 18143619751945)) (node (lf 135802505322647) (lf 900814488574951468) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 1080989262411497556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3408241) (lf 7010510426915794632724) (lf 1335429)) (node (lf 1008911880453062808) (lf 702645113209454616) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55530505183301) (lf 8412697181293080428596) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735147) (lf 1130500273425743892) (lf 8523735147) (lf 8523735147))) (node (node (lf 1400971) (lf 85767544340487) (lf 10335617050) (lf 1400971)) (node (lf 3154468899) (lf 963853891597418520) (lf 3154468899) (lf 3154468899)) (node (lf 5167996997) (lf 981890277923455040) (lf 5167996997) (lf 5167996997)) (node (lf 7986667575) (lf 1130507971215212582) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 909818391173873702) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 963856087936303132) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430036119) (lf 131948912214092) (lf 14430036119) (lf 14430036119)) (node (lf 3211535) (lf 138003608223824) (lf 3211535) (lf 3211535))) (node (node (lf 6107144219) (lf 136348502523980) (lf 909831585313407038) (lf 6107144219)) (node (lf 12685058221) (lf 981879282807242796) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 9150593986731289870426) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8043591147639215128600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953220) (lf 8412580088802280210486) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856716849) (lf 1130507970141470742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385035) (lf 94567060308012) (lf 10738073632) (lf 385035)) (node (lf 97318390292645) (lf 774704902915325980) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8855401031261475225664) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 1130525563669954602) (lf 2105581) (lf 2105581))) (node (node (lf 99516339658901) (lf 105558753935371) (lf 130853293113386) (lf 99516339658901)) (node (lf 1466419) (lf 1008892086894460956) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 1026943867054456908) (lf 136354475983000) (lf 136354475983000)) (node (lf 3162395) (lf 693629114774667272) (lf 3162395) (lf 3162395))) (node (node (lf 2214830101) (lf 136348502523988) (lf 108858631127110) (lf 2214830101)) (node (lf 69823216672815) (lf 1008900882987483180) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1117018059967381604) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7305631306099873546252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 810731504870522904) (lf 10066984982) (lf 13221666949)) (node (lf 12148121765) (lf 7896071238244798824472) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 100064014467126) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 1130512368456482842) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 819754097288069172) (lf 7305676355290286866468) (lf 2214731789)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 981894675969966152) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952513) (lf 16443326538) (lf 17248952513) (lf 17248952513))) (node (node (lf 84022336846697872777953286) (lf 109960491532360) (lf 8781541988576371720240) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 7084369473998944649260) (lf 99517816152213) (lf 99517816152213)) (node (lf 745557) (lf 1026938369496236116) (lf 745557) (lf 745557)) (node (lf 3162407) (lf 107761266884616) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 119856096591962) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 819754096684089396) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449894983) (lf 16442785800) (lf 7449894983) (lf 7449894983)) (node (lf 3391829) (lf 8781415867995595816972) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3359079) (lf 84672327663636) (lf 548869)) (node (lf 87046201075363972785569808) (lf 6715317487938654404632) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 1080962874132234292) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 1130507969470382092) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10268844169) (lf 83571944439832) (lf 91269800181786) (lf 10268844169)) (node (lf 11879620745) (lf 83571340050456) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 1080963973644107830) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 16443015204) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 864791193341919286) (lf 111061815083046) (lf 1812127763)) (node (lf 16040583343) (lf 8265042150715703230492) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 9150611991234194735176) (lf 5704818709) (lf 5704818709)) (node (lf 3211529) (lf 134703462613062) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 117657073008716) (lf 14898937936) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 9150485875051465343020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658228184424395685918) (lf 136347495776340) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 999873890375827464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3359091) (lf 107762072190996) (lf 1335431)) (node (lf 2617548835) (lf 774702703892070424) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 8855464075059188760628) (lf 55531042021381) (lf 55531042021381)) (node (lf 8523735119) (lf 1130512368053829652) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 963856091224653852) (lf 882790194729222170) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 1008889887871205400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1080969471202000960) (lf 44535388872717) (lf 44535388872717)) (node (lf 136356019486902) (lf 137999850012710) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 29139004497941) (lf 1080963975187660854) (lf 1071947978161913894) (lf 29139004497941)) (node (lf 16174686383) (lf 85769021194268) (lf 16174686383) (lf 16174686383)) (node (lf 15101255881) (lf 1008923970718318668) (lf 15101255881) (lf 15101255881)) (node (lf 3326223) (lf 138003608305758) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 117656804573268) (lf 1071961172301643838) (lf 120407060603027)) (node (lf 1564735) (lf 1080958476085788716) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1026940570264436826) (lf 17248821471) (lf 17248821471)) (node (lf 3473729) (lf 675616916899020812) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 55528894341157) (lf 9150395792063801491480) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839118407) (lf 864791192469504054) (lf 5839118407) (lf 5839118407)) (node (lf 1657386792661942320) (lf 1130525562327777302) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187979) (lf 94567328809004) (lf 7305766425083811184672) (lf 1187979)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 981890280339488832) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 16845766704) (lf 1941693) (lf 1941693))) (node (node (lf 702645114753925252) (lf 981890281211904064) (lf 7453376411968333201450) (lf 702645114753925252)) (node (lf 417811) (lf 9150666010240467468316) (lf 417811) (lf 417811)) (node (lf 6376087627) (lf 123153758814284) (lf 6376087627) (lf 6376087627)) (node (lf 3293467) (lf 7305631303900850290696) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638235) (lf 8456405003) (lf 1071965570348154950) (lf 103914654638235)) (node (lf 12886466742) (lf 1080958476085968940) (lf 12886466742) (lf 12886466742)) (node (lf 1603336999258325028) (lf 1117024657037197418) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293515) (lf 8781370831999322030092) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 900803497686532120) (lf 7453340372176197894166) (lf 188423)) (node (lf 15369412773) (lf 864774698452910104) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1026920777310175286) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 137999044902938) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 98965106819124) (lf 7010555471708161441828) (lf 3288473609)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 1080973869248512072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 16846143582) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 963880277192015879) (lf 111063425695806) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 8043600165833586163756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794701) (lf 1008926169741606996) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 9127657480) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 7896071253637961613364) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400238713250562086) (lf 1103490769484300296) (lf 13208400238713250562086) (lf 13208400238713250562086)) (node (lf 3424599) (lf 104463000387596) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 6125039689778361270292) (lf 548875)) (node (lf 106113677893777) (lf 702645110390882328) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 981883680853753908) (lf 15235342531) (lf 15235342531)) (node (lf 131957302001836) (lf 1130525561656688652) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7379382255801213173892) (lf 810733703893778460) (lf 8781415875692177211418) (lf 7379382255801213173892)) (node (lf 11141415048) (lf 83569997938712) (lf 11141415048) (lf 11141415048)) (node (lf 119860593516738) (lf 900825483691229248) (lf 119860593516738) (lf 119860593516738)) (node (lf 991351) (lf 137999715794980) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 100060658843659) (lf 130853024677926) (lf 10403094675)) (node (lf 35737416605713) (lf 963856087936237596) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672326) (lf 109959619362888) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 138001997692998) (lf 3326217) (lf 3326217))) (node (node (lf 10268893321) (lf 125351037075467) (lf 130856782774366) (lf 10268893321)) (node (lf 4228210715) (lf 981879282807177260) (lf 4228210715) (lf 4228210715)) (node (lf 123710025162959) (lf 136347898544212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3539315) (lf 122055723565076) (lf 1597579)) (node (lf 3422904355) (lf 9150359763266782461976) (lf 3422904355) (lf 3422904355)) (node (lf 97926681115943860034904068) (lf 98964503085108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16108085422) (lf 1130488178931875862) (lf 16108085422) (lf 16108085422))) (node (node (lf 81000834017453136196747268) (lf 1026906486007955484) (lf 84669375315994) (lf 81000834017453136196747268)) (node (lf 95668988559498) (lf 1026904286380720152) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 981890277923520576) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 1130534359494672422) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801155093) (lf 100064887291958) (lf 7010555475006696325162) (lf 46732801155093)) (node (lf 16174686381) (lf 8043744272225569259548) (lf 16174686381) (lf 16174686381)) (node (lf 14430052505) (lf 1117010363385823308) (lf 14430052505) (lf 14430052505)) (node (lf 3277077) (lf 7010393326728413020168) (lf 3277077) (lf 3277077))) (node (node (lf 119857170497674) (lf 123154362794068) (lf 909834883848290372) (lf 119857170497674)) (node (lf 8523358271) (lf 8855401020266358947884) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 1026943867457142880) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 6272586616372495335436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 720658409120333846) (lf 9463472261)) (node (lf 10773348927599370608674) (lf 819738700165857304) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118211393167559) (lf 100061195894838) (lf 118211393167559) (lf 118211393167559)) (node (lf 140753663541484) (lf 1130493676758532122) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433739) (lf 1008900883859898412) (lf 891800694129475616) (lf 1433739)) (node (lf 103915460010125) (lf 8043591149838238384156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998051014) (lf 8855464081656258527296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1720444884563640382) (lf 138000521101360) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810733705035423876) (lf 105560230330375) (lf 8781559999676346351658) (lf 810733705035423876)) (node (lf 12282388643) (lf 7379508371979579588652) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 125352782102604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 91268592222216) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638229) (lf 1117010364392734806) (lf 122052770775120) (lf 103914654638229)) (node (lf 1581121) (lf 1116987274044571692) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1130480481410842632) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211601) (lf 91268860657676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 83571944095768) (lf 7453367393773962166294) (lf 1237127)) (node (lf 125906229436549) (lf 900803493995544600) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 8043744286519220420662) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 1130500274231050272) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 98961684070411) (lf 7305766427282834440228) (lf 5436219409)) (node (lf 4228243495) (lf 864776895462899740) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 981894675970031688) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 1130511271360757822) (lf 3252619) (lf 3252619))) (node (node (lf 963853893275631750) (lf 1008916277022687304) (lf 130854635290686) (lf 963853893275631750)) (node (lf 34638307581975) (lf 864785691555921964) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 1117012562409111636) (lf 630813) (lf 630813)) (node (lf 3260715) (lf 7453340364479616499720) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 1117018060974129252) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231151776) (lf 900818886621462580) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121098345) (lf 137997836943368) (lf 8121098345) (lf 8121098345)) (node (lf 3211615) (lf 9395896332) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 7305631310497920057364) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 8412417942723020161048) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1080962874132299828) (lf 1613893) (lf 1613893)) (node (lf 62129856929871) (lf 1130488178797658132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 900805696441352220) (lf 108861986488346) (lf 352267)) (node (lf 3154485291) (lf 8043744270026546003992) (lf 3154485291) (lf 3154485291)) (node (lf 981897982089117834) (lf 8265042170506912530496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 1130496976098770982) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 100064886947894) (lf 7453376409769309945894) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 85769021128732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 119852807913548) (lf 14430134423) (lf 14430134423)) (node (lf 3260685) (lf 1130525565817438282) (lf 3260685) (lf 3260685))) (node (node (lf 10805780617) (lf 131948912148487) (lf 882809987549134910) (lf 10805780617)) (node (lf 172626681348122) (lf 1080958476085723180) (lf 172626681348122) (lf 172626681348122)) (node (lf 123160269373646) (lf 8855419057754612645974) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 7305577262904345001996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 855765300040679444) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 7379508360984463310872) (lf 15235063971) (lf 15235063971)) (node (lf 109964384813188) (lf 864791189114060854) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040706222) (lf 1130496975025029142) (lf 16040706222) (lf 16040706222))) (node (node (lf 774698310208405636) (lf 1116978478823964700) (lf 765699902952259616) (lf 774698310208405636)) (node (lf 24741897609229) (lf 1116976278928293912) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1080969471202066496) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 1130511270018580522) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657363) (lf 105558217064455) (lf 104465013653546) (lf 86321931657363)) (node (lf 16174817457) (lf 981870489130188828) (lf 16174817457) (lf 16174817457)) (node (lf 16711950489) (lf 119853881704524) (lf 16711950489) (lf 16711950489)) (node (lf 3277079) (lf 8191029983444245594120) (lf 3277079) (lf 3277079))) (node (node (lf 2214830107) (lf 125353654517844) (lf 1071964470836527172) (lf 2214830107)) (node (lf 4228309039) (lf 8412724198492798189612) (lf 4228309039) (lf 4228309039)) (node (lf 876643) (lf 1080987063388291168) (lf 876643) (lf 876643)) (node (lf 3211591) (lf 8781343810401557757964) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 9060384779) (lf 8191120063133374562326) (lf 10000375941)) (node (lf 12148056227) (lf 8855256894083166552088) (lf 12148056227) (lf 12148056227)) (node (lf 963880284776317062) (lf 1026920777310109750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140753663541424) (lf 16442933274) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 91270471270436) (lf 1695919)) (node (lf 8707655931444491223180) (lf 8855247889082935050268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1080969472141819968) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018097) (lf 16845881406) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238650343447) (lf 105562445430848) (lf 108863462883376) (lf 30238650343447)) (node (lf 169328347856932) (lf 8412526040109193527340) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126021967331803290) (lf 1117024657037197388) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195173) (lf 7305676339897124077576) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228684) (lf 119856096428122) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 819754093865517108) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820014244) (lf 1130493675550572552) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342673) (lf 7010528436916257636364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 981868290979348504) (lf 82470352060438) (lf 9739988966106397196292)) (node (lf 3691372583) (lf 900803496814116888) (lf 3691372583) (lf 3691372583)) (node (lf 13490512009) (lf 8412697182392592056374) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 1130512368859136032) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 981883684142137396) (lf 7453250308979743342630) (lf 10805715081)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1080973869248577608) (lf 14698602707) (lf 14698602707)) (node (lf 3326211) (lf 1130525565012131902) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 1117002668079775816) (lf 13154189380) (lf 1253401)) (node (lf 105015642841255) (lf 8412580083304722071596) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 1080987063388209236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 7305793433487435923464) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 136348770959466) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8855337974269622157364) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1130488178260787212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342687) (lf 855760900383555596) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 82473304375316) (lf 90117)) (node (lf 87046201075363972919820312) (lf 136348771008632) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5570650179) (lf 1008905279020564532) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098570) (lf 1130500272888872972) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731907717) (lf 1080947482513244184) (lf 7305631313796454940698) (lf 9731907717)) (node (lf 11879637157) (lf 83569997873176) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1008906379203444790) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 1130534359092019232) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 864791188308672519) (lf 104464745218086) (lf 1812111379)) (node (lf 16040452267) (lf 900805693018800156) (lf 16040452267) (lf 16040452267)) (node (lf 5704933445) (lf 981894678385999944) (lf 5704933445) (lf 5704933445)) (node (lf 3547567) (lf 134703328395332) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685140) (lf 5637767179) (lf 130855172161606) (lf 1261025489527685140)) (node (lf 855784546461073558) (lf 900814489111822380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418591) (lf 1117018059967332436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326257) (lf 891787499989942280) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3441009) (lf 93468420816916) (lf 1597573)) (node (lf 1008911880453062800) (lf 6641602569237720039448) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042054213) (lf 981883681927544884) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960527) (lf 16442884116) (lf 7449960527) (lf 7449960527))) (node (node (lf 1663115) (lf 85770967351324) (lf 7305766421785276301338) (lf 1663115)) (node (lf 7181033515) (lf 8265123213309972791320) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 1103490771497566246) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 8781559997477323096102) (lf 1220629)) (node (lf 11879702701) (lf 981870486714220572) (lf 11879702701) (lf 11879702701)) (node (lf 16577650839) (lf 136347495596108) (lf 16577650839) (lf 16577650839)) (node (lf 3244303) (lf 16442523728) (lf 3244303) (lf 3244303))) (node (node (lf 6107160603) (lf 136347495530507) (lf 8781560010671462629438) (lf 6107160603)) (node (lf 12685058205) (lf 1008900880974118956) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 1008926171754922074) (lf 6510338081) (lf 6510338081)) (node (lf 3375425) (lf 7305586270103599759372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 84672461881366) (lf 4630585349)) (node (lf 1351717) (lf 8412526029114077249560) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 864791191127326774) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 1130512368188047382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385055) (lf 94563100622859) (lf 122056528871456) (lf 385055)) (node (lf 97318390292621) (lf 774704903452196892) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 963875881829974080) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 134701583761450) (lf 2105533) (lf 2105533))) (node (node (lf 99516071190661) (lf 105562445086784) (lf 855777394668585002) (lf 99516071190661)) (node (lf 3691421747) (lf 1026906485403975708) (lf 3691421747) (lf 3691421747)) (node (lf 136353804779672) (lf 123152416637004) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195163) (lf 693629116385280008) (lf 3195163) (lf 3195163))) (node (node (lf 2214830093) (lf 136347495596043) (lf 1071965570347958342) (lf 2214830093)) (node (lf 69823216672799) (lf 1026915280154820652) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 125352782151780) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 7453205258689818394636) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 810731505138958360) (lf 122055857782806) (lf 13221798021)) (node (lf 11611185285) (lf 8043645190834743672856) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 963870381587464246) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 900818886352863239) (lf 765702103586127908) (lf 3288473613)) (node (lf 3288719403) (lf 819740899189112860) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1008916274136842312) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 16845979722) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517438318590189256710) (lf 109960223162440) (lf 1071953475720249392) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 7379517379178834346028) (lf 103915996881045) (lf 103915996881045)) (node (lf 745549) (lf 117654858416212) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 108860778528776) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 1026943869671735392) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 7379562419573154644020) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449665575) (lf 16845438984) (lf 7449665575) (lf 7449665575)) (node (lf 3490133) (lf 96766418878476) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286727) (lf 3424615) (lf 7010456383720266088468) (lf 286727)) (node (lf 88521223381137) (lf 7084252369413516525592) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235326147) (lf 1116991671688069172) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 1130512367516958732) (lf 16175177957) (lf 16175177957))) (node (node (lf 110511187435657) (lf 83572212875288) (lf 7010510430214329516058) (lf 110511187435657)) (node (lf 96768164659336) (lf 963853888913047576) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385855918090) (lf 100064014712886) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007221) (lf 16845668388) (lf 2007221) (lf 2007221))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 11140726822) (lf 5570224147)) (node (lf 1450033) (lf 8855337961075482624028) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1026930674659786824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 138001997496390) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 119856096297036) (lf 852048) (lf 10268893333)) (node (lf 1107989974220062870) (lf 900814491930394668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658223678075989245982) (lf 8456585300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 74773770665992) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3391859) (lf 108861583835156) (lf 1597575)) (node (lf 2885984291) (lf 774702704428941336) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 9150611980239078457396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735087) (lf 1130514567077117972) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 963856091493089308) (lf 882790196339834906) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 1026904285038542872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448781) (lf 1116998268757835840) (lf 5436448781) (lf 5436448781)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 1116992772206690358) (lf 8781650069469870669862) (lf 46731190542357)) (node (lf 132504104607919) (lf 1080949679992766492) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950551) (lf 1026938369496236108) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 1130534363252768862) (lf 3178773) (lf 3178773))) (node (node (lf 85772310036618) (lf 117653516222475) (lf 891820483728162884) (lf 85772310036618)) (node (lf 4362592311) (lf 1116987273641623596) (lf 4362592311) (lf 4362592311)) (node (lf 15101321377) (lf 1080983764853407834) (lf 15101321377) (lf 15101321377)) (node (lf 3522881) (lf 8781325796003048243212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 87970996813846) (lf 2483200005)) (node (lf 55528357404677) (lf 810731504266543128) (lf 55528357404677) (lf 55528357404677)) (node (lf 98530627489893313900199942) (lf 900819986133090358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792259289136) (lf 137998776467478) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187975) (lf 963864887317676076) (lf 7453340377673756033056) (lf 1187975)) (node (lf 97318390243469) (lf 7379508363183486566428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 8855446067257749012544) (lf 14966972615) (lf 14966972615)) (node (lf 1153058959936815292) (lf 1130507971886301232) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 810733705035423890) (lf 1008911876090232843) (lf 891806190077001770) (lf 810733705035423890)) (node (lf 12282405043) (lf 1080949680932519964) (lf 12282405043) (lf 12282405043)) (node (lf 6376087579) (lf 125351439925324) (lf 6376087579) (lf 6376087579)) (node (lf 3326235) (lf 8191075019440519381000) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 981902375839809622) (lf 111057654382666) (lf 86322065875085)) (node (lf 12886466734) (lf 94566456573996) (lf 12886466734) (lf 12886466734)) (node (lf 1603338648727093284) (lf 131949851967594) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342667) (lf 90169349013516) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 83571944030232) (lf 855766397941694486) (lf 319495)) (node (lf 15369281669) (lf 8855301930079440338968) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 100062672355382) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 1130534358689366042) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 98961147199499) (lf 792723701350400036) (lf 5435957257)) (node (lf 3154468903) (lf 8855256896282189807644) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1117002666804346952) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 2007144) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 963880280480464968) (lf 12751339582) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 819749697295401004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794653) (lf 1026940568519524436) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 130851011411976) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 123154631475296) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 8043645206227906461748) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584161893) (lf 1130514566271811592) (lf 7584161893) (lf 7584161893)) (node (lf 3490135) (lf 107761535320076) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 6272613642368306118676) (lf 286739)) (node (lf 123705863938193) (lf 7895909108658213191704) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 1008905279020630068) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 134699570495500) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 810733698323546123) (lf 7010555466210603302938) (lf 1138699)) (node (lf 11812520072) (lf 1080947480969510936) (lf 11812520072) (lf 11812520072)) (node (lf 113263322349706) (lf 900825484228100160) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 1130525563267301412) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 100064886882358) (lf 7231979452087373643814) (lf 12013707411)) (node (lf 62126769446957) (lf 981870486714155036) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 9150666034429723279432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 1103512763877933126) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 125353654517836) (lf 15972810856) (lf 88520954912905)) (node (lf 172627486720042) (lf 1008900880974053420) (lf 172627486720042) (lf 172627486720042)) (node (lf 122610245099727) (lf 8265123247394833252438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 6272559594774731063308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3252619) (lf 9932963860) (lf 1335443)) (node (lf 11208532131) (lf 774702707247513624) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 9150666023434607001652) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436039342) (lf 1130491477466808342) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293049477) (lf 1026906486276390940) (lf 8781650062872800903194) (lf 95118293049477)) (node (lf 1417261) (lf 1116976278525526040) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1008911876090396736) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 1130500274902138922) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801187861) (lf 900825487650652224) (lf 7305703380186586021930) (lf 46732801187861)) (node (lf 132504104607917) (lf 8855401011470265925660) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 117656200593484) (lf 16711868569) (lf 16711868569)) (node (lf 3162391) (lf 81372987424776) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 123154631229524) (lf 999906875724660804) (lf 1286173)) (node (lf 35738356211743) (lf 981879283881033772) (lf 35738356211743) (lf 35738356211743)) (node (lf 827491) (lf 8855464099248444571744) (lf 827491) (lf 827491)) (node (lf 3227973) (lf 84671790792716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8191075027137100775446) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 819738700702728216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151171) (lf 963870381587398710) (lf 118211393151171) (lf 118211393151171)) (node (lf 1153054011731837104) (lf 1130494776270176282) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695883) (lf 94565113888779) (lf 8781559994178788212768) (lf 1695883)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 1026926276613275712) (lf 62127843434573) (lf 62127843434573)) (node (lf 1720444884563509310) (lf 1130525564072607792) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 105562445267008) (lf 1071950177185169450) (lf 1237015)) (node (lf 12282388627) (lf 810742496027377708) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 131948912394316) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7010510420318724866056) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 1008926172627337306) (lf 130849266532432) (lf 103914654638221)) (node (lf 35738356162593) (lf 7084369478396991160372) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 1130484879457419272) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244369) (lf 7305658327697637818380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 83568521052171) (lf 882787995705966614) (lf 1368199)) (node (lf 8412526040113556504708) (lf 8043681219631762702360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 8412679167994082541622) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023651) (lf 16442982432) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 98965375320116) (lf 93469628776486) (lf 9731940489)) (node (lf 7449468967) (lf 864776895999770652) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 1008916274136907848) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 1130512370872401982) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 1026930675263766600) (lf 108864805060676) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 864785692092792876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839366270349736509468) (lf 119855223881812) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309867) (lf 855758701360300040) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 900818887158333492) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584161865) (lf 1130534357481406472) (lf 7584161865) (lf 7584161865)) (node (lf 3244383) (lf 9396092940) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 720657311219318804) (lf 1106053)) (node (lf 123708011454609) (lf 702645111867277336) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530236715075) (lf 1116991671688134708) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523751535) (lf 1130491477332590612) (lf 8523751535) (lf 8523751535))) (node (node (lf 614411) (lf 900805696709787676) (lf 111061009776666) (lf 614411)) (node (lf 58827026571307) (lf 8265105198911463276568) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 900825487046672448) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 891803991053746214) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 1080949679992700956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038151) (lf 123151745450060) (lf 14967038151) (lf 14967038151)) (node (lf 3293453) (lf 134703731245130) (lf 3293453) (lf 3293453))) (node (node (lf 720660063086346376) (lf 131948912148491) (lf 891817185193279550) (lf 720660063086346376)) (node (lf 12953559221) (lf 1116987273641558060) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340878) (lf 981902374967394390) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440955) (lf 5682272791614206427148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1071938082557460500) (lf 1089541)) (node (lf 11476983971) (lf 810731500911099928) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 864791189650931766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974385) (lf 1130500273559961622) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523466) (lf 819749699241558060) (lf 104464342564896) (lf 774704907479523466)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1116998268757901376) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 1130512369530224682) (lf 2056429) (lf 2056429))) (node (node (lf 99516071190675) (lf 105562176585792) (lf 108863060230186) (lf 99516071190675)) (node (lf 16174686353) (lf 8412724189696705167388) (lf 16174686353) (lf 16174686353)) (node (lf 16711753881) (lf 1080983764853276748) (lf 16711753881) (lf 16711753881)) (node (lf 3293463) (lf 6125012661583527231496) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 7114227723) (lf 909835983359918150) (lf 15944730714125)) (node (lf 4228309023) (lf 1008900881645305900) (lf 4228309023) (lf 4228309023)) (node (lf 15369789635) (lf 123153758896224) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 6272613637970259607564) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 702645113813434392) (lf 104463671476246) (lf 11074117765)) (node (lf 15369281699) (lf 819738703521300504) (lf 15369281699) (lf 15369281699)) (node (lf 963883583378350214) (lf 100062672289846) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140753663525040) (lf 16845586458) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 927837190414745734) (lf 1116987274916986924) (lf 7010510435711887654948) (lf 927837190414745734)) (node (lf 8707709976289488486540) (lf 9150395794262824747036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1116998269160849472) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018081) (lf 16443277380) (lf 17249018081) (lf 17249018081))) (node (node (lf 47830836387863) (lf 109956263641095) (lf 11812012080) (lf 47830836387863)) (node (lf 169328347856916) (lf 8855247897879028072492) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126020317460381850) (lf 131949851967564) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227941) (lf 7453250292487068925960) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 1080983766665396314) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047604256) (lf 7896026217641687826484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449944135) (lf 1130494775062216712) (lf 7449944135) (lf 7449944135)) (node (lf 3277139) (lf 7305676342096147333132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760533807327459983364) (lf 1008889888475185176) (lf 6125039693076896153626) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 83568521478168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 981884781439172662) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 1130514567882424352) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 1080962875944468532) (lf 8781415882289246978086) (lf 11879456905)) (node (lf 12819243183) (lf 864776897476165660) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1117002666804412488) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 138001460822078) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 109960223506504) (lf 111063962566726) (lf 18143619768341)) (node (lf 105015642841239) (lf 864785693569187884) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034719) (lf 1117015860944044116) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 7453367386077380771848) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 9329164394) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 900818889976905780) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1130491476795719692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 891789699013197836) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 6125012668180596998164) (lf 155653)) (node (lf 87046201075363972919820304) (lf 6346382606463792283672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 1026919677798481972) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 16442818572) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10268778629) (lf 1116976279532273688) (lf 720660608143589402) (lf 10268778629)) (node (lf 11208532105) (lf 1080947480969445400) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 8855446061760190873654) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 1130494776941264932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 864791193073483830) (lf 107763280150566) (lf 3422724115)) (node (lf 12819226791) (lf 7896107269240841109532) (lf 12819226791) (lf 12819226791)) (node (lf 5704933397) (lf 1026930673317609544) (lf 5704933397) (lf 5704933397)) (node (lf 3383707) (lf 134703328591940) (lf 3383707) (lf 3383707))) (node (node (lf 1261021641035644936) (lf 9328820300) (lf 13556645962) (lf 1261021641035644936)) (node (lf 1107989974220161190) (lf 8043681230626878980140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 125352782102612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 909801896888844296) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3457393) (lf 96766955749396) (lf 1138823)) (node (lf 1008911880453030032) (lf 6715389545532692463640) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55531042086981) (lf 8855419039062914973748) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960495) (lf 16845537300) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 85767544340491) (lf 8191210137324945391642) (lf 1155085)) (node (lf 7181000739) (lf 9150566928849641881624) (lf 7181000739) (lf 7181000739)) (node (lf 5167996941) (lf 1026926274868248640) (lf 5167996941) (lf 5167996941)) (node (lf 16712130743) (lf 1130512369261789222) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029715) (lf 1026920779927552054) (lf 999890383050244134) (lf 29138736029715)) (node (lf 132503030849709) (lf 1008892084881096732) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 8456405068) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 16845176912) (lf 3260687) (lf 3260687))) (node (node (lf 6107127827) (lf 136348770959436) (lf 104460584615998) (lf 6107127827)) (node (lf 12684992669) (lf 1026915279752036396) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 1026940568922259546) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 7453160222693544607756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7010456384819777716246) (lf 1409392645)) (node (lf 55528357404707) (lf 810731502924365848) (lf 55528357404707) (lf 55528357404707)) (node (lf 5839069255) (lf 8855301946572114755638) (lf 5839069255) (lf 5839069255)) (node (lf 1657386792662138960) (lf 1130514567211335702) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647199) (lf 94567328743468) (lf 10738270240) (lf 647199)) (node (lf 130304007577771) (lf 8043555121041219354652) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 138000118644778) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626117) (lf 963875882433953856) (lf 8781505956480817807402) (lf 99516339626117)) (node (lf 434227) (lf 1080949679992946716) (lf 434227) (lf 434227)) (node (lf 136354475868312) (lf 1080987063388209228) (lf 136354475868312) (lf 136354475868312)) (node (lf 3244315) (lf 6125039683181291503624) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 136348770959444) (lf 999907975907491910) (lf 88521223397525)) (node (lf 106115691372719) (lf 9150611975841031946284) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603338648727339076) (lf 9150666049822886068324) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 720652911562194956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 819738704125280280) (lf 10067181590) (lf 1105927)) (node (lf 15369347237) (lf 8265006119719660945432) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 981884780365381686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 137999044706330) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 900818890580885556) (lf 8781415881189735350308) (lf 5435957261)) (node (lf 3288719399) (lf 819740899725983772) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 1026930672914759752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1157561459784024256) (lf 2007120) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84023517546404981246148614) (lf 109956800512011) (lf 107764890763326) (lf 84023517546404981246148614)) (node (lf 1098981675319574692) (lf 819749695282135084) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 745501) (lf 1080981565829988436) (lf 745501) (lf 745501)) (node (lf 3260711) (lf 9127460872) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 123154631311456) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 864790089602433076) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012188328006) (lf 1130507969201946632) (lf 13208400242012188328006) (lf 13208400242012188328006)) (node (lf 3359063) (lf 7010555458514021908492) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3457383) (lf 7305604288900155785236) (lf 548871)) (node (lf 106113677893785) (lf 7379400274593406222360) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624729795) (lf 98964502839348) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 1130514566540247052) (lf 16175177901) (lf 16175177901))) (node (node (lf 13490069641) (lf 774704907143184412) (lf 7305658335394219212826) (lf 13490069641)) (node (lf 11812520100) (lf 981868287690965016) (lf 11812520100) (lf 11812520100)) (node (lf 99740291233317385788735498) (lf 1080963974583681078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 900819990360948790) (lf 122056931524646) (lf 5570256915)) (node (lf 35737416622125) (lf 900805695837372444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1080973869248757832) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 1130525565549002822) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 123154362794060) (lf 15972810832) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 94563637755948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 1117024657037197396) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522869) (lf 999873891047030792) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3424627) (lf 111060607123476) (lf 1204363)) (node (lf 3422855203) (lf 8412490000317058220056) (lf 3422855203) (lf 3422855203)) (node (lf 97926681079912863791333380) (lf 1026919679543509044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110621361578709332567638062) (lf 137998642053140) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 8781541976481743814682) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 8855464059666025971736) (lf 95669055742090) (lf 95669055742090)) (node (lf 12248998395249496195084) (lf 105561572606016) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307161192) (lf 137999850209318) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29138736029701) (lf 1116992772475125814) (lf 1071947978162110502) (lf 29138736029701)) (node (lf 12953460909) (lf 1116978477548601372) (lf 12953460909) (lf 12953460909)) (node (lf 15101255833) (lf 117654858416204) (lf 15101255833) (lf 15101255833)) (node (lf 3195157) (lf 134706147213416) (lf 3195157) (lf 3195157))) (node (node (lf 119857237680266) (lf 117657073008724) (lf 891820485338775620) (lf 119857237680266)) (node (lf 4362592303) (lf 94566456393772) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 119855224012890) (lf 17248821409) (lf 17248821409)) (node (lf 3547567) (lf 5903651734897633214476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 7010483406417541988374) (lf 4630683653)) (node (lf 55528894275589) (lf 7084369463003828371480) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 900819986669961270) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192107185) (lf 1130534358420930582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433745) (lf 981879282806915079) (lf 855771895499833376) (lf 1433745)) (node (lf 103915728511117) (lf 810733699934355484) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1008911878103760960) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 1130512369932877872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810731505810817156) (lf 1008911878976176192) (lf 891806191687614506) (lf 810731505810817156)) (node (lf 12148170915) (lf 1116978477951549468) (lf 12148170915) (lf 12148170915)) (node (lf 6107586587) (lf 1080989262411497548) (lf 6107586587) (lf 6107586587)) (node (lf 3178785) (lf 720650714149552136) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 1008923973335646294) (lf 8781650089261079969866) (lf 103914386186389)) (node (lf 105565935550638) (lf 9150666019036560490540) (lf 105565935550638) (lf 105565935550638)) (node (lf 130307497681093) (lf 136347898544234) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391821) (lf 7010501415318493364236) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 83567984181259) (lf 8191210135125922136086) (lf 581639)) (node (lf 125906229502117) (lf 864774699795087384) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1080963973643927606) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007251) (lf 1130494776672829472) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 98965375254580) (lf 104464611000356) (lf 3288604689)) (node (lf 4228243499) (lf 819740902544556060) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 109959619117128) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 16443621486) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 981894678989979720) (lf 122058542137406) (lf 118209782145171)) (node (lf 1098981675319459988) (lf 819749698637578284) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696397) (lf 119853881704532) (lf 696397) (lf 696397)) (node (lf 3195179) (lf 7231979435594699227144) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1080989263955099748) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 8265006135112823734324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8121032805) (lf 134699301863432) (lf 8121032805) (lf 8121032805)) (node (lf 3178845) (lf 108861046964236) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 87970862596116) (lf 548883)) (node (lf 123708011454621) (lf 8043483061248158040088) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 1026919677798547508) (lf 15235375299) (lf 15235375299)) (node (lf 7584211051) (lf 1130534357749841932) (lf 7584211051) (lf 7584211051))) (node (node (lf 106507) (lf 810733704162213916) (lf 8781442897289941483546) (lf 106507)) (node (lf 11812503688) (lf 1116976278525345816) (lf 11812503688) (lf 11812503688)) (node (lf 119860593516682) (lf 7896107289032050409536) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121147447) (lf 134701181108260) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 100064618512438) (lf 8191210143922015158310) (lf 14161191059)) (node (lf 62125695672337) (lf 1008892084881031196) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419007622332438) (lf 1080973870188331080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 1130534361642156102) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 7114162187) (lf 7305793463174249873470) (lf 10805780629)) (node (lf 172627486720026) (lf 1026915279751970860) (lf 172627486720026) (lf 172627486720026)) (node (lf 1008928926708973774) (lf 8412697199984778100822) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522871) (lf 81373255860236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3375481) (lf 130851816718356) (lf 1597587)) (node (lf 11476967587) (lf 6715425574329711493144) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 1080962875072053300) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436039342) (lf 1130493676490096662) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 6346382602072256233604) (lf 85771235967004) (lf 91270202834976) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 83571340296216) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1026926274868314176) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477940) (lf 16845717546) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83417800140907063963435012) (lf 900825483422728203) (lf 792726999885283370) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 8265123215508996046876) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950537) (lf 1008926169741606988) (lf 16711950537) (lf 16711950537)) (node (lf 3211543) (lf 82472499068936) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 125353386082388) (lf 107759119499332) (lf 18143888236565)) (node (lf 69823350956087) (lf 8855419034664868462636) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 7010456379322219577356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 91269531746326) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 7896026202248525037592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 981884780365316150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507124990128) (lf 1130496975293464602) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433735) (lf 94567328989228) (lf 1071944679627030560) (lf 1433735)) (node (lf 6936768500368374268044) (lf 8412526031313100505116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 1080969471202246720) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884026638398) (lf 1130534360165761072) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 30238247673875) (lf 1080969473014235200) (lf 1071950177185366058) (lf 30238247673875)) (node (lf 819754100241744018) (lf 810742496564248620) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126021967331868874) (lf 136347495776332) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326241) (lf 93467615510536) (lf 3326241) (lf 3326241))) (node (node (lf 720662262378037388) (lf 1026940568519524359) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 7379517383576880857140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099004218327990436) (lf 1130485978969063432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260753) (lf 8781397853597086302220) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 83572212531224) (lf 891795196571336726) (lf 1630343)) (node (lf 1368103) (lf 8412616101106624823320) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9150548930943806783542) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 16845635616) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 963869285364187188) (lf 7231889380094826070054) (lf 10805715085)) (node (lf 7449600047) (lf 7896071240443822080028) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 1026930672914825288) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 1130514569895690302) (lf 3293443) (lf 3293443))) (node (node (lf 963870386017198214) (lf 1080973870792310856) (lf 111063828348996) (lf 963870386017198214)) (node (lf 11437512784544503578646) (lf 7896071249239915102252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1026943867054456916) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 855758702970912776) (lf 3375405) (lf 3375405))) (node (node (lf 35736342749209) (lf 125353654730852) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8265042163909842763828) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121032777) (lf 1130484879725854732) (lf 8121032777) (lf 8121032777)) (node (lf 3277151) (lf 130851279847436) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 90169885884436) (lf 1138821)) (node (lf 864779649611399312) (lf 8855139800492854706200) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 55531042021443) (lf 98964502904884) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584210991) (lf 1130494775867523092) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155211) (lf 85767007469579) (lf 10335420442) (lf 1155211)) (node (lf 58826892337187) (lf 8412679151501408124952) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436448843) (lf 105558754033728) (lf 5436448843) (lf 5436448843)) (node (lf 974935) (lf 16443031590) (lf 974935) (lf 974935))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 891803992664358950) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 1116978477548535836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577716439) (lf 125351037141068) (lf 16577716439) (lf 16577716439)) (node (lf 3326221) (lf 138002266128458) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 131950724382796) (lf 8191246185913173721150) (lf 1269787)) (node (lf 12953559213) (lf 94566456328236) (lf 12953559213) (lf 12953559213)) (node (lf 122610177982670) (lf 1080981566769725526) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473723) (lf 5903633720499123699724) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3473785) (lf 5903651740395191353366) (lf 872488965)) (node (lf 12013887651) (lf 810731501447970840) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 7896071254737473241142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856913489) (lf 16442900502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 819749699509993516) (lf 108862389141536) (lf 774704907278172292)) (node (lf 1351106279510458380) (lf 6715389547731715719196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 105561572671552) (lf 7449731147) (lf 7449731147)) (node (lf 2056381) (lf 1130514568553513002) (lf 2056381) (lf 2056381))) (node (node (lf 99516339626131) (lf 105558753935367) (lf 11409162282) (lf 99516339626131)) (node (lf 132504104607889) (lf 1008892085552283676) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354475983048) (lf 1117012562409111628) (lf 136354475983048) (lf 136354475983048)) (node (lf 3326231) (lf 7010456377123196321800) (lf 3326231) (lf 3326231))) (node (node (lf 1946378261) (lf 131950455947348) (lf 8781560015069509140550) (lf 1946378261)) (node (lf 8523341879) (lf 8855446056262632734764) (lf 8523341879) (lf 8523341879)) (node (lf 15369789603) (lf 1080987064327864416) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 87970325725196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 702645114081869848) (lf 108861718052886) (lf 13221601413)) (node (lf 125905692565667) (lf 864774696439644184) (lf 125905692565667) (lf 125905692565667)) (node (lf 963883583311200390) (lf 1080963973643862070) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974947) (lf 1130507970409906202) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 94566456066055) (lf 93469494558756) (lf 1187857)) (node (lf 8707709974640019669132) (lf 810733703289798684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 109956800544840) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018049) (lf 16443293766) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832447000599) (lf 109960223096904) (lf 8191210149419573297200) (lf 47832447000599)) (node (lf 169328347742228) (lf 9150395803058917769260) (lf 169328347742228) (lf 169328347742228)) (node (lf 9224371956382669815962) (lf 136347898544204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260709) (lf 8781415865796572561416) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413179532) (lf 1117012563684425818) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1441187619047604256) (lf 8412535051706494795828) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449944103) (lf 1130496974085505032) (lf 7449944103) (lf 7449944103)) (node (lf 3342675) (lf 7453250294686092181516) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205138888510980100) (lf 1008889888743620632) (lf 6272613645666841002010) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 963853888912982040) (lf 12282290339) (lf 12282290339)) (node (lf 110514207752328) (lf 8855419040162426601526) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 137999447359520) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 96768163708966) (lf 11879587985)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 109959619182664) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 1103512763341062206) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 109960491941960) (lf 13288210502) (lf 13745439023113)) (node (lf 105015642742935) (lf 8855301941074556616748) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 123153758814292) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 8191237149027105013768) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 1117024658043895920) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 98961684267060) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642313) (lf 1130493675819008012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375461) (lf 8781541968785162420236) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 6272586620770541846548) (lf 286725)) (node (lf 87046201075363972919787536) (lf 6641530511643681980440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 98963160662068) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 16845471756) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13490004101) (lf 1116976279800709144) (lf 720660609754202138) (lf 13490004101)) (node (lf 11879637129) (lf 1116976278525280280) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 1026920779055136822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 1130496975964553252) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 864791188308672523) (lf 108862791794726) (lf 5570207763)) (node (lf 16040452263) (lf 8043681221830785957916) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8855464086054305038408) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 1130514570432561222) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 117656804573260) (lf 130855440597066) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 8265042159511796252716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105785658228184424664121374) (lf 131948912394324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 909801898499457032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3482023) (lf 104463537258516) (lf 1204359)) (node (lf 1335331) (lf 7084324427007554584600) (lf 1335331) (lf 1335331)) (node (lf 46734412128261) (lf 9150566944242804670516) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 85771235786780) (lf 8781505947684724785178) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 981868290106933272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448837) (lf 105560230428736) (lf 5436448837) (lf 5436448837)) (node (lf 16577650871) (lf 1130514568285077542) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 100064887128118) (lf 91266445082662) (lf 46732801122323)) (node (lf 12953460911) (lf 1026906483659014172) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 981902372551442508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 138004682096720) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 117653516222471) (lf 8781650082664010203198) (lf 85232590831888008332066826)) (node (lf 864795044384964764) (lf 94565114216492) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510223393) (lf 8855464095949909688410) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 675616915288408076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8191048005539336503318) (lf 2483134469)) (node (lf 55528894275619) (lf 8855247886883911794712) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839052867) (lf 9150449851752004452406) (lf 5839052867) (lf 5839052867)) (node (lf 1657386792662138928) (lf 137998776270870) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81605370723245044590002182) (lf 94563637493771) (lf 130852622024736) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 6715425576528734748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 981890278997311552) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 1130534359763107882) (lf 2007229) (lf 2007229))) (node (node (lf 6641530511650192507012) (lf 963875882702389312) (lf 7305793452179133595690) (lf 6641530511650192507012)) (node (lf 450611) (lf 85770363551772) (lf 450611) (lf 450611)) (node (lf 1794139) (lf 1117015860944044108) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 87970057289736) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 9060728916) (lf 8781650087062056714310) (lf 88521223397517)) (node (lf 105565935550638) (lf 1026915281496997932) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339044) (lf 1080989263351119972) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 720652913172807692) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 900803497418096664) (lf 130851950936086) (lf 73735)) (node (lf 12148056197) (lf 8412580072309605793816) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 1008906378532257846) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023669) (lf 1130525562596212762) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 900818890849321012) (lf 96768029491236) (lf 2214731785)) (node (lf 4228259887) (lf 8043600157037493141532) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 109958276939848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 2056272) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 109960491597896) (lf 108864402407486) (lf 84023517546408279781031942)) (node (lf 1098981675319574676) (lf 819749695819005996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794709) (lf 1117010363385823316) (lf 794709) (lf 794709)) (node (lf 3309863) (lf 122054918258696) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1080987065200279648) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 864790090139303988) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012188327974) (lf 1103489669972656136) (lf 13208400242012188327974) (lf 13208400242012188327974)) (node (lf 3408215) (lf 792710507210866700) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 8781343814799604269076) (lf 155659)) (node (lf 123705863938201) (lf 702645109854011416) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161600707) (lf 963869282075836468) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 137998105182220) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490135177) (lf 810733698323546119) (lf 8781397861293667696666) (lf 13490135177)) (node (lf 96768164659336) (lf 1026904284635758616) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 1116992771602710582) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523817079) (lf 1130514568150859812) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 100064618446902) (lf 11140923430) (lf 10134659219)) (node (lf 62126769446959) (lf 85767544733724) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 1117002666804592712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 134703462809670) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 123154631229516) (lf 14899019870) (lf 10805780631)) (node (lf 4228276267) (lf 963864884029259820) (lf 4228276267) (lf 4228276267)) (node (lf 123710025195727) (lf 131949851967572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3506547) (lf 9932767252) (lf 1335435)) (node (lf 2886000675) (lf 774702705905336344) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 1080962874132480052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16108085454) (lf 1130534358286712852) (lf 16108085454) (lf 16108085454))) (node (node (lf 81000834017453136398098442) (lf 1008892087766876188) (lf 8781559990880253329434) (lf 81000834017453136398098442)) (node (lf 94569476931722) (lf 9150611964845915668504) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 963875879145603136) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 1103512761730449446) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46730922074117) (lf 100064618856502) (lf 96768432144426) (lf 46730922074117)) (node (lf 11879686289) (lf 85770363371548) (lf 11879686289) (lf 11879686289)) (node (lf 16711868617) (lf 1080981565829988428) (lf 16711868617) (lf 16711868617)) (node (lf 3227925) (lf 138004682096744) (lf 3227925) (lf 3227925))) (node (node (lf 981870491076804746) (lf 119856096297044) (lf 909834882237677636) (lf 981870491076804746)) (node (lf 4362592287) (lf 8043744281021662281772) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668512) (lf 1080983765792981082) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178821) (lf 6125012663782550487052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 7453205264187376533526) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 7379517368183718068248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497987) (lf 900819989488533558) (lf 118210990497987) (lf 118210990497987)) (node (lf 141303419363505) (lf 1130491477735243802) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695889) (lf 981879286095626284) (lf 855771897110446112) (lf 1695889)) (node (lf 130304007577741) (lf 810733700471226396) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1026926275271098432) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 1130514568956166192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810733704834072708) (lf 1026926277485690944) (lf 8781541985277836836906) (lf 810733704834072708)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 6107521051) (lf 1117018059967332428) (lf 6107521051) (lf 6107521051)) (node (lf 3211553) (lf 6272640657369000624136) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 1008923973604081750) (lf 1071967769371410506) (lf 88521223348365)) (node (lf 12819284142) (lf 1080958477025542188) (lf 12819284142) (lf 12819284142)) (node (lf 125909316706469) (lf 1117024657439916144) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 738667311682322444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 83572212465688) (lf 855766399552307222) (lf 1122439)) (node (lf 125905692565637) (lf 900803493458673688) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 100064014532662) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 1130496975696117792) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 98965106884660) (lf 11006705700) (lf 5436088337)) (node (lf 7449468971) (lf 7379562406379015110684) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 963880277192114248) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 16846274670) (lf 3227907) (lf 3227907))) (node (node (lf 819738705199775878) (lf 1008916276754251848) (lf 12751536190) (lf 819738705199775878)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 696349) (lf 1080983764853276756) (lf 696349) (lf 696349)) (node (lf 3244331) (lf 7305766411889671651336) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 1080989264223535204) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231151792) (lf 8855301945472603127860) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258185) (lf 137997836746760) (lf 7047258185) (lf 7047258185)) (node (lf 3162463) (lf 111060070252556) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 7010483405318030360596) (lf 548899)) (node (lf 106113677861009) (lf 8264843990133075312664) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 98963160727604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574827) (lf 1130485979774369812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221195) (lf 819740903416971292) (lf 104463939911706) (lf 221195)) (node (lf 1400875) (lf 83571340115992) (lf 1400875) (lf 1400875)) (node (lf 119860392116362) (lf 8043681241621995257920) (lf 119860392116362) (lf 119860392116362)) (node (lf 1040503) (lf 1130534359360454692) (lf 1040503) (lf 1040503))) (node (node (lf 10403111059) (lf 100061195714571) (lf 882796793409601574) (lf 10403111059)) (node (lf 62126769446929) (lf 1026906483658948636) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967038163) (lf 117653516222540) (lf 14967038163) (lf 14967038163)) (node (lf 3244301) (lf 138002265931850) (lf 3244301) (lf 3244301))) (node (node (lf 10268876937) (lf 9329000524) (lf 882809985938522174) (lf 10268876937)) (node (lf 172627486654490) (lf 94565114150956) (lf 172627486654490) (lf 172627486654490)) (node (lf 123160269373654) (lf 981902373625217110) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7305766418486741418004) (lf 1597603)) (node (lf 12013838499) (lf 7084360455804573614104) (lf 12013838499) (lf 12013838499)) (node (lf 125357748953282) (lf 7379562420672666271798) (lf 125357748953282) (lf 125357748953282)) (node (lf 131957436039342) (lf 1130494776001740822) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 702640716170477700) (lf 1116978478555529244) (lf 747685504442744864) (lf 702640716170477700)) (node (lf 26941055131661) (lf 9150666008041444212760) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 105560230494272) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 1130507971483648042) (lf 2056411) (lf 2056411))) (node (node (lf 83418980732527781374738436) (lf 900825487919087680) (lf 8781442906086034505770) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 9150566931048665137180) (lf 12953460881) (lf 12953460881)) (node (lf 15101141145) (lf 1026940568519524428) (lf 15101141145) (lf 15101141145)) (node (lf 3227927) (lf 7010438362724686807048) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 125351037141003) (lf 999906876395864132) (lf 18143888236557)) (node (lf 69823350956063) (lf 981879285223211052) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 1026943868799320160) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 7305604284502109274124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 100064618266635) (lf 93468555034646) (lf 13221568645)) (node (lf 11611185315) (lf 8412535036313332006936) (lf 11611185315) (lf 11611185315)) (node (lf 927851487757353094) (lf 1008906378532192310) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153054011731837104) (lf 1130500273828397082) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695879) (lf 1080958477897957420) (lf 1071944679627227168) (lf 1695879)) (node (lf 8707709976289488486564) (lf 810733701947621404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 105561572851776) (lf 62128917192783) (lf 62128917192783)) (node (lf 14093884494345342271550) (lf 16443228222) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47830433718291) (lf 1116998270033264704) (lf 104465416306736) (lf 47830433718291)) (node (lf 1482805) (lf 8043591158634331406380) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 8456585292) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178789) (lf 7010528434717234380808) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228692) (lf 1026940571136852058) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 819754093328646196) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 1130488177992351752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 93467883945996) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 963853892201398296) (lf 909809593470238742) (lf 1122313)) (node (lf 3691307043) (lf 8855337958876459368472) (lf 3691307043) (lf 3691307043)) (node (lf 110514274869385) (lf 963870384271835190) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 1130507970812559392) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 963869285632622644) (lf 7305676356389798494246) (lf 11879456909)) (node (lf 11879702699) (lf 8043645193033766928412) (lf 11879702699) (lf 11879702699)) (node (lf 102157552558725185994768402) (lf 109958277005384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3318163) (lf 138001460625470) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 1117002667811340360) (lf 13153992772) (lf 963870385950048390)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 123152416637012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 8781505937789120135176) (lf 3522861) (lf 3522861))) (node (node (lf 35736342732825) (lf 131950724382826) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620096835744) (lf 8412616116499787612212) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 66528037642341) (lf 1130485979237498892) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 91269397528596) (lf 1204357)) (node (lf 1008894837687255184) (lf 9150287705672744402968) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 46734412161093) (lf 8265123228703135580212) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574767) (lf 1130496974890811412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 85771235721244) (lf 122056126218266) (lf 1269899)) (node (lf 7181017131) (lf 9150548914451132366872) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 963875879145537600) (lf 44535388921869) (lf 44535388921869)) (node (lf 974903) (lf 16845684774) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1008906381149601846) (lf 8781541983078813581350) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 85770363306012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038103) (lf 7114227788) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 1130534361910591562) (lf 3162383) (lf 3162383))) (node (node (lf 2080612379) (lf 136347495530503) (lf 891817186803892286) (lf 2080612379)) (node (lf 12953559197) (lf 963864884029325356) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1008926170412744794) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7010438364923710062604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 6125012669280108625942) (lf 1409359877)) (node (lf 15235113123) (lf 7896017195049270280216) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 8043645207327418089526) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856913457) (lf 16845553686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 864785695783780396) (lf 111061412429856) (lf 253969)) (node (lf 1351106279510409228) (lf 7379472334386467536924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 8412679173491640680512) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 138000118448170) (lf 2105589) (lf 2105589))) (node (node (lf 86321931657349) (lf 105562176651328) (lf 11409358890) (lf 86321931657349)) (node (lf 8855301943827497320592) (lf 9150593952646429409308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123159665246360) (lf 119855223881804) (lf 123159665246360) (lf 123159665246360)) (node (lf 3490073) (lf 7231817306008113594376) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 131948912214027) (lf 999907975236288582) (lf 18143888187405)) (node (lf 8523341871) (lf 9150593961442522431532) (lf 8523341871) (lf 8523341871)) (node (lf 125359560868002) (lf 1080989262411546724) (lf 125359560868002) (lf 125359560868002)) (node (lf 3293511) (lf 7010483400919983849484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 774702707851493400) (lf 111060741341206) (lf 11074183301)) (node (lf 125906229436579) (lf 864774696976515096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1116992771199696950) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 1130511268944838682) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 94567329153068) (lf 7010528450110397169700) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 7084369465202851627036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 963880277192048712) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952545) (lf 16845946950) (lf 17248952545) (lf 17248952545))) (node (node (lf 47832447049751) (lf 109956263641099) (lf 891809490222497840) (lf 47832447049751)) (node (lf 103915996995749) (lf 810742499382820908) (lf 103915996995749) (lf 103915996995749)) (node (lf 794715) (lf 981902372551442516) (lf 794715) (lf 794715)) (node (lf 3309861) (lf 104462731952136) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 119855828156506) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8855256909476329340980) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047012391) (lf 1130500272620437512) (lf 7047012391) (lf 7047012391)) (node (lf 3375445) (lf 765688909446594572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143286557491204) (lf 1026904284635267079) (lf 87971265249306) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 981868287690899480) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 981884782781349942) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1130525562998865952) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1116991672963498036) (lf 7305703377987562766374) (lf 1204243)) (node (lf 11745452199) (lf 864776898818342940) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 963880279876485192) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 1130534361105285182) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 5637767175) (lf 122059079008326) (lf 18143619768329)) (node (lf 135802505322663) (lf 864785694911365164) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 125351439925332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 882780300735184904) (lf 3260721) (lf 3260721))) (node (node (lf 87045020344130017658339344) (lf 1117024658312331376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5570601027) (lf 963869282075770932) (lf 5570601027) (lf 5570601027)) (node (lf 13282196226605860028488) (lf 1130494775330652172) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391845) (lf 5682272796012252938260) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p37843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc35b92191d4a176c756531581e23aa2988ceef0dda1adc2ee931124323c72988ceef1e23178c2ee8f108de301ac35b8dab2622068c37480c70ef21c8c18f86f107a21d8c1e4931386de49ca982c6b71ca6398c2f192191cc11bb6938863f1dde1bb472985dd1cd11bb677786ed0c02153c98253118e3e4c3e0d180c6a60b1aec35c86b726094c368ec87fca6133c2c9708f20a507199494187fca60b36b430d86531b551bb693892cf1dde3b24174863f0d6e3a6472a806b0bc63aec90c92e1260a3af476084bd03d61544063871f0e421c8c37486ed0de21de43e28763261209ec1b783c907a20c7c985c61b0c2a36b2984c6b70bc63aec90c8ebd097a1aec35c8017091a185431086571b5d4c1e02d80b4a60b03c475f530381420c0415682b104ae0a3293fd27f0ec54c0610a83f6a5c3132c97052ff80b602e297ec0a309294bee0ef81b7018e02ac97cc71f10861c4a97bc09d00a202d297ac0710d7a4bd4048818d0312075a97ac6bd25e7014402981daa5e312f42608f068df7031c37d8728a5df1c8c06352ed90661eea975c2c705594ba6035806d1d494b9e263859ca5cb089c15852e38d7a1ae433e867107120fdc1e452e18d6e4b6296fc033056139c69548e70a5bb08542cc52d98a4a1672950cecf24323b32938c09f24e11e062d585988c7f3bbc3c092a125b23b2470382b70d761ae432b92dd0c8218fc79252dd979218845e7400b81320adc071800aa5b7486478652d98f024a8493b8eb4a5af01e40028160a5ab180477152cd8e2a4b2e422877aa4bf497c06352c990661cda66accd90c423352963c50f1c7d4ae639b927f90661c8a92fc725240a05823c0c30524be49fc04e92b900e63bbc35e86b907960f3c06d83d107ee0df495492cb05664b1a37bc6f70f014b1e35d86b90d6e4b3496392c925a6132c263865725aa079c7238e450c8218040d18daaa5ab39842ed8e68a5a74b4c73381ef1c614b4e0f381eb1c914b3676492cf095e002c14292cc80170ba435b831924de1de4005806900da1ba471c8e430ed6486415392d18c023912967c09701323952966c0f101d237ba965c05b258b027405c527f860a027495c80731dde1af435d86b905ae0f2c1e783d106fa497c1fb80db25524b1475a8e3f1d92396c17781e7012e12bc04e806924de03a493f8de2a593395c0f38e3aa58f39540f38e38a58b3b24961d2c31d1549a604e81cf24d14b0e15a8eb4a583210c399528d80d24a3295fc079257b031c935d26b0e0d4aee40d8746a4bf1af435c80f524bd4ae611d82b0a56f0dbc1e892a6a56b484418c52b385f64ac619683caa55f0b9403580c724de1c8c1e886f107921d8c1b7827aa55b027405b52ab83ce0582954c1c725254a9e18c921104f54a964218760a54721143a152a18d7a1aec16d82df01420c0411a82b0a53f210c3db529d908a1c8294dc2fb07ca0f2a94cc74d04014a5e35e809d013e076414f88b4a52b0f2c06d83d1095e07fc063926b0e994a4e35b9291813e06b2931c67d0ce201c4039838924c54a3e374870700f14a3608480c70e3e1c8439186e90dda1bc43a687430e6e08040d3857702c54a2e087816ea513058403c873310861c1a943c74f250b21143965283909620a293bc0a124ed4a0604e927f80a202e293ec73b045e09ec37b8766a4f708542d75279909a20564238814a4e31adc938527786020ab293ac09f24e149ce117827aa4e3045c0d8526f863249b6063877924d7210c38f526980b202d2933c6b7097e12ec932cf1524323c7a931c0d5079d498606683ce904b1ae433886690d691bfe37f8824a4bf0fdc1e551dba3b61ab292ec269242d496e35b9259813e06c28efc68f23bd495e18483ca8f2b1aec35c83390cb51c0e3818794a46b48d43cb47018e0220fa92ad23b0e0b1c14424525382d60e22928c6910bea1ab2927c68f0da548b69168796a49b0d14925c6b124930d6c923c8370f0f211c3c352438d16490a37ec8390dfa1e9c1eb47058e0a20d435852458d3a1114288524386960d9a920c6870db21ad291fc68f0d6148f690080388f471c143d1523b8d361b4a91cc3d906ea1e8c3c7c84b0f1d1e263c483d90dfa1e9a91bc849246b212c3c2523386860d6a918c15d06e948be5dc8569172920b641686648e7f1c0439f522d909620d2915c6fd0f260dd23f2c84b0fc948a641d878886570cf419580daa44f1a840ae851285530c041545225862e07ec1ef522385fe0aaa910c42b00321ebc42186e6a43f1a6c1da8372a43b007c01a8438a437132c28d8594a433028c262840d0931485e345839b06c948560c3810f028d484e90985eb0bda3562909cd4f0be23532908c761241f210c3bc520d873a1b2a905c0cf043d482603780f903260242903c7bd240b206c39c520381a6035c01c5201846e08e434251ff80ea131422a51fd81f2063410e51fb8ca2196c17e91f9899e036a8fbc4b109cd47d607c818d043d47ce07c806f033211ec04847ef90861fba8f8c10f029147be07e833ea3db138c3db91eb90861f3a8f4c2fd0c6d479e34582690bb1097e27d84fd0d0619b41b2827104be00e28f2c39f0d95478e35785c723c320dc3ffc8470ffd477e35791dd8da2476e41a91d9909621228ebc6930d61469e34a86b0a33b0d1c1d58392a22b469c8ce85e32229475611d82ff0501) (ReplayFast.packedGroup 6 0x130c93353838d6e0ec463f528fa51e1c7a9c0c1e125261af435b809f036204440f981dd01ee03fc0d982eb0132058439987391086206c3a687250402031c2cf86b7013e06c401384af0c46036c2cc82fd24ce3caa9bfc2fb079d4a7600c80c7253a1baa3b9c7f70ee54df617e8638a6f34de473542c1846a0b029bdc0710a3e05c29bcc3911d8d1ece41987b2a6ef1e843e05375813a0b0c1565373a5f2031a9b8c721018d47ae06391eb09c54dbe06384e923d747ac38f536d85fa19429b5ceb307223b2a9b4c0a105fd4d9e52283de8583028416082aea6c7019c06f9362a6cb05f47125363815201ec9b0c70b0e2d4d7e0848160a6bb0bec1e5535b87620f5a9acc2f705614d364268799908e1e6299ec06701ce07840ff81611c2f4b243a8477190361dc20d6c6bd013e1adc0d6925b0222077405292711bea385c0c08e32a6771f64983c7a10e394b9604e80f705964c1a56bd29b1cad291641c87a68df71bec3ec42ff84760bfc1584a1b9436291460b812b15ad286e50d812902622ca250dca910266286a935c0c724d601ea380c7010fc54ac634786ae907320ec41c520f9cba49c47204dcb9c7e33569388e5a90a71fac3fd88528fc3211c3f047a382f60d6a334c34506b504d609a86691cb63b6493886bd0d721e8c33e8671070d1e8e1f787a28ed71dac907831896d701ac939827b25ca3952334d33d026b04d4334934f16d60f2c1968339269a2f22618d34f07952dae334934f25622f2a334c6690cfa19e433886bb186239745b58331065a1e8c66a83b11b960e141418e690ba617ac6e14cd598622dac1968323066218c466a8e6a96d730c472e86690cfa19e433886bb17960ec41de8b7b16d60ce45e48385050639a42e985eb17851e8e3d183ab077a335a3d1cc8b0762310a3cbc3d70f461e5a618d2710cfa19c41c38c31065a2f2c99d8b6a986319f433883871862310c66b933b877a3b62618c67d0ce20e1c76c83b10756322a617d24706b11cae31d8630826b1af4334867d0ce204d43cb884b0eea1e14395934f1cb649c497b933707120d9c1e58c2f2676002a617c09f0d6e06b49a783cb267e4cdc35e86690cf21aec94d8283067207742e98631014a3bbc6188c2f26ae092430d8dbe986330c46e18249057d1b4e34c857d0da51cae3958ed8a6af0d141ac5353a5ba3bd29a8cef5097a3bfa641c09f19054bde9a783ce99070abc019925a826b04d4395ce5b07521cac1de83ab19ae1adc6d6809f0d7a1ae41f881ad042a157c6dd472ba4e20ea439583b124e2027c35e86b70cfa19c435c838718f6310c1f881ad042a157c641472d86b21e343d688410d611cae33e8671070e322a14cc5ed23c504d635e86690cfa0e541cb8349068e0d1414c813518620d9c99b8e5a826b1cb49a882b31cba37949388e4126ae382407992f726a6071c7138e7702f649c472080f325ee071c73b81e126a6389c03481610e661ce4421881b0e561d9409a927300963a841428e8ca6af0ae415b8e8d05123b2a396c6b726a2397404f92711c824d5c73b81b1255204447048e2701be05f43965357a4e23904073817f0e5b4d5403380790e0e1c2442188450ec21cb49398ea1026a382415c82b71d1a0a0c7654135813e1adc9a98e27026a06cc0d65353813e1adc9a95355813e1adc01e803f1c12389c9a9c111039606ba9a8ce5b185f4d3c99f8c2f07954d3e18482fb001530be99b86bd0cd219f47648339064e0d9c617934d8c62186c777534b868e0ef41ca526981ea49a26fac17f02fa386c9548df49093212c424924ea6930d141ca8797109620d435753479caa1804731534582121bb29a1c65b0c694d062678598a67f0c2c99ec00b0612495c99dc7950c614ce607992f6a66f044492d4e19a66e38646fa81b51bf138660df81b71c314cde70d8e4f037637ea99ace7b03c23912991c34526451db63b68e3103be38ca98ece6f03be078472a92711c7118a603587250c52031a6fed31d1bfa3802999c6b71d7a486475d52af81420c0415682b10566089c9575331818e49fe93f9272a65f20cc3b1532d9c72387c6ee932b82fa0582992c0e901c6374298ec2bb056e3a1a98dc7510e1720cc385531580d64c72971c6011d4d3c460bf81fe8ddb01a406392b902cd1ba635b92e2801718fc7778ec90dda002c78886e91d4d4b8e286850f0b3a3aaa374c6b724323a942608e3700d24c54174867d0ce20e2497183c926060f4406c830126363a6404c80c70e3e3aa437486410ef20c7a788ceef1e224c92994c5e31c853c4635b92191e214c9e07880c6a64b002c771532386b248d41ca532190961e5a98fc30107954b7635b92fc99ab335430d8cd6a597491c357476d83c2079c72746f18eda4b2c18d400b8dda38fc31f86ed25c64c0c06c86710cfa0e241e4800b03ce07bc35b8e5b25ba3ba2005c63f0dda4b8c98183010ce219f41c483c907a23bbc25e8ec91d6a002c70392a91cb63bbc31f86ed26060c0475a8601263e12f404d8ec905d21aec35c86571dce03c432086f09bfb0ad46fe520980a64822644cc8b0c36322298fc63f1d3d4c7601f8078a6371adc0f381ef1ca63aac96ed2dd25254c5e1a29249a4921aba981c67d0ce20e241e746ed8c7e4c0c37653119d4e178c78346ed8c7e1bb498893171d4d4c664228714a4db49b418d53178c7e)) (q (ReplayFast.packedGroup 6 0x4e42a04c6b90d765022248c49128523a14a05800b1ded502e24881a51d0a3bdc987c3090c711246a1486b727c206942cc859f1d0a025c03384b308d212449b493f71dde18fc75b8ecb05de190427487d90f421ca4987449188d212cca1486b727c206942cc859f0b3a1434742809700ce1edc77794250346031ca0584908f6f11a425980670c720c243db844b07f21004a178ef48f6f1edc42187cf09d218ec3175429a8523b9aa1ac19d03be1db473b943386fa0f3aa18d3691d7d50a6a1482f90d6e4f840d292dd26d216742868e85012e12cc31c8eef28623bd475e929b079e0bbc73d836f06fa077c9a28e44a863019c0d293e10d6e167428685990b3e50a417c84690c723bbc25980970802112c3db87bb108620cc3e7872309d2138c24f8481261e4da4177861f1c0227ec07b941ca85306949be8eef285250aaa17c6b7285b028c24c542b8bc63aa2a14c067034a4f8435b859d0a1a4df477784692856124426080972851124626084430d6e1c8c41987bb08960fe42489310a85711a40d2937d1dde130435b93e10b3a143404b80670802112c3dd88330e4650a60d180c705e63a7a0d2d3e109963b7c74293e1099e131c0d294290c7e153c77a540b8e4620cc3dd871f10861f3c23480670d6e100422585e30a1a3a6c2cb864128150696a1493e1098e036474281a1034a153c77a83cf07964a6c1b7837d07a239ec99e8e44a8534f8426794279dde178c74f542585d20bcc74d54238bc63a62a10c03d0802127c05587170e2a20cc42287bb0fa24e2a742ce8501d2037c0758ed10722506aa0fc4cb1e15507603982f901b5506e70793751d7d506676393751c29505e23784e2a82b146c7835413a612391a9f3c1e9012e4f9aa08c4cb099e3c52a07c4691e2d5036033800900f9502e2cf84e8a8130c1c9a14e8587223a12a03c4cf1e4d4e2e03386b708d2112c9c584e29d0b4f8435b8e8527fb028c24a4e9781461adc24ac4c709292bbe1e98aee9d0b4f849f58e8528064bc2742ce9727c21adc742936925d6500475d52eba6d2176c7624e859d2e0bd404b81e927c21adc9fe8e85280a153c78392e109964bac72254058d6e50047524e8585ea07a42219311012e019c063872310661eec35b84010bc63a1406c859d0a1a112c2348ea89d0b028439088450dd61c7c42187570e0e025c03382ad05620acc0108033044e08d47428041003201e4127810302f20d5c0a68e1ca8071adca00c4cb27ff146c2ce53fd85ea025c0f486b71d32178c75d92e109964bac71c4e97a7c24fac78f8e9727f712c47934e979d8e028417f8eb107524e540f4809700ce1adc063871f0e46210c41987070f763a5c78a92e109963934975c59d02120dc428686ec9d2f100474b84691e4d3a5e05080670d6e112c03e850d007a01042ce8e151d2e036497553f98e4620cc3b1871f10861c1c76380a105fe3ac41d4939500ce4e1c17b822927120ac413d8179005200cc1b7837102de39329f5c4cf27d64fde1838638a7d71adc267859d27d24fbc9f5851b27eb4fcc78384b11e154fce25c84b31e2d4fbe17382f11d354fae9f484cf03d2025c03380c70e4620cc3dd93eb27de3aec9f8c3030c714fbe35b84cf0b3a14340f4809725c24fb474c93e71c714fb635c86bb06064d0a9f5c6b7099e16742868067279a100422584690c720c0c75f53e9899e4df29f3c10906e21bb29f0c54b1dd14dd617b93748c5b4f84320862d27cb028c03386b708d21854274857727bd4f8e94d8e7ca7c3019c23493e09e5f177c79753e181461adc2bf93df88960fe424b5383807a02b2747c06701420bfc1588ea7005200dc11a82f31d1e031c020871f10864e0c98853dd89924b729edc54b0a9e3c62908c31f242249ca9dbc06705fe0ac4755823505e24edc74953d981d2037c70153d78f9e13929ead26306554f4e225807b0a1a05e40b853d18c760c7a998cf21012e12c49e88ec105d64cc29e8cf210962025c05082ad255e0cb476953cf81420c0c15880370d6e132424c53cd80ce3af478b80a105fe0c0c07582b108d23a9c11a82f11d1e4ede0638041276d4f2e795850f1c994f269b48eb4a78f1ca406353c59c92154472253c39e5615449324effa7860bb417786391dfd4f0e9b48eb70c721cea9e0c8330ddd4eee39d93baa4cb1adc93253bf8d6e3bcc77c92190aa23bd29ded3330aa23b029ddceb705de3bfa9bcd379072238e476086cd0a1e162a9dcc0c7276f1c7c421870700f94ed673781b51c3d4ece234817d00f54ec60be8162a75f019c0bf8162a75b019c01d807ca75704d49a38e6aa753180424653a78d6e1b342a88b388e770bb439d53a58b4a4dba9d1c70b0fa54e8636681090aa2069c2b58586a73f486478c539d8a1e1bb299ec17f26794bc69788f1509723c7a9cdc71f018d4e6696b82e71d6d4e5e19882aca72b4e5417982f51d414e5675882f11dfd4b6e96d8f18a7071c1c22b845f00f920ae423882b0cc933261d59382987f1adc61f83bd19914e4e2028438a713019c9c4477d8e161df29c8c51b1de54e3e073938d80ce02029c5c50d0b3e165a9c4c04100f14e1e76382c11d2d4e1603392bea5af0bb41718ecaa51f019c947528980ce010c238807a8e770bd4763470f8b4a13a2009c0670e1e1fdc3b3827b0026001c944470f80ce1c3c39d92d6a4cf) (q (ReplayFast.packedGroup 6 0x130425e939f13bd3a46257937c9d1f111c7478e9126fa3c9ca1594051d1e111c748937d272a3c9ca1586b70b3a14342ba93e728253a46a03942b283d3a3e2238ea9088e3a449be938b1e4e0e4435b9219088607a404b8f2127224ccc17b8e8ea72301d40d286b70d9a27849c880db05ee3afa9c8c19d0d7a03dc07e941b1cfa07640db93a6a717111c0d289df1e4b178c7934e9183d2111c04b806701a603647929395018e1c7c42187130e0e1d5c1c88ebf28360b0415882ad007a3a440108033044e0acc9c4824f015205e41ab81290366051c7164f25888e13347548f0b0923177c792444789223a8422386b7271616749be8eef0bc64e429c5c4cb099e4de69f08ef2a68b1ee42c5c8450f89124624884af096612dc258937d24c9124622386b7092216749be93950a36162a797c0a105ee036a2c5c6b70b3a14349be809703d2019c063872310661eec26c8ea527ce147c72144d980ce11a4a14449183d2111c0d2809700ce132c26784c7272a031c38f87210e46210c42288330f9e1f143dd84911d4a3a9c7588401287a4e2a248c09703d2019c0638721108a1f1438f88430e26131c26580d901a6069426c846928223c1c248848b090e18040048f2e89b3025c0f48067018e1c8442287c50e3e210c38384cf0996131c0d284d91e0e1244a06848689b30e4404b81e900ce031c2f193f8888f069404b80670d6e111c2c58eb909b23be477981eb00ea486477a937d272a3bbc063871f0e42210c42287070f8a4d141fc940d08be115a75cc6b7096a12c496d44d98b16111c0d2937d272a13644ef4d0381fa036a26cc6b72432025c0f48067018e340c75c839109b14c1e290817089b31c9440d87f50e4221143e281e9034a025c26c93f89d73117c03a83f908ad340e9cb83910d6e486403a872510361fd439088450f8a07a40d2809727f24c1c36685871a063ae417b8e8f066a121c26e8dae9d734ccc243847509363ae24efc6b71e1a3c543668dad13be18541c88daf1d760bdc19ac0a1055a0cd406d458b888e069404b80670d6e034c06c84af0b163be477981eb2432133477a93951dde031c38f87211086211438987c5268a00249bc8eb72743180424e848aa6f34dd41568e090566127c0565345a752121c75b849f26ea38222c5c4af088e069404b80670d6e07a49a29395018e1c84392884510361f143fa937924324edca1d858b0722136635b93070d9a161c26c8d3ea60f3c64760848726ea127c708458b888e019c0d29345095e025c0f49395018e50ec9bc8721108a1d0c392881b0fea1adc90c9307276e117c06b83f90722162c28684588b1707a425780d901ae034c9f3858b1c923b041588521279a4ed2983c1e9095e025c7558ea71d621b342c585870a1a16949d08e6d260e38da9dbc6b724321c8442287c5034a1ae435d939728764edc3668dad0c2a19446d753b783d212bc06c80d3034a025c9db8f1927523b022c5c6cd0b154e5e38f88430e0e50329bcc0d901a6069435b8f0d1e2a1b346d683910c2a3aec9cb8daea68b07a425780d901a6025c26484cd1e0e3a9417880c70e3e1c8442188450e261f14248848700120e44797cebb26ea0ab470582b30159124624f8e0b26ea12361c88eba888f12449be844727c23a82223c49126fa4e5423484b3034a025c0ce80670d6e19f433881e9018e1c8c392883310361eec3fa94290a1a123407e844701461264015803501b60bdc9a29378888f1c8442287c5088612cc0d28097088e3cbc98885e3090e50f69d4849f1bff3a649ba8dfe9e5f3cbc758448d80ce12cc234937d0e4620cc3dd94290e4221143e2871f10861f3c35b943b25fa11a42598443034a025c22393110bc612347558e6d0c2a1c3aa1dc39127f150a6221844b07f21004a17940ba6223c7a248c49127be3a829f0c5e31ddd4f7e2ef8efa9d0b38249ba8eb6892311a42598443012e019c0f48491272a1344063871f0e42210c42287070e864f7c28693e11d0a502c0bc818700f600fc71785e31c39502e06b80d30d6e05c49f1c035092d3a1606b81a51d094f8604b81e900ce031c392881b0fea036406981a5033a4de49e593b70a1e178c71b53df8e4620cc3dd80d308d212cc03386b727bd4f36019818f02e11246248850d27c2392c983c18f01ae1f0633e8671070a05d2248c4c903d2036406984690966025c0338491018e0bb417893cd1d3210049ba82ad089637fc15987c1093e4c1c9c1449180ce1c8c41987bb0922112a9f0c4c903d212cc0d2809700ce1adc35c85af27c2031c17682f1279a3aac74c8e6d26ea16946ff849f1a694f8626484690966069403387210e46211441987430f761244225850d276a392e72585df1d56143c71b4e4b9e52143c72553b581ae3a1633e86711d0a4d161c281769d0b07a406c80d3012e00cc07f810f0562069c1c893b4892307a404b840107224f320d2ce85034a039c07480eb1dee4f8c76841a5a68a124435b93e1034a167428d8f0aa68b0694a1493f7268a18fca0553459d0a06949f086b70b3a1244a1493f71dde12dc9b4850d012e0be4a0583cf25360dbc1be94350a363aec72182ef268950a69f081a52852502c00594398d6e167433e867105f60f3c28f8388a86f031c95c8162a85306949be940b284b1ae435d934386124d0aa05c49127c21adc0d2859d1d0a) (ReplayFast.packedGroup 6 0xabc159926c9d733c947544e1781023b1404b8067033e385c96b80c70e4620cc3b1871f10861de475c8da31b5606947548ef724e60dbc3178cc927a13b160f48ef69d7302042488ea89c2f36ac0408ea91d7e3bdc17880a106060ac415681e9044e0acc70b4dab833e3b22040c19f0d6e020425784b3096e12c475c9265284a36ac90c8ef507224faa6d5c4b309623ae474b8f06891b1adc9504081833e1234005848d0102067c35c86bb0cae06946d54e17812e019c063872310661d8c0d2926f04f60dbc6644daf8d6e19043668dae8103067c35c86bb091a195c04081a50d6e3b2c7668ed51d8a385c35b93fe9d8b067c0d286b70996385e76986cd1b5a18546d7448d8102067c2468ec51c2e5022762c19f0f6e509418483cf06de025c03384cf099a3a9478682e503d64abc063927f1d751ede76684cd28491236040819f0f6e4da4a0484cd09191ede04087b70d6e4b7476281e903ce4e4477992d91c813b1604087b725ba067c04b80671d8a3a849f682e51d6e18e431780d1019a18ec93682b3056e0ad470492ff1d193b160cf86b90d76196c04087b705ce0e4404087b725ba18d4181930908e63b1296ec1a5012e019c06980d9099e13349c88ea51de60bc4063871f0e46210c41987790ec618c431d926d063e0acc66482ad06de49cc75d47b7833e1ae435d8ecd099a196c3174081833e069435c86bb0f6e195c040863f272d02060cf86b90d761edc32b81a501024da49b58daba6863bba040c19f0d721aec3db86571b56069404b8067272a020406381e91dde4d0c7654081a72a1ae435d865708d21adc38f8723108620cc38387bb0ec61364286859d25ba4d0c9e5807101014d0e320939e810314340338eb1279601f4040800702f209ec1b78174a5bb3a6c2f18ed48f6f36ac0cf86b90d764d0c0cf8dab28121adc96e81e9272216742cc850d0b3e1eda96ecdab08d2067c04b806725ba4b5c063871f0e46210c41987070f761d8c1c88ea124e601f4040836f001205e431c844b01aa14340ae81751c814b760cf92dd27424fbc1728ea0a7434b746d5846927e24c2604b8067018e1c8c41987630e3e210c3bc87071d323adc03e80070c5e09ec31d83ab063d4b760cf8eb306064b726d5c19f034a1adc35c86bb27424da4984863f0cae4dac9d381e927223bbc75b84c70c823bd43008daaa74f067c9d09369261218fc9b593bb08d2025c03380c70e3e210c3e78eef0c8213a42b484e4a743067c0d286b90d764c2432b93979dde4e7c3209396a73f1adc6d786211b554e5e2f18e9aa6a7508c763530981b24b760cf84478d721aec32d8630833f111c17c819f095e4bac31c8eef097a4b7478b52eb895e12cc25b84b127ee4992963cebf1cf70e4477b4da3899a3c2a0cfc19f1dcd364e2678f20833f111c17c8073012e1adc6c98da303d2079ca1a929b01fa4e4472080db0b3a149404e80a31de6382477a819f2841368e6d19309088e0be41e7837d06de0f2c94d8d9326d2069435b8e7b1dde18d49ea83331dff276414f88ce9b47364c22392eb1b463bfc77c94031de53bfe9b486b7258e16741c8851b1d75368e04b80671b26111c17c92eb1dfe031c39088450f8a4da40d286b71b464e5c9d052eb9b26111c9b481a5012e019c9d393bb018e1c8442287c525d63adc777939f26a54bae223839125d54e9e9fb8446a6bf3be4963c3911d813b7e24f898a9b47111c17c86391b27111c17c93691b460ea494d83cf286a0dbc1be8d931c2e3bbc73dc09700ce3ad417780c70e4620cc39b8e3f26be05fc73a4e17899a3b7a6cbce17040d364e6d1844705f20f3c1be836f07960f441d4929b286a069404b80670d6e11a46c98eef1b2e3ba4263930905de031c38f87210e46210c42288330e9a1f143dd8737258e14342cb859f273e39ec722817f040d4e7e20093a8a58f112c00a840102ce39126cbc443034a19c433d85750a4e4b1c35b939e9b27133c774867b1b46111c17c83cf06fa19c422184cf0a4e4a6c35c85af075250d49b481a5012e019c35b8d93274e031c1518dad1b3e15f46cb53a78992368c22382f9079e0df41d4929b286a019c39188330e6e4e9c73d8e4502fe04242878162a74f1c8c41987bb0e4221143e2871f10861c1c2348da3088e0be41e7837d0796033c06981a5012e019c200844b090e143c24f8631275a37dc19980b89b2719ec33884430a4e1ae42d786b71cde38e42d2850f1b254e8675b8ef31dde48649d08ef4a5d74bac9fc539f9b2e18846cd539787221c9440d87f5034a4fe436685a18b42161a246c48d1de54e460f481eb1df14c269e484469b47111c9b48eb513bf0e4476c44478cfa19c422382fb079e0e244ef84af1b464df4777926709824c226d1c4af096650e475c49df9dce277c223943905f60f2c6d1938b9dde0ce431a49df9dce4e2c22389df1dde368ca018ede9b474e4494d86b90b5e368c7745391a53639d26d1c1a50d6e16946d186211b3d4e2ea1389df9dce111c94d84cf1d1e13344ef8ede9d1f07ac0ef8e7e93bf3a7c26789df1dd13a06175927293bf111c06982fb0796025c4ef82eb0bbe18c419982ad1d89277e2348067018e1c7c42187cf25360bec2ef86311d0218ec3874447888e3bdc0d286b71d1e12bc4ef859d26fa146c748c6b7095e4bf497849df895e1adc74892671e56)))) (q (q (ReplayFast.packedGroup 6 0xbdc29685290b56067c0d68e83149e11a4a0786011d7d293e52783bd14f13a0e0d69271010204d40338e4d1d8e3ac474183712701136605c85a101021adc26c92a788fe028c24c803524b6497e9828e6a89b302e422193950b42020409a92f109b2497c71682f726a60264792860126213c9635b809f036203fc93880811b4639349e58eb106e21bb46c9c0e701be366a26cc0b908864bc40408da3272a168409a80670d6e03ac242809f24e206c471680ff02220bdc9a98d930132031c39188330f761cdc26c92110a1e4b42716c6bd0d6e38b2664c081275516862d08cc901b2035c92f92710d6e034c79252a19c724cf4737525f81023992664c0810b423b346d180d901a602e435b93951992399493881b1006603fc08882b124be4864785525f833e385a766c0d901a6020409a86b7280e131c7328f170362180401982b11d7d332605c8eb90b43036406b80d30172020435b85a11d9a368c92f93690e764a9c664525f810216847668da301724e5492f4ecd81b2034c04081352822500c2638ecd0c023c1a92fc0eb095e036406980670d6e332493881b1006603fc08882b11c2e11fc90c93331d4a390c714809906e205f492f4e17895e020409a80671c2e0264063872310661cdc90886011d4e391470a8e2aa423019c7268e2f1c2a3ac270bc4af01b2034c03380771d223a6471c809b06e2031c95c932c999303ac25780d901a6020409a80670d6e39847359219268e398c1609375055a026c7288df90566031c020849f25f202b22d0c0b90b4249c46d580d70d6e034c0d8803301b233226d5c0d901a61adc0d880330562044407f9271010204d46d584c71c2e3b7e0f68e4d1c8a392e3008e389c2f1cec07584af010204d403393530132031c39188330e6e385c03385e31c9a38bc70ac371265536ae22180d30d6e06c401a849709a1366e74192a91c29364e79585e31d55168607584af010204d40338e6b05ea12149b492cf268e131c6d18e67018e1b3438f87230e4a210c419881b0f9e1eec3fa93e50b4112160408e6b0bc6394a05cc0810d7a1adc17e819f0172397477b809f252606c401381111b5602049078e5d0d6e027c0d881111c4e05f49aa8067095e132426784cd1dea3be47798401242102e617e80b90c710efe35b809f013a028c6fc8edf1cc502e6242819f01021adc338867b01a612bc26484cf099a368c95080b91cca364c78b92710362026c723852701fe143c6cd83bf1c954a8604084cf1b46133425780d3033e0bf40338ecd01320bb4063871f10861c1c95040b98102133c6d184cd099212bc0698485033e0bf435b86710cf602e47488e631e32026417692710362391429380ff0a1e366c725c3bd0dd902e672580d701a60bf435b80b9254f49c4792c1b100663322734c50f2761332633e8671070e0a0205cce4b26d202042678da3095e033c069819f05fa39541768cc90936127c72f8df90c62017419880b89c9702042678da3099212bc069819f05fa1adc7258ea71d22398c78c82f101323c92725c081099e368c25780d305fa1adc7349271036200cc1588e4b05da49fe1788e989c97100404d8469033e019c063872310661eec725844a9cd30204248ce530bbe39a2242c19f05fa020435e86b70922397477b809f252606c401381111b5602049078e5d0d6e027c0d881111c4e05f49aa813500ce12bc26484cf099a3bd477c84851de538b604f92930362009c0888daba4fe036a248c2fd033e18e404084cf1b46133426484af01a61244176809905fa019c35b80c70e3e1c8c42188330e0e1cdc9508dab1cca364c93881b11c8e03fc088850f276238b2950c08100ce1adc73092710362390c0888e2924cb00fc0be80789b57020403386b71b56398c78c92710362391407f81110a1e4ec47154f25a4e206c472280ff06e24e72248c2fd01021af435b8f2509224da475f8e5525d6027c94981b102224994a0e927f81ee03f40ee5265810239549388e390d6e027c0d881111c3e05f401f813500ce132426784cd1d223b047668485890a4846234850f00f6112c74bd29f0e0d39ee04086b71cba3adc04f8e7a89234df479282fd0102034c26484cf099a3a5c7668e911b460bc42484f2581be03aca0d4491895e0bf46d584909d9b020435b8e611cf63aea74bc0810d6e394c73d8e989d23020435b8e631d7a39ee96f81b09b57020409a84811991368e0f681f11c9249c47334cc9813611a403380c70e3e18c4421863b27ad06969bc8ea0810302040cfc0eb1dcd02060cf8081034a002a61fc067242106960cf81a5010212bca1242ff8d7a1ae417f867d0ce20e1217fc3ef0ec1020617f80811cf51d866648c3e85ff0bfc3b047678d6e4b6a3b0c1a501021adc79384bd1d22486478b42ff834a067c17f8eb70ec24ccc23f84bb27d63b023b0c4bf27e63a5c76042ff895e4fb20d2c19f034a002c0d28dab0102067c18483cf05fe0b8c3b0836f012e3aa41be94091c8e368c6c9810903ce4e723b0cdab05fe0b8c0d28309079e0dbc1e583d10102025c03392730ece1d843fb88430e4e1de4063831f03d618ec6c9863485ff06941848dab01020f3c1b783cb07a2019c75f80a105fe49dc1588ea90566089c17292a6834b02040d28e7b2861385e9718eb0834b020470b819f034a1adc35c86bb0cae3c9c985939e9d8b) (q (ReplayFast.packedGroup 6 0x2b5c72740b9802619f433880b905c20f3c1929271071102e600980b9269e49c49818012817300ec0408e571cc6394c05c84b11cc902e60408e630136004c03380c7255e1c8c6648e5510660c243b19313079d00ee00980810cfa19c417d83cf19aa0e22009c0810d6e004c72e809f036200d401d84971de900ee0408013241e397435b809f03620444713817d017229e49aa8135013600ec75093691d6e16843008eef090a4e140f78ef9091b133ca044485895e4fda01dc09b0102004c9078e5d0d6e027c0d881111c4e05f494981b3017229e49aa93150e12211438a803b03c239dc77b92a91c12127c055403b8172004c7658081241e397435b809f03620444713817d14f24c5438388430e661c7c172809b01fe019c0638163095e12ec286859d1df1004e05c80810d6e00ec051801300e64da42d093dd090a12546d144858d6e48640518081090a126473044858d6e028c246848509334f8c0d844918c821392242c08100ce1adc72b8e31259e39ac07484c1018e1c7c3918727108620cc3fb87cf0f762074242942f07f2101c72f846508961434287859d1ccd1236040806724e2395c9678e6b01d21304063871f0e461c9c42188330fee1c1c3e787bb103a1214a17803507f2101c72f804308ca4f4a242c0811cd6130472b80e90d721aec2638e650cae399c3168dae80271adc01d80810026368c263859d0a3e1e02009c0b927de1adc01d9219014611fc0408485091a398475280e924e206c40888012890b00ec22386b72432028c33e86710cf6121493881b1071a00d424c8dab098e391c7548f271e42149c1b886cd0a1e31da242c44708fe020492f44478d6e486404084c9285e00d492d84911cc100ee0408135088e00ec9b48cc924e23b7c223803b26d2332435b809f0362044405c8a7924e21cec242806709b23c1c7228e2b1d7a00fc0be8099251e031c257926727fe3c6226cc44700764da466486b7013e06c408880b914f249c439d80670136136406384af25e212ec25e93ff1e551366040813526d2385c033871f10861c1c26c860124ca387a26cc71f10861c1c03392651c5d00ee24284470172020435b9395007649c426c81ed1b46500472144d98172111c242939500761adc04f81b1022229e49388d93088e4e5405c84850076136437484bd27f51ba6641809b0d6e027c0d8811101fe29e49388067018e1c8c419873724221ba404d8067018e1c7c42187790566020409a861506351ba60338e3b1c42385474d44d98d6e027c0d8811101fe49c47418766807702047358cc91cae398c7308e53013612f401d81ed1b464b84718403b81d20284040813500ce031c38f8723108620cc38387790ec600ec718837104f618541138ec4807703a40508081007600cc15782b306361904732403b80ea0284040806709b24e2403c8e510076010c11a8039080a397a26cc07502f24c1a242c4470172020409a848526d233249388a790dd23b7c66486b7013e06c408892710e76110c9788067149e136475e8e451c56026401f817d018e1c7c4218707281e01ea26cc6b7013e06c407f92710e76020409a80670136385c063872310661cdc26c859d0b3214342d581ad02c5136639d80670136031c38f88430e9a1c1c040813524e2385c35b809f0362044494981b31d9a1364a1086011bea366c70ec3d303fd293e66486b7013e06c408880ff24e2110c9788081026a019c527809b018e1c8c41987371c2e387430093cb276238ba70ec0671c3e39a47604e179c963932527c0671d7a39147158f19013205f428794368dd33b3c75986011da912162238081090a49c43748da30f0236ac76646e98172111c9ca84850d6e027c0d8811101fe00cc33e867124e20e3453c8e170dd216742cc85ab0a5214b40d68a4f08d23ae2374c447272a02e4242809f24e229e435b81b1006603fc0888e1708864bc40338e29018e1c8c41987370dd2111c9ca84851c52110c9788e1c9c53110c04d940a9c3b178c7924e1781b20ac470b44478172111c31786b90d76196a009ce43002638a26c9cea71c8a38ac009c37102fa004a3c0c0810d6e07b40f18da30f0238ca53cc0e701d239c49ec46e99c6e387437493b0888f02e406c84468b434b5c9cc8eb289b3067c0338e1f1c723afc01f93b2864b020472d40b9810204d403386b701720c9472e920f1dde027c0d89355006a0444713817d09b2026417786011dea486424c8ef3095e131c0cf8ef71df211a40f7926a89b30c9473d82f71d6d0c9605c86b70b420c949b482f91c5a4bf466443258b42020435b84d9064a028c90c84991cc200d40d8432589b202e49ca85a1010204d435b867d0ce229e404f9271036238b41c680ff02220bdc192859d0ece364c30094149b2749c475e8e3903da3a0a3b3c0671c9a3b1c75881ed06e249f4908432585ee49c404081351b46364c74193330ece3a9c72286cd06e20a7c5b68325254f18546464e838d6e027c0d8811101fe49c4040813500ce026c25e86011d32387c71c817d06e2058439c881b0e4a031c07380df1cde4aa47004d938102368c35b809f0362044407f927100ce3b1c79592110132499c39c881b0e4a364c0634a7981023984664807501420bdc156832f01b5136605c85a101021adc95385a10d6e13642ce85990172020409a867d0ce212149388e2d071a) (ReplayFast.packedGroup 6 0x39477b40818026379401d80a105ee0efc1584029812e059c01d80a105ee0ab4159937505820a5c33e867103d20a6c221940301d200a41c680811e3a3a9c2ee8f1e81031ae435d8651091a06b419a808106e24e7c754863d1d590cd66448621254d06b675883710d6e3c9ca0c93c3093e3152074c013035a37aa014c03b01420bdc15880290536500c01993750d7a19f433886b9070a05bc0c4818d03b60fc470c80e9066906b60098df3097a376c03581ac853707a404b8167007619f4338829b071a502c05082f7055a0acc15892e9044e0a5c22384951d3e0dc49944495a6ea0a5c24c8dff092a3aa224cc5e31e16382c24ac49f18b618846304447812e39347939419270e3c540848494853719c40b392f125d200ec05082f7056200cc01482ad05664dd4160867d0536111a19acaed07622b7a0b3c03b01420bdc1589375002619f4338867b066a133c26681671cce398472e8e631bae394c7328df9077e127c1c68e310a4e0dc42878c5282cf00ec19a84cd099e028417b82b1052e004c35b86710cf6059c6f28ef51dee3a1477c8ef3077e127c2a88e410a4e143c693433581420bdc1588029066a18d20b3c09702ce00ec05082f7055a0acc158937505824ba49f493f5088e0efc24c8ea71c8a3c1c78b8e0d1e320bc41b881090983143c07286ec89334fa4338867d071a4ba404b937501420bdc1588227055a0acc160848d021212642a8832d0ec112667908f0d1d26384424ac401008e127c07280ad00324f0438b448d8d6e4f147238df7093e34fc1de8c54888f004c0d68dea877f00cc014867d0ce20a6e1c2819102dd06b60098ddb1bde37646e882f1008e127c07281a5a6e602b201dc03b02ce4eac0f481e72722390497081a482cf059c72e93e91b45059e9f49390810315449e283711d5500ee76c8081035a02049d5867d0ce200ec1c680b900261adc6ee8eb71d3238e4763806b02120dc414d8443077e132c2ce850d02ce1ce440d876505123a1c114827a877f1adc76093bd0d9a31fa14dd3531d75020633e867100760e3400982fd010204d472e8e631bae394c7188e6500de03ec1b88447099a036c14d83be888f394c71883710d6e19c433d93e91cc2149c733850f0a9231c2040c03b13be0bf433e8671071a004c35b8ddd1d6e3af474c8e3900de03ec1b88081099a036c493891d0537120448940819c721adc338867b27d23aec2938ec10a1e1544638403b9d6a00ec04093aa835b0e449d5419f864e036a060c32901b502060608081035a14840cf408180763ad404092e1033f0e440d2408181020e4477a40818d7216bc9af86b70aa24b1c1c88e771dde16943008d9e80774df401d80fd05fa004c0cf8dd7035a020414d419f899e3b8c0cf8ee88537063411291fd0a524bd20cfc4af007603f417e8eb5259e15440cf88450fe203040c681ad0a1a16142cf8081044906b60c680710f81067e2a884cd095e1f1406083911dee3bcc2008487093e126c7048ef100a247ca060c0130722379201dc0b90182399472780ef00764df2060d37d1d6a02e401d83911dee03bc73b40b981720bb41758ea0817349fc75b403b899a4ba426784af259e031c01d80b90182396c26684cf01d23a849ef8ef281d30dbc9ed8760818312bc26692e9018e1c8c419876301a60bf40608b6b1ca5030625784cd25d2031c39188330ec6133c33e8671070a49cc7508ea71d5615443b040b985fa020619c863080771c9440d87f50e4221143a184af1d6e3af472a8ebf1d8239bc2a885a50b0a14349da4013802602e401d830507960f3c1e8836f06fa0204060929b0eda06b42638e2c8183020401d819f00250206009933f0076004c040863f0182027c182807325260f2c35c86bd079e0fdc10880db099e0df405c8e3b03de3b4a040c0c1002600ec18283cf06fa0dbc1e583d126d24a6c7168081035a133c77740c1802600ec18283cf06fa4da405c876d25a6332494d848c80770304074803b00260a6c005432590361cc2040c0b9010204d498e860126690a6e009927106124c0a0d6c6b7013e06c407f9293036649c405c81ad267a07bc73f41ad9c66079472440e9807602e405f80c3002602040338e531cae03a4050927706020ac415983cb079e089c95b40e9810202e405f80c30026332472a830907960f3c1e8836f0e5630fa05cc013017206b4074819fa7ba18fa074c0130172067c0d68305079e0df41b783cb07a24da405186b725360c9494981b101d238b40d980ff09924a841778eee835b02e4060c03b0026111c00540b9833e004c05c8305079e0df41e593690d7a1ae40d6849525264cdc0d984990c7e0fdc95484c1267e03040098081026a38847598e030f6e3b4401f817d053611a49b144c19c760b8c71c44998d6e125404f81b101fe4a4c0d98013079e0dbc1e583d1010204d494d82a3254112560408135054639520d6c01301720c141e5807300ce1af435b86b9064a027c94981b1266e03fc07483f70422036c25781ad018e026404d8e90835b004c18283cf06de019c39188330e6e06b49b28160835b02046e540e98d6e027c0d880ff252606cc0099337060a0f3c1be836f07960f449b4807300ce4a6c71681ad2542033c2578099252a031c70d803f251d02e6009867d0ce202e4074927114f212161c4937e81d303a407380130102))) (q (ReplayFast.packedGroup 6 0x1f660f587808f9b016c16992c48f971e3c3c247c58eb61dba05bc059016d0e2e0b886a707090e0e1c18677071502e603580b88f8707ac94644c185c613020d2c09503491f0634a93488c530bcc31447bb81c24bea3dbc0eb282d1c3e25a870e8f6b07849d747b1812a4e0a03ec06700f901e6033807880ff019c03f407b80ce01ea13dc06b04f502b604a80ac8163025405842a781320a9a0d3c097034d02a604a80a88913026c244444b80da112a0b1c06902c50596034816482c301a40b044878136121a245c09b091502ae04a80aa815f025405747ad907620b23d5c83b10151e8641d87e88f2720ec3c9479f907620023c6c8470f991bbe41986ee8eb720cc3ad472f90661cba3c0c84327351b9e42186e68ef3210c3e147778f5a1eaa3b8c7ad0f3d1db63d6878c8ed71eb43bb47678ff61faa3b2c7fb0fc51d8e41388188ec3209c406475f904e200a393c84b0e4d1d6642588128ea7212c40444f78f4213da3a3c7a110211d0e3d087f88e831e843ec473b8f421ed239cc7f70ebd1be640d86f88e6f206c3fa473390361d4a375c8450dd51cc642287b08e5721143ac466590621992394c82f0cc91c9e41486648ae71fb42b944f78fba13da37cc7db09ed006637c80188deb1bd400c46f38de60062377c6ef00311bae37580188dcf1b9c00c472580d63a02391c10900d24aaa390c0a124450aa605082a88e3f16ac90d40bd813a02f22e9c6890ba50da6345836886d71a2c1b544938146124a24bc0a3092d0a0603982808563028415842ab81420aaa156c0a105590abe05082ae8aaf1adc2ab45598d6e15622adc6b70ab5155635b855488af01d422b417580e205d20bbc07102ed02460378090816b027405a40bb813a02ea0b9c07102e505c603881708ba31a242e845d98d1217622eac6890ba9175e34485d686cf1a2c1b3436d8d160db21b2c68b06c91ad634386b48357027c0d541af813e06ba2aec6b70ab9116603a845888b701d422d445580ea1152063c47f018d1c5620691fe8ddb015c8f946e980e6475233dc0131bd518fe0098dde8c5b004c6ee45a18026379226cc0131be102de0e780b689831dac153449980e2061c9454495821e05be038816e890b01649564483873a0b5a22ec2e701da0f4c18c444780a203cc95640b7813a03d405b43f58b56087a1f6c07508b90cd62cc859b09f2156a17fc7710e8d0a6e1fa86c307d9031e014867d0ce2031c9388484818f00a417d83cf00520bec1e580c7065a49da063c48d00520bec1e5929b0d7a0a6c0ec80c7026a0bfc9f48eef06721adc19a81a1168e186c5a242ff826a0bec1e582fb0d6e0ce43188eef05fe154419acdad0c364e7a17fceab0bba3ca214dc0fb25024acc01440c78ce219f41c480c725c24fa477786011d32178c75d40c780524a6c17d83cb0d72031c7278e671caa37e473285af0b4a127c14f832d1725031e014929b05f60f2c06380d3053639bc300938a85371af40ec86b70536154445681b71c020a7c19688ce8537034c760829b05fe3842063c02925363a3c24680fb24c60bec04d80db095e0cd47368e7f1cde37ec03582eb0aa2180477784cd088e39f473c80c7093e10043948487077f1e843e5433580520bec1e5836f066a0ce43188eef0c2a4e7a19ac2fb25363a3c1e585511d56384403580e126610bfe31a81b706664a5c446416790861d02014c0291dc502e6939829f256900a676c82ff00524a4c0e292a90136067433e867124e20e1c09a86b901721af41f781670ec2120c24083bf26d2168471f806903da0cd41428dfd1d163894703804b01c6069219ac0b91d910bfe76c80290172123404d819d0cfa19c49388387026a1ae435e83ef0ec2120c1df9369050a168417f85a11d9239d40f6806901da0f4c961926e85ff026c9388e331c760cd41e982fe877f00a40ce867d0ce249c41c381350d7202e435e83ef09b10e3604a80e30576011c0544335a4e238cc71d8e3503c603b41e9926f05660ad46418e3882cf026c94981c503664aa493880131bbe37549928dd11ba60b9c03481ed008a0cd40548715108a1c840b38dee866b004c15982b71906377217fd36900da254472182ff1c2d02e600980b9050e378a14dc29b1d8106c601a843e817300a4938809f0d6e19f4338838d0c5a06c4019935901723b6404f86b7036200cc9ac80fd2552067409a9271092a0cd424c83be866b49c424a8327067218c419a8eee89331adc04f81b101fe009c0ce813524e20bf406d84af099e13346d184991d7a391478b8e0d1e323c1c04c84c0893312643b04495892a38fa316c62d1db1136626c8760877f3b8c3b08e1709020efc1b88e990c023ac2316c6bd0d720fc401492710cfa19c41c68ee30ec249c40ce813509b3120471f8495077d126624083be892b0dc474f43bf877e30e2014ce5b1db20e449e48028891b004c6f14447888e39f40728dfa888f03bc0708e0e85ff13349fb40299cb63b6477180290a9e0bfa1dfc3b118c10a6e3008f2a81d301bc07441ad8e4a031a0b3c4b1264d03a6296852901210206159803b80a203cc96240299cb6059c35c86bb00523bbc01d844328064efc77b86511df618f49cf403b80760a5c0148e8505823a340238ea100d6059c9a88ef5012e4e5405082f70562089c77984010102390408481e700321bac4228721018e) (q (ReplayFast.packedGroup 6 0x27c4898fb2a0ff08641fb498f8ade43a248cc919131e227c83f90e98ae2261283fc919131e15bc44f507da3b21b4244fc8a70ada227a836c3bd1ccd263e79589b30ada263a823c56113a5405e30586ca923315ac48c80a3013e405c77185670abe21d44d791a71dea15642ad8835135a15d427587e5244d405e2b388a69dc7027404f8ee29e2f20dc3c386689def04c49254ef19e2e3bdc1c88ef0a0271d7c3c5500b84ca0b52803c39d013a02841998f249fff0d0c094835a9f9b027404f81da9e570e7c04e809f1e55248649089198ace246278cc01d073e0274016809f1e31244e05389129f6b0ef48ef4ef1813a027c7788ef69f630ae415a8fe49f5f20dc3c393569f373f3415b90e89f2716d42e349279e2e0a7c06883cf124e3bda78bc0a11e2e3e4c0db81bb20253e4e78b809d01423e4c0da8fba9f2f034405183cf00513cae10a81d8931f263c2b389849e530a7c30248639e523cac431813310e93cae095812911e53ca642e88950262229a78fc6a124613c7645c856f13893c660a681da9de33bc41b88fff207a06fc7cd4ef1813a027c83d9005037e3eba774c02d02ee05bc7788f1d1e323ba42b28f1e9e4f1bfc3224f258c1a0b6a790c29f073218143cec7630f393c7e29988b89e3b00b477a81769e3314cc4ee4f17813a028404f8fb120fa06fc8034f0d9e1a24c41d889089e1b0eac1de8958924f249c1de89fa9def027404f8ed39e2e3b4a778c02d02de3bc40c7818b1dd23c3477b4ef1805a05dc77a8153123a0d1c7788f078d2a3c1a78bced1202e06ec7df4f15a456213a769ced321013bee77d83749e1b0684785c09d013e41fc7d981bf20113c1e1ba86b11df71c0c4204ef985120fda710c68b1c413bde2b088a69deb028c04f8ef389f2156a778c3bd13c13ba60168ed502dd3b8e1cf820d03b13b7e04e809f041e076276cc09d013e076276ac09d013e062c0c781d49cb70e7472d4ed3a01606fc7da4ed1836a06dc7cb4ecf847a08fc3424ecd8b56166a765c09b09761e02764c2f103e24bba763c0f705864b12762c6970da13b06266845a9d7f0bec75ec3e5078d3aee02a80909a0f17c42fa85ed1a0d212642488349d7316d48f14eb7a3c21aba759c56d1ab93ac62da85c89d5b15b469e4eab8c8e1bfc41e4ea99c06469a6ebcdd708953a9e01e8ea5893e02aa750c551090d3a6e02f814c9d334aec38c80aa9cff011c73f41a385f60f1a006c4bd0c020bbc072849f01561c4c3bc8489091600340d18dea9d271f8c38b4e91a6c202a2747c0a10602036a746c11d24b13a2e37587089d0f01a4a1b4e8580c600e2741c0f903320242740c2e304560ad41534e7f893e0aec05692cd063539f608b81769cf7146c73cc4cb08b5391e2628e469cef0d2c1d183669ceb14a421c4e71859e39be07b92c49cdb16ac2ab4e69a4521e9a733c29f0c2e4512732c3bd24a9397e26791e89cbb16cc2e34e5b865a0fda72bc14106cd394613083649c9f1b743654e4d8d4a4902725c4f90aad054608881aa8297054400f814a9c93185c3684e47881a115a722c5c51c871e7c40b4e418db21b2a220c60b0cb510de21b8023088138fe02e8e3b880e10e271cc76d06b138de136836a9c6b05ac719c6a70a4d38c635383869c5f1b8419c86529c5b0e6c134836c9c571b7c3654e2986860ed41ba4e278cfe174c2e88063081210e2710c39b0d95387e1a583689c370e6c1b34e198f3648a433446078c2e181a70bc21507e1385636486c30ca13846370833907ed383e41b86b09c1b1b843654e0b8b7a16ec01c4e09813602643034e078d62380e52283d89c03084c06d4dff84d20d926fec345073137ee11a82aa9bf3026c04c8df09bef20e440b4df5865a0fba6f9c8390d6137c62da86089bdf0c041e74deb813612f43c04de5813a03d406d4de3880a11d422a4ddf80ba4ab26eecddf03ce37726efcddf208a07bc8524ddf83da07a40f890469bbb07ac0f4906c9bb74c643dc4dd99d2e01f26ebce9700f5164e2c98dd589f215526e9c1170355374606780cd0c69372e08e81aa9b5f1a1490080390b7609ca6d6c4f90b1a15526d5c51f02ed368e08881c5035514962028525104d366e0728049095202b208fc1ab2522047c2aa441180ba4b12166d269039e016416682cb1089103e208840f0d09364e0a48cd587460d92664c05d19131f6c21c43e987d60fa43654c7f8a4205ca61fc6730d692dae1a58364968f11e40484b4589960fb2576c4b50f012b5e02c92c494f300f423784a900f6293e9b080aa93bf01c406d49518b661722456c2ef25dd212e07b805b05964b12423c3a50c1a0b723e2c22b054e1f14129484582920544089836490870fec225483b821e05da419c063087120c60b8803508a91d3e10080ab26321d3a417c7db087920b618491f890534c6c10048278996115240ec3450725206e9ab92350725206625480aa902701849c942d386b21e1c3d283d685a30b4c16886ca90231e0494c480d8f024f5a405c3090c6d202609e82590071200e28f8174900304dc19286f28ff71c2c03e47f98b66478a16cc4cd01b50b5616c86c905a91bc617186f1054d1fde3e784e28feb016c07a82d103a602d23f6c0f525891fae019811906ce09ca3b3c30901b51ca63b387288fd31c2c9c647e38e1601e23eec77707b11f6e20584090d09) (ReplayFast.packedGroup 6 0x456297ac1c104014bc62a981aea5d707bc2878162a5d3152c0d352e383de0582970c31307bd46ae8d5846f08e2470296fc4711e014b6e0f080e725b51f8e3f18750a49f06fc07080aaa2b306fc3a74fb79f6e456403a806f249e3d8a96ec0270036053a96dc17f105201e296cc2bb015946ae8d5847323594b5e41e86b29f6f456403a8fb68df71f84285427b8df6139a114c22904f54b4e0e392aca5a30a7c8ce52cf8c361792966c61b258f0ed476252c381aa1b8c1e652bf90924ac2395c72b0ef54ae630686caa56f0e7416f52afa59648ca063c0c70cf54a3e2868542a49f3da42318f60a3e720dc3c39232a2b3117c015801b087144962a99254a1a31ab4841c7271069003e3de92ed240a4bbc00781628f77025c3dd507b8f0e0d7283ac1e120f5414e01e92be9f6f3edc238846523013ede8b9846b22f13e0623291769e9b44ec15b91589e973d2c84181bb1f813d2e0df81b51f6d3d2634786ce9e8b0ec49274f398802121a78bc14f033527363c38358926716cc2e2491f9e2e1aca482c2490b9521ee0658179044a4a823efd2a91ec514ce3c4866881af449443d853301ae14bc94080cb02f2089483a807500de3d8c2338f6881af035c29989cd02ba44940658179044a009c00d87df0ace434448a47df82f2009c00d90d1123d035e79c8f81224a032c2998179044a01d4037890501ae24cc0c0847d251e10648f986a109da1f7c28540d781ae01c47a24905a24a032c2998179044a035c03889051e8b166c82949058196241279cc0d700e201bc7a2859b1e713d1689280cb0a6605e4112807500e601bc7a5815d23e63d347a285df1e913d2e89280cb0a6605e411280d700de4abc2cd8f4aa55f44940658533120b05e4112802700362414868d2af029a4a827c0c87b01ae166c7c0507580ea01c4239846920ea05fc86852458b72491295ac04300f610b43988708a54301c403792a0a55311a42379172a5331c1c94f844aa31f376c05551258dba1ad49549299224a177c8c751c58d4a24827c0c07500de4ad48e284731f014ad623484671f194ace30786caa55f1a9494542d386860b4a955c8c91cb94aa606b86a30b354a868df92a11e6601c403792a782f63cd2950c071237e01bc7a351bfa37e05fc0c09002a37f40540be904aa18705fc861487b90f614cc0bc853f0d4605e40658921044a49fa43dc0d70a5e166c43d512580e6443243dc07500e647448df85df224914ce43d80d70a66166c94c89cd088a14ec94049cd939a159c4d4529980ea45fa94bc0d500e601c41c186a512420f2a94ac3d725271ddc42a4905923e07f4482496f8f0e0d6a499c96f10ce07f449951f3939a07f44a251e1a3c247ca947c871136207f449f528d80ea01c4037905d1ec605fc85e528b80e601c41a58388a503258c2b3896ea4ff01c403790611eca05fc860487b90f6159c43852458d3a1ca4922527d8e1a1ef4234844b001201ea91cc1e703d248e2939c67f0d060902938c521032205c2935c4e30ff71fec3e9526780a203cc04852658962126c243842b0f661f1a931d20308ad497e1829432a4ab101ca16522b808e0bbc11582b90dde1dbc153522781ea071c05a522389f6486e20a8684830f061c0b852118aa6486232cc061087d195632a86c10cb1483e0fe920d9c061aca8ffc4c9082a124a8fed1fd0ac6158469051fd9ade34ee2b68d3aa3f306741ca4a43948647e450c8131164d47e60948133151d290e5218ad5025630528f9c85b10e204cc43051e1a3c2224409888a2a3c304ac09488eea3ab20dc3ff85c4a1d31a44356509f8d4e1a12839c6e32419416621190478b6a1712820c4f90aaa391c2934fd7884217ec2e24fa79dde0c243184ad78d92076456b81d69f43174c2e880631c7539162da8e450c053e3e30a85b90c0538e62198435007106c600f81b093d30ed41ec49d380ba02f24e5c3ef0616191a4cbcf51220a11948834919a1e64424300911090471e7c41149138b6a171c464ce39100d22f645e886e84db0274050860f04da0b7245ec09d01420cb413082d4916b09841b6488ba27e3fcc15b915a90f3188483347df8fbe1f94289486f917a222c795891910de22342b788c890df14ac7958ee910de22ac45a829f014214e442e815d20ad21be2958ee910f2068404f809d1f66029c0508539132e2624437829f02ba410243cc9130a563cac774809d005a007429c814913a6272c4d7898b10f2029c095815d1f1d274e77480d10146027c2ac83cf0b563bc248cc88b1e56246446d88b9134a029c4e989e1853e27e24e9c09d01423f5a445c9191116273e4f48567138926ce15d8fd69117222c77a89cf208e26ca4e7c88b1dea159c2af89ae9117222c4e78567135922be26d86449117222c2ba88af124f028c04f8558914f229c7d3849b1f41229e24f84a320e5222e45388bd073e143436e8ee901a603441e7859b07e20834445491381a200bc140488b8142027c84f916d077a0e44445815d20b122be45789d30afa2782457c5770afe27aa453c50d01a6244c2ca809f115e229c4d989af034215dc84f49138a1a244c49048af8ace15bc45749218dba1ad2489c0d30146027c33a859b0ab922f64908919125a22f44938f2b112e068448988bc924f3cac44b80d3014600b400e809f123a36b42ac85391d9a05244934913813a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d423e4c1fa8f6307aa3fc61723b547362bc862109024732a3ed2c503b951ee2b4855f180151e62678594a8ef03241128ed8a8eb033c2ca54738d2a1a4c61e5471a432516aa37c2f705554a1e09b9287040151b62038492a8d71a3c9254f498c2e3d22a34c4c728cf512c24954658c16390294ad2950da13c9e41e84db0bfa3c9aa31ceab2561518630d85f10c89517e2668454a8bb09242fb89cd8d1e27328f1c407092d273695891e3106e19844e6545b82de149a6cfcd9f0ad2157c69c4d9f9b3e158c6a14b3d967a15ac2b48b18967b350c2b88b3ca75304a40fb93a89b4336842b1855f1a8d36866d085691a79307e6018563183d51662af85691a7d515e030843aa64f17d499393e8a8ab16f412d85d2a81716e4a054b3fa8aa2c742b48b3ea8ab15c42b58d46a8a7132432a4b3b967615a42b58b1695f3514c651857115f1514e2b4856b15e12cee6a0857116752d06a298d490ae22d02a29c5690ad62c7aa28c5691aa1513ea278ad3980615c4569544f8ad215ac566544d980a15c456a544b8c164ed293cc62127d249e476253ed8c164fb2a24c563161d35a6628856318c92c966b4855f0aca2c926b4cd690ad62c8a37ec6fd0d5d511e65894458ac63272a21cd730ac63492a20cd6b0ac63472a1fc3b505a550f675b9046a877158c6914d1ba876158c2af8d1aa87734642b48d68a87330442b18bfc966b15bc59a4d378ac215b469b54378ac23692a1ac5610ada34e259ac5610ace2cd2a19c561172150a62b09428a86315842b68d3ea857188434b86ce9c1f0d0c4158e0ea85315b46004d358ac215b42b38d34a84f15b46a454258256292aa11c571171950865fe8571159d507e2b68b1ca83715b458c541986721952a0bc56f158150562b68b94a82715b42b78acca82315b45eb540f8ada3012a06c56d1819502e22285f528161ac23a9c7531069502e41e87610bc90a662d98691053150261a1869f0e4d501e19d865aa80b16e43109382a8070ce41f7536da6da196aa00d295258d4df69be865aa7ff04c45064c2f985e469a1aec6b1106e1ffc3c38eb10a120d72060c33b01814fee2fd9058a7f31a9435a53f78ae234729fac56d162d02f602d80bca7e70c2c32a53f184924fbe1a18358a437104c90d53ed8db219429f5c24906b94fa62dc86210c054f9e0f99388a7cb132406d4b15962a4f8c587856916494f8e2b585711a352c562b685670ade2c529f0c05b25594f7e59685711a454f7664e857115e54f6e19882d6a7b30c2c16b53d386864f4a9ebc33127994ea61da93a8a7ab10542df53d38bba0dca32bc4c90cad4f4620684c509254f3e3108ec48fbb1f7442a53cd84ca0b5a617c343185d18262fc8608a0f741ec35853cb8f364f263478df28f3f205c3cf9046a78b0eac75449779f6e25da9e1c3b51d514f06019803505620364a1653bf806a008c0a653bd8d0e1b6c36553bb89f600e29b3d3670d614ede19882dea1a316e434890d0a46b48d440e480587624ac4916881c8ecb1d9440252478cd2491c95853b5882a101c2e8423f847e08d42e9531d8d224c747c753658be24e7c9b2884ea76717c487453b18bfa1ab29d7c61b0be2477a9d6c117035d4eae61786b2a7531e2491953a78bee191a993c68f264e205a9d0c815104219129aac32d26a94e7e34b861b0d9d4e7630d8d86a73705748335399826604c4510507ba0f620da27ec4fd0d0918262da860920b14e5e1d492bea72b13f40b68e32a72718848ef53918af244529c5c57f22d939063438e40a7131b7c2d753878cce1b2a727c6871c9d390e6fe923526ad18267218608909321243585383888a17929c0c6170bee476a3d6c7ad102e18229bcc61b1a194dd630b91dea3e747cc8d3536f8c0e185c3b188510da14dae81390350d9a40c29b2c83925614d8e30d8ec4a6c3177c8ed535f87624c8a472cfb711c94d6613285d8a6ab099416f5353860619529a8d02f202a1694818534f9f6e258a9a6c5f920b107e609981f920294d26088814ea68f0ef49a5934d0da14d0e3108c34a67b0c0c31a52ab8bd64aaa935c0eb24d548ae04a922a9ccb1a6c732480984ce20223f5c10f0fd5130604c84c0a66f17b48ea515981c24562967c697259d49f6075927ca4cb0ff49324f9b9f623e6a764c06b1d914b6602392d89033039440c527185f6340a927c6df0cb529e60728a788e1f03bc387472189621c82735c045249d398e08b92709caf0e8c72b4e618bd6397272ac3b524751ec606f87b09ca7025c35b809b1cc6486473080991caa4da472993cf0bc639aa136c3a104d94cd60a08e76a667016c1395331812e02646fe532d899e0c0c06d532b8996146c6f1532986160fca993c8390d5d4c96475856d11e14c766fb86b0962715845895315884a3ac2589c56f0ada2c4a989d3130ac215b453f5313951a159450853118d4e1162985c61b0c2a3442684cd071a113a4601e8e90a613014c08781890291476e34791db0d9d1c861fe849b090d08ee11d87209d23037c7488078a60f013c23685c308594c1626385530b314ae61d286df257118c611982808c5f18bc06c8630a607186c368884f0f261eac1b986610bcd4bfe17380f10c864dba97dc0970212079c94e5073843e41cc10e51d58d2216cc8ea86aea5f31c5c3ad82528cdb19b433385268e0b1c143675159808a) (ReplayFast.packedGroup 6 0x14f40b591ff879638c266dd5950c9e18e48ff8cdb0aaa5622acac0db2a4644bc32854538c165654acc85cf1f42389c3449597079200a490e825b06aa1a143548d1b0a3a514aaccc6890c16174c33c86810ce6322402b8294ab2f1b8432d5595a43a182c344833b06525644121826b0b9e096c14484391f420d5424680310fb6563c3548d1b2b27164c06d55918652182c34485d30cf21a0433985bd19120a0402b8290a92b52542b3856d19c5563e47289771f6e30bc485425d8b7a09742e9423f847e0ac2ac6c0cd04493a6e0ee81d902223a6aac5d5232a655626a91951cab0f01840a655859dea554c01c4cdb8ca2133c31c4c8f991e336aac1c5bd21b913ee27d8416a95b1a9ca565579874607740ec813d2af156062b68c1c839b01840e684390812156aa22c58d1c954cfe8778ff3057244fa953c56128893d1e8df8f47254e3cca31fd33f0c7d195e32b8028aaff0ad41eb557d97ce15b45f2557b856a2072abcc09f0071559eaa28224a25f1b0c0ee50dd8c16174a4d9d12f13664372a70d5370ca93e6e7cd91311fb20aec86f4d7ba9c235eaa33c0a32acd514e3058e270aaa514ca3355758d6e55d2abbc3b1072955d6a9a909eaae72f9c2b08beaaae31e643c3934b26ae2f4aa89c5670ad232720d4c1a92a2555be17b82aca13f13e484f5157853e0e4a876d1571fd20aec876481980922062ab6c235055d55ae08b816e95672acc5248a312ad30a7c7215567880e00e2ab2c4970b76101c2eb55638202058aab0c309079d557e18082b0a85f50bc0144413882650b2aaec17107111e263c48358a91b52342ad555b8d3638a2647c3ab191d55661d883d8aaaf4cd41a5838aaaab0d2c84f438b87160e0aaa9c50103525544a4f855aaaa315542ab84930352480a3e5d3ef0f9638a232bc65725f93bee3478efb247d553e14f9234988f0ec4623554d807e01ea3acc7590c09335e14f8cd699170eac14f8c8a9b5736ac0cd554b876232eaaa4c3892a8f046c3425545819a0f2aaa1c46708e63d8a27ec6a709f955062e9868106c954fe2e986810b7616f41b5953d827a00e2a9dc34d069e00e2a9ac3512a69545603980d52a2954e629185190d0954de06680cf0c7138d621c84051c6954d61a98038aa6718e432a51dd8d1e4772382c68f0e09311e1de8c46aa630f2c1c2552fa6ba00a2666ccad0ad23332621c621188554b60b58382aa1b05041b64e358a8a38d429e4aa7aa1a297a551c3b107252a6e0988cb095332a64551857f15352a865538577154154ae8b48551212d53dea7b9529877a30eaa93c793109d549608981150d0931d63478c74aa47033c112552186a60e12a8fc1db29b63a6aa8ed25903a948d69ab83b12469546e1de916caa333ebc958551787624d8aa8ac07107960e0aa89c5010aad544613282dcaa1f1ffc823550d8ac2298a9c1c02d2705542e5c0856317093f5e2da8fd69b3b1a3c3498d9caa131a3c34a8c8caa0f39f40eb4c238c36464a603cc070ac6308a13dc64104f5541630893bcaa0703341e65501880a1162a7fc5b50c0553f61498ebb051953ee37186111c414ca69ba94ab07524ca2a7cc5610ada3152a7bc5610ada32824e6c2491399539e12493aba7561984a7354f5a9ca0d92a79c3b507ad510e06692c4982f301c2b68c16a87350a4a1c5383803a05347e64d6d8c2a4e0a6acc56d1ab134e669c856d1ad950c66af856d1a4d214ea1894428ed750c46b946cf8d32214c36742bf8ed60afa63ac6990d3631d2949d2930da153c63ee92c6a9df162c3e8543b819e1672756cead0ac250ea756cead1ae14f9e2ba93e6a9db319c2b68c56a8e34ff4a3854eb8ace15a462854e98c8649b21aec24906b9214e429851290931a3c42454e7a5ae171aa01c2e701e249ba9e4c4ed1c1d3ac637094028da71b4c9e4884e9193232475854e584b2099c01c54e38486485aa70c5670ad23492929c6a724a535066a08d74a98b159ca6254dfa676138aa6ec7790e254b5e3af92d69c1f1a54707507d867619526a0c56d1a81207e83e881ea8030ed430b94008e6f06b439b8584a9b7076c0ca81d8a9b3188430a8dbca9af0d0c098835aa9ab159c6c554c184925302a69c19d03ad53461218364953315e42be8a98a99f16d4302476b8ed6201aa44c567291152462b39490a99b0d0c489c249122552c6a5883d6a99739a41ad54c9804200cc0a654c780ea0b62a62c5691a39530e2f78e5ca9830d0c95554bf98d22a3c0ae8d60a97b196ca5dc28908f952e620783eca96f184436554b583ae076402c814ca967033c2cd51dda3ba1ac2a58c6ff0f5152be13485d4a95b13ec34254ab8c2e518a138c14504e20daaa54c6b50d4614faa53c47b052152963f6805d03b5528e71c85d0a943185c96354278626191a6bec6750ab535eea138d7c9a8b15b46a24c138ace15a45fe4c03982615b46014d479a8e159c2b48d229a8f35ec2b68d46a93f131c249549d8ad2347aa4dc6170626518aa4cc60b0bb11fb60eb87ed03b5525e30b86449a6b008401b84389a3734d468d549599ba15a4679549384d61762841c6910b72420c9d954918abe33c2981c69b2605523e1a1869506e55236263859aa9173edc43354898abe35ba520ca410ac228f2a43c171070552162de825b0bad4a067db9280a907131ca3654818b721854302547b80de)) (q (ReplayFast.packedGroup 6 0x572435a86a3171e1a945b2868d0ce61b3c5a984ed0ace2e4c29c853514522e040ae81310be617bc2228b99172a145430585d10fce106437d46cf91822e6c36795c98db6571e5c98dff8ace2e32367c8c1173623145ca8b9d1bfe2d9435a86a3171e17bc5c085350a762e4c5148b8d0afa057427686cf0c422e5a462c269118a0d9436486c3187e174a462c6770d021ad436085d29183230446285ed0bea17c45ca8b811732182c8f39455086a10cc71c8b8d0ac215bc5c89553158157161da91dcab8713b4a19c347105537fea198b9b0d4a1ad4361924117320d2c6ff85eb172950ce1a59432ab830d9436485d2a867230446285ed0bea17c45ca8b81173209a430583690ba61764a2a8e3902222e34a1984158cfe155c2ad8415293d1fc62c281a725461fc2adfc61b0be23ed24e5c61b1cba4c343ff83a91042272aadec4db0842208e32288230b8956ee4268851102a1bfc7c7849d0c9156e630b943d29fe126c3224ffba33e457c7fd82a9056e4532a01c4b503e2500aadbc76110a156d61cd8b6aab670e6cad8c26916d5565e0f883c11e2954be19c9596a61b4d8c9868e60a743083414d4f1581e212d493747cb8b6a1d7c3b1952f0b8d1f269d08602897b018ca3344918d361f2a245c69b1e2a48ea006c0f10921001e30082e9097a127c00682b70012001c24482a70ee61f22006c49f056e180407884bd001a02b438987790342122a9dcc067277156be078831b09ca1d043c155ad807e040c0da80e71567069c559807aab5712e4200844a87c70f9c1f186caab37566c3d255a98d2649321d6c3ad07ad569e3d9842cab4b0d14a3555a38756563a8fcc34723f1568608084f50a25430e13c85e6928b25141da891a9ecf418c8618f66ab3f3edc4b5559d87522122acdc7992b1d56663558540ab2b01cc0388382ab23159c2b588a2a54f0d0c953558f868a0e52288c4ed0a214d862f19360a637039c0ff931b00f546d623291b4ab1722242be8876ab13246c2be892eaae726342b38569130155c62b3898caad31a9c94555518d0219cc1c45541868a1c9a96bd2d71cb93a2e745807caa630d1c1d58372aa5f533c121829705ad26c695682de931b26342b689b0aa5b3b3c1585355873a4d5293ec4b324f953de0bd94f6aa1b0e8ca8653e387363842138c3a304e149ee371927a966b15bc9f14b25966a2c92a8fc60f26b14b6607192d884bb183c12e4187821e061a91cc1df247102e615180b88f87025c3e1400f80d2003aa8ec007002e12e42358dd9089553de0f095629baf11bc021807a8f6b05fc93e8469240a1ed400a80051bad532e030921d0291521602980909ca30e847284c6b8ba2515471c4c5b98d615b462d546980c210e2a29c34f06cd512e70186aea6fb0d14953c129249541ee17e8d029f43532caac4e9ba6fa1942063c60b018e0e8c13495409c6b027c051855a9b5f1b0c32d4cdb82da0e2227ed53509f9332604f80a3066a249a063c60b0d12031c1d28265066217642e982df0cf21a043398cc899630e7c10a8e10980f4a9c55acca10ada32c24c5c29f1039148e2b0856d13150d561c182830ba605a63408673070d031e3058523249e182c06394930a460d542ec95970cb61b0c0b495891d360334ac54355a9c24b120b4c60b018e148c32d86c30d12389ca4294930bb217442dd83550cf2565c33986812a2a05a409c8039013e0274a8f4169aa2a1b0c7e68daf02d22a9e1c48387153709fc1e543558486493c1aa45238c16031c2e886730d02176419c8329050654c430580c70ba219e43448e27290a524c2ec82430b760c2c19c83551c562a6c19d92c505120ca429181d10a8638549c485910c71148e55381c90a452ace95187088a4707cc2a194450a452a9e0ea956b15652a6e30580c70bb20a0c19483390ba219cc34095310c16031ca49833b258a176414483290ba216ec12194851c4e0d5436f8a9b0272480c31c86509537083c0ea819b0a5a39f21aad58f1a36554caa895852406166a063c60b19b61b7c063865a839b0e7c10a81dc818f336c19c833b08220d540638329243a182c71381cd2b0e545454d8aa70392156ca348556954f075404f8e3495370ce4063921d039a561c19d841106520c2c305951d03e60f2c55385230486174c3408a9b070d2a9e33b867307160a0c2e94a9b82a6214c756923f107e210439f877707be2a9cab992a71536060a291c8531d5a48fc41b88410f0e1ddc1ef93572ae5073666d8339067610441aa80c70652487430595150a4610e401885bb2896174c12182832a5a048c0e6818b07060ea44298ead0d1e3ab483d91dd0c42301a291c20f003a0184a2943558dbe182c34486cb0cf23e84a9740c786760ce466d921d0c16389c34495910486173c12d828905063e841aa80c70d0a38ac208830b243a1aa42968dad0a46561c55981f31c2a184c4298ead247e4774420877707be53da559c1d51e8e06745599571156a28ccab48a4aaae348fc41b88412ae21ddc9ad552d841e514e0ea92591c6b036c2c7938899b7336ca70860b28a6336c32d86c32b2e389c208959904d6562429e8439005600c471a8655105a133ca96827f0c7156261128e9a99b7514c19d841106520ce466d82830a8a14f41e5952c99b70ca419d8339243a182c71386890ba619e434086731912007400d806119b6) (q (ReplayFast.packedGroup 6 0x1b6c36c82db066a18d42ac8281132624c450088df129e27ea4c9c3b113ae264c4689391119d275e05088d72c6227da4c9c3b101420c4c733915d13ca15e44ec48bf932624244868953117e0a7c4eb4e1588f617624ebc95301a603440508959077a58ea4c9c09d014221bc307839d05b52496068802f050224924a7c31307560a7c8984925ac6622ce459892c921b0274050900a915744042ef9160911b0344017894f13ae22344f9892d050217ac4ff88ab2c4e22ce4ab83ab203122ae4ff80d1078e401c44a489781a20f1a44ac0d110de0f1a446c99301a60344018801d005e22340478e830322065c1e782810c7210f4b138655051222542f790db121a0eac49b4895813a027c0ea89251de222ca446c9930db2034c068888d0d6a19dc31c8e150caa0a241b2488d9326007406480910a5e1b6406980d1005e14d414086391c2a3a6ca0c865528ee1834aea828910c60074016814702de3ddc44b88b3112a223442e88ab049205748004f77813a027c7c885df1f3135f6051809f1af9264e051809f1eee19d44c9855b2c6d264e7bb80a30cea027c2ae80c9003a264c29c85350121264e31789929eef3e5c06980d10146027c4ce86b493af3ddc72680d301a2028c04f93f90d72267636d8635066a15644c9c9d7132617ac4ce49d78146275c50089e713ee47344ed49d78bd6278c2af89d69eef27cc7bb85eb13fd3dde4a78a0301a6034405089f91eee451c1d895ef0696394446d829f2c7718e4b18c621228957be050809d003a00bcaf78273051218346d782daabdf027405095ef06620b52af7c0a111b657bc14f90dea28f0f44872c0d107953dde4fc8a0301a6034400e80a1005e255c80388db053e3ddcaf782730c7218848724f7792ae401c46d829f129e0e6c5b582851eee269287cc285136543d605180a12292177c87c4f7793e600c400e80a1138a10fc21291470bbe43d24a7cf3b1ec6176c4a785ef0bd63ddc4bcd63112f13dde8e28e4d01a20f2c0698637140225541d88f76929f034c06889f313ea47141e5894f07623ddc72686369e773d8c2ef8f3a9ea7034406986389e77034401782810142027c7a78f3b079e0e447a95639836e0802b1bc0d30b3214ac2ce4c8b9916237a7aac0a11ea958d606880c9013a028414a82dd067d58ce04e80a110de0e741968df50d820b6a6fac39d1be9235e46b829f13ed58c6018801d087e11f2ae0c6730cee5702b17c2612a1939063068e40ac5b06ac2ad51238bf6448ab15c3a104c20b5aadec5f92b794a4e1d892932ab158a62129046946b03e475d4a09946a294c0998a08ac4f401c4375625843214f2b11c6bf0d8a196ab10c5ed0be230a20b1c10103de058ab0fc1b3231d58762a9859482cb04040b243d59cd20f52965c69525964fbab0dc66106b13a5e74b95aaac330ffc37380190f5e13dc2b1842aa5074a0c2e256178ae229eab0ac4b309c53c0621b8f00a3db12cc8f695aaa31f0394ad5849f231d584e0f695629baf03ac6eb5611893e49aab07c2191c21583659b85611659512e34a944aac171afc36291faac1333d42fb8cf8ac0f1a2434395a2955b17c45565605949209245574adb965a04c456d55a39b0617ac6c64aa98f32568a550c5f10d1228fe2f68d8086530ca413f8292942728fc509813315152a6654c8aa115510e661a2829f0731580e9da8492ac03443c832837122dd4f661d5919d07ae0a5c9ec55ff86161f2aafec51b0e2957eea928038abf305442ad52b784ca183c95b55f784ca446e30785d2a1ff03e410f44fd89fa00e283dc4cf20f53f4e3058650882713e42094d6d8be635b2003d11b223e43fc0038fd2abeb00f49dc55f385de0bac1719100abe31694102542f8d920762943c6b70d95473e08081e1250d46f6a1784070051448e75b93faa2430ef41a38392a233133c4055019a2ce177c8814ab9a61a2ae2808c0df00f91e8618182b08f2f46741d587968a2b1e4c3d083750cc61452806d005224246ec2f191cea00b401488c85db224540162ef85dd23793e668068f989f2340147c8500da03206dc8065005a00a06dc8085087837e06ec84355ef93e6236c12488fea5f3011c15d92f925b157b61cd83f6abd708143bfc7330efd2b162b18ac48fc700f43f155e98212058aaf3c109034d57961cf81d89d9f3b3c1555125898e4492af1c2b705c60c623bec77d063141160f19044abc300f403d55df88fe1552aeec3470729576e3348b5a90b74a8442d4d9786fa0a6a0b0c1e11b2e0582937c09905c60ad4937431f85c60c7a889c05708f60242878c73b0e39436e86d85df21e2170c8ca50dba1b6170c88955d9822e05c2aebc0530299575607c8224aba7131420683ecaba310542ad855729061752717c60b1c5d0dde034806b06ed573e322872129fd572e933828a890718342414b99a5921bbc27995629453043c0b946fb826225ba367c6fb17361b3c2f88b988d9f1bec5cd86cf2b9523061d891dc8d9f1b3c5a986fb173628a44608b8f2b9e2e5430585d904863ebc8eb55cf8df617b45cd552f84864d5a5c6c60b2a5d28a637d8b9b171a10644608b8f0d9e2d4c3808a290ace14dc5c9470189da04c4285870123ad5736106839f1c21230646086fb1736572e2fa8b80ab93090c61755c789621392460c5292b8d018e03182728fcf04c45c646fb971a) (ReplayFast.packedGroup 6 0x27e42dc83d111fe01dc14f89930c26181440b922926ae090c14a409387a2001c0fc80d301a2032405089ff0126236c19f831313f218cc30a829f226d024e00381f913fe0f440498223054317ac4f9422393ca2432049c00703f2088c4ab82a113fe23fc49680d1078e0eac04982d306160f5c1ea8aa90f490b4e1d588ff0686027c16983d521250b4e04e80a10626236c16a8243264606e43c44093800e07e41118957125a0eac06883c7054227fc049817911fe027445c854f05a60c4c3218e911ff10b4e04e80a122620b4c7f28fb11d21153e06880c9067e0e9476f8d468543001c0fc822312ae0a84496833111b62784185879687ab0eac47f809d005a00740d989c5029e04cc76883d524650a8615083358d9236ba150c00703f2088c4ab892d11fe034415088db078e0eac4eb824327de1e144fc932113150a8604e80a11e49088e049800703f23b8c78e4093800e07e447f892d00ce028c04e8093005a0074443816f066a22e40a381290542400c8158f95205a04241114335800e07e44968887005a05bc0688f1912ae0cd41e383ab090342ec0bf905a866b255c47f892d110e00b40b78897066a07441d5905b076f05f481343359f9a048c4348a028543019c051809d0126027c821909b1f6642640aa822382ba100406f803d08d6547474541f9844607e424080d1013e0f34150895912120ef484b42a18902034411183cd03f201dc06980a1005e027c140829305420cc431c88b305b60ec464542dba146177c84542a18446120403b80d1005e0a041488243079a07e40698637054228049af88fa844707e4240801300ee034c06880a3013e4fe472690e50d821b0c36d86352c6a0cd42ac82230542027c4ed8a0113ce15e41d890a4854317ac2f982a1120227ec4fa83450b7218541328f2111bd0a86051809d0126028404f861b2122429c8568fb9215e0bb41db84b901be57d2111c09f12b225544a689490c3615e485941f9890201dc16d81f9044639344aa853b0be624da111c95901a20f2c0698ee91212088c1de86a31afa16744a3938b129107e606882db09020f2c03b80d3054207e41d8854f1dd2088c3518d7d0b3a23dc9c588f88a9f393447d853b0be6239a0fcc2db090201dc018801d101a1a9429c82230a76063c76a818b0872153c4b8889b03f2259a406c0d109020f2c06980a3014200bc77482230d4635f414086390b3a0a4c148830b048622cc802839105a644542a8891c8447032404e802d003a027c35a85390d86536c1118f1685430b6c24080d107960a847268a010a7617cc4be42a180ce028c04e809301423ba449883ab22d2459c82d91391fd211ac25c840103ce042406f803d1d160a849dc42db813a00b400e809f05b620340a681d490d31a6c33488250f0a05fc3c78e28901b12044064825868a3e82406c031003a032411280a3013e16ac29a85590872153c29189668a9f11ac8d542db8902032410e82da890303448e283cf2c650b6e431801d005a051c04e809f05b62254235848110d214d443a856710f91206240846b0a9e24dc29a89430ace25322a7c1f720290b6e00e802d028e217416d8481805a47140b791be85b7028487290230722409a003c48105b6223406980a3013e253c8e293f9104a393436d8335121a027c05185591156034c06883cb000e18cc04e80a10a9e277440685db05ea3d648a591331fb64524142863d01ca39fc870480d8146027404980a1013e44dc8488fe1229e45448a982e703d2038c03684b908ce190c24f880c8a9f027c051855911ae22ac467861b0a9d233e14f89fa8a9f027404f88cf0a9e3ee415b9094919f0a7c4ec454f81a20f2c05183910a9e468a455c8d10abe233a003c09f0146034c0688633013a024c0509005116657cc00388ab13ee01b42ef84b9211e3f54895912901c60adc0f594e893ef0274049809f223e42b47fe91c7238601ac07182b703d612eca744007814222cc0519005013a027c2ee85db000e4232459c8b30bba176c87b494f911a120448680a113f2236c4fb829f129d27de4468481121a236c4fc829f1eaa027405090f893bb02847ab828513ad264e4ab80d10142280c1e5862107624512459c8b3229d120616d80d301a2028424091c506720cb44fc863313fe236c14f86151eba453c14388b38bbe43ea240c481111a0b6c4c989e50662236c4fc80a105060a2414f88b28903223416d899313ca0cc446d89f90c16174c33f8e3513ba2694240829f014602847ad828721e927964c989f901a60344064809d005a0074050809f0c660cfc4ff826d0c1e57dc132861511fe0b741d284151172053c4e289dd02660684807499381a2032404e80a127f2393436086c32a220cfa4a7d0f30bbe44ea459cf590bbe3d3a16dc88d05b63cec04e80a1129e183c9aa95f704ca19cc16e86c30d6a22ca4a7c28901a20324437833f0c16174c3399241116703441e3802f050222ca492c6810ba922fe7a68fec912b3d2c7cc42db85b62234486889485b7223479d8925117e253c1d882db1326275e04e80a11f35264e1d8828520310b6e45f82db129e0ec448689931afa1ad24c9c0a3013e58dc467952b22d9253e498894f121a237a4a7c3ab13f60274050829f233a3f64898879b057648a486f93ef04d2240216dcf9701a60344051809d014200bc04f86c10d86)))) (q (q (ReplayFast.packedGroup 6 0x193e0f082008c9b193c32686ca9fc30604ad64fdf825204c457940138db2004a332c5b30d3a19927edc6dd07360fc27ecc8a720e13f5605282b713653f3e010803302913ee6066821c97ef2fdc7d9cbf1084a2fca417c061105d3ec636d86b49f4303d405d4f9b8c2e533a64dc3ab077a326a7ccc2f112f93a8625d8ea09f2f27cc25992989f23076402c81d69eef017c02d81da9ebb3764ad54f5b853e52027acc11527751e76302879d07253d5e0a88ef29eab04440d74f4f881e116261ec3b11879371626492549407280c2fa85f30bde37127a6c08f05293d2e2fb91de9d33012407081b71d32069a15fc2bf0b8d3cee70585d49e4b183413193b69e3b0eac0fb944a98d731aca2a8e0b1c72524a78cd3ef246e4b1a78bc6e10c1a0ccc32d4925924a4972789c39b2b6a017c92141438696050c1b44f11852e0e4a786c1f724193bfe1d281d69df7174c3648b6a9de30d2c9294ed5a2de44fc1c890a09da356d4aa24ecba962191a757c3a104c22daa751c29f227d33c62b68cf09d1700d4011814695b33a2c095813115b13a2e595812918313a1673f8b230252304273fc12b02622b425dfcbcd177e13745cd4e67814601cc18393e49c6f028c26380da95532aa47f38fcf056a3f7a714c6c10d920fba710d061205e05f47b24e17a38a15025c3c6750d060e1a5c2c6e3073e385a2afcb870abe2e12706d1191ddd208e2f585b3104508ce03982329b5f0e841a7813d1c6d36a630a85f30c89344e30785d69a1303b493642ffa2424d2c15382ff034d33261de834702ba3bea647c29f2241322e91f83b5108247743bb8613168f4fcc1eb4b43aa0e066a37dc3430df620dc8eb4aed8d0219cc1c24abf896a07c43c04abb82f2052c7a349e1873e3832468c0ed13c121f643e83bd11a11d2e1cf83f2877f014c5a34009896a039424f8551034e1d2c95d83bf0e32121c00480aa95532aa489a82b921d52aa615d82b721c5288e0778aec940b0e6c9214a039a1217b42f58d1294030174a3349ff8b56275a119c233128516262d2858893f7101422a49f7808611bc48e49f58a4205c218dc2e306351d76021846f0eb927ce234891c93cb0bf4a6349e185d24bba4eec4c905fa25524edc18f02e127660f28eca93af131cb0e49cf898e154ca1649c58b3e138a4d7d2050e1a01fa4cec5472431255e0f28956932712dc17a92ee801f003c225498f804602424c5c74109c526262308842930b11cc07584b5277125f607593b892f313341f6497181fa277a4b3c6431135257628d8ecc92b30464aa34957896a4e924aac06f01f6036a4a7c1b3035525360f182e70f01252604c82ed25dd251e0c7937a92871f6c7424937832224c628f95d8925b010448e4927803e3a0a48ec0eb00f92436078864309d10c6e15a831a8de31904378445d88ba0f4c0f195ea921316ac293490186ca490c02f814891ff392c68d48fb968615946d448f98c1a0cc4b1548f79422158450a48f3876232d2473cc870756334a46dc3b1077a310246bc8d716c20ef45bf48d787620eac5b646f181e21bc2468c87d075629b2467c631052921f643e8a5a9173311c64748b3a34e321a455c0e71e21227e4348a968ff71fec44f8ac302622aea44fc12902562d523fdca2b140a04cc511475d81d61fec44d4325864a1d720a7c061029d226e24d95c6912f4e8c03d4895912a17742ef8f12912b3abc2ed8ea2911b3a1c0078887802a112a43ec3b1149921a69cc942515b91e8e3d183d88b33166411180da908f31bc1d58cbc901b31dc1d58cc28f132e0c2b78abe8eeb33bc2b68cde8eb315b4625474799fa18ce2b68cec8a4738841cf814a894b11a42308f7e857b3edc9a7856d12b9001e003863307aa0e8c0a08fcc800f028c04f82bd02460b6c7798523000e56a4252856d1359148e479856d11d90af615e85228c6f18cc10783d48a47027404f85228c670af4012454fa34e48b48ce4025813a027c012852383aa0f52252d5a913110f564c7889e812702740508846805f00740178092857b0af416dc523135e158c4c242d3842a052215ec9270b56088a012c025013a00c4016801d005e0524abc814c8543009404e8031003a00bcabc4093866209ca003c093000e273a111c6b701a63322003c00701a600c4016801d005e498c29783ec83f3027405086c10d860b72049c00701a600c4049852b0a6a1152049c9a50ada2712009c3310ca5001e0498007002607e4111834b1ca2236c03b82a104d227e414a8cd5053e0c2c45c82bd014e2692150c3d5000d088e06980d10146027c46293f91c9a26720fcc093117a001c03b81f901a2024c0178281000e01dc148826905a507e606883c7005e0a0406980c90146028404f829105263c3413082db067e1b6435a86a31afa167431c900d116644542a88efe8127001c0fc82230126255c03b80d301a2007401782a106720a5413986391c5d0a8600381f90446236c05080d301a2028c04e89ff13f218cc30a829f22a23f8425289a48447001c0fc809312ae02741969007256e0a844ff4093800e07e403b809304460cc448682d28447088c00381f907ab01dc169c9f30bde25e2111c00703f2236c2e089f904460c2c14f80930c76001c05082bd05a611ac89d42d3807a17fc80887470e210af62dc809d01420af47ed87750bb61d62111c00703f2) (q (ReplayFast.packedGroup 6 0x468430091429c1b127c3d84df78d8a1afc3284ddb9dfe00ea6e6d36905ad372604f80da911b06440ba4011856a3f2a007c88d0022003a63bc69318ed35ce258849f09c64cec0564d718132025404d8fdc99ff183492744fda95a13f2623c7b90e6210ba613c6b70d0a2d362808b4c97a3083c77f4b4d89fe00e2453c8a71fb23e942549076968315c46904b37896e19042744b2f9c1a00a2302c6af106e205475582b50c091bc62b78d8c845f08bc3784b25964a077c0f39048964b41d481f4aff95fe079c0f081ed21012bfe57f81df03d2413257fd04520790ede1db8f5e916b0e8445a4afda9b236e257cc23b24ee0e12249c4c90925259e078846d12cd27664c48ddb1b350bc6050932c85b30bc4818902f15fa11e416c47d9812e1f6216cc075096a117c79980eb13b2409407e8475206640a400389f70e221d04272863d206a0bf416c49d99e6603ac4ec87d30e1627dc23a902893b312d422f84e50c8640ca178d031205e12d422f901526a203bc27187d30e16276457e82f3206a0bc481382e5204a0bac811845f00ea133423c8f331d1e03dc8088f9493b340bc9a89031096a117c80a80ef09c61f3c3f7806b13b240b4818901503ca4d4481784b515f22bf681585df20652be690c85470b0a1434ae949d9896203bc4ec87f68aef15e42bb8cfe95ef126c3014af3a76637dca404add80de014cafd45cf8b9e4f7a56dcbc5179a4c345e844c1856e1302569cad9143a04cc5234ad18ae234922e7c56f283d10ee2e7843a959f481c87a4ac981320b8c9774a459b923732520cf39268a56aa137c60f04de097471c47dd8fba4d8a4b7c3310d86110232fc65f12dd1d5e1d88a0683eb1b9c3ab8252834306840fa83a516492856acd83d8940f0f6452292b0913f285459c8561165d09be13785d090d321a444f8b2f0252307247bc561166d07ee0fd85650ae23282137ce0b04de1762447c25d2945068629681a084c7095c13180388eff03b418c877f040d053e90e814e8b47117c03e41a183ea0e941d0852b0b46223c0d08a072c1a23dc34786b1106e1e1c33491a322a2152c74241a1911e168c29583a103ea0e940d08a4103ee15948728c26834306840fb8129104906865648a1f0266468c0d08a8c959315bcad28a94911f07d44478a158ade15946b94a0b8aca35c2447c1f5074a0e844478a0795a21584567488f874214ac1d281f5111e224ea248b22911f158459b8a150d2239fc92645a38a5607d41d2839d111e168c0fd488f873a0e841d2888f03f72bdc2b08af283eb0e941d0839d237e07d40fd889315fe2bf45648a0b068a3f7ca3548938b46223e2b78a5f17ce458465d45a38ade32f20fdc52d0b4507d656985a30a5a0e841d29445033a167c2a3850d15b6281c57c8add1126223c91f83b122a2439442091dd098607d40fd87770e6e0ba49ad4af987420e942d19445033a14b45698adb23462886597856d163d281e51091a3140d2b6ea22819d15b62be42b791a3152d2be62b78a3c95b707dc2b7857121ca3492569c3a5237e168c29683a10a5251146e9858d1b5a0e7427c8ad315f24f447194a1f943e2b6c095812918352be60a583c9188e409c57c8a1f952a287c0998a4895f3409c6e9905b217605f40d589271ebd168e5a091c70b460e741d28af88b4713e42d185570aea45422d1c3a5237e168c59f4ad3969a15bc6c845a3874a0e841ce819d16822be42d191a315a5471e8df83a5167d2d061d28b40a3870eacaee51bf8a560e9458a51aba3b23b1250bca110ace285a8d1d3cb229d42ee81390bb02f6416a176c2f105da43ca8b0c68f26f9457617187c4a2a706d4aac515187622122473c1ab2889236e46d88e6a29f0ec4ac7514b8cee19bc33e86832a59452608c8176a28f0ef491d4c778d2a1a3c63b50f783be43da8a2c1fd21c9249613489249fc3077c7f044a588ce129289cc0e32bc522ae0f088aa801b12dc006511f83d64ba27a7c033223d3ce625c8f38925b11cc496466b8cd63d3a4c4c4b313110efe0cb83be92bb132c4ae49dd81462772550caa12c0d120e06f95e086670ccc2415011807a404289bc18d2ba944d6264933ca26707147aa5131874654fa895c3532a9144a603492faa23f007caa947eb803e1faa88cc68b2aa9427e35b909ea22b183c9eb48cf919e0a4a880c0f51bbd43ee07a92d2a1f3017c91e50f781c258e287ac1e72bd143c611a82a8a1d70c0c6fd47df8fbe45f27a7c6730d0219e47a750e5aab2291491f50e38756436a870c39f066e08441fb50178d12405a86fc3a51c81436e1a38f1e9d573aac35750b3899e18d2857c12329a5429623090a4a15b186c34b909482b7083c2d7415782b6055c94e50a78d124aca852c5b30bde1792851c60f073a0cb49e64dcf84924aaa6e4c61b0c4237226e6cdcf0c2a3732240c4811ebd4286863906702fe3daa829c09500ce037c8295099871605ba84ac81f0c89208e30d8822a12703f411250918c364d8cadb85e6a11f018490e814ca11b2e0c2b68b80a11742d482a817f1ea141c6145900f860a0a02806c03b03353c461d48f10a01712cc2725007809210ac87880aaa00b09243ff87872c36171a2d1c3b1247e212442085a30eee5562800cfaf247d3ff619586e10e9535366a6856d1b013fe619b83f69fcf21244bd4fe5899e4c3a3dac4b30f69) (ReplayFast.packedGroup 6 0x109464941598d92148a06bc1c50439035628789d88197006c0a2953c80eb1b7c32840719e4e4ec2032c10f02e100ae4ac81708037019401580710736006c36e836500e719dc35a4071aae600ac2958fb72ae600ac29d853900e5006e065801b005601d4038959f0a561a8c4c680d70aea149c27c8fb72921032e29d802a804f17ac4e5401b805614ec15e824300ca00ac013801b019603547db886702b23f6c95083a9029225ec65888c512ea4c344b9415992c6019410a889881ab143429f40cb857a3edc286807385b2219a037c5b91ad900ae015801b02b210fc00d80d5004e032c0a6807300de09a414840cb80ca080c1cf8945065a032c00d947d00ca080c10a957282b351ec06a854501aa522c101897700ca085406a8071004e006c9508123029a150cab4850d1f6e4a349a7890b234e158441b883f12da1f8439f858d02b20b4a101c2032b22263429488e484072514032832d01aa01cc03880270036080c0a382bf04124a841f2838312361a3445d84a511951a3615f807100e601944a2801b004e0354101814704124a841f2838300de3884065832d016a47847ca868d014e12a444888a90e02228a346c98711d2243c37d898084130afc06a82030d1a0194039807107060ea44a2833901aa0822346c8770d261a34432485b8bee539a346c8610686478492544a5894a224437d88a2894b4a9c2b788ee857f006c01380d50406051c065894500ca0cb405a888511b222dc47e8129094a3e52101c94500ca0ce406a80710406281471682bf110a27f44e8892b13e24a840ae85eb07ca3f2c83742bf928a01941cd820306da386c6e582431c5a281448d868d057e0f948b78fcb0ff2248a15fc94500ca0cb406a830b2542216c42f88810b660afc84381c32035129605389a084070354013801b029103567ee80d5094a080a346c5ed0be225aa252c68d0a6e24ea101c0d50d1a080c296893a8407035445880650d1a2514185807500e601bc015853d11120ce4148826928ae26a4101883d0dfe27044b189bd094a192a4e0c07500de3a1444c49a984d226a42fe85f712e526d61cd86e304320fc24d4c065067225d42fd896b80ca0ce413489ec9163019434689452b6a56541d488b112f60ce49d7897481ab019406a89a90dc6222410c92dd0b5e2e142ba83a912d526a606a928092d73edc7f3494580e601bc149493bab222632472cfb712c622662b7889891130194038806f0432066a441c6e3073e4c02278c131249908264428883275e2222101c91b0d59060e10480bf040505660ac906303ca060a169c59f00ca01c40378027003613c481882d31ecd13c625f84f08d1b0194038806f041a1a3216cc179269e3edc4b58065019601d40388027003605344729573136a04c410a83f505b124be0ce91c292531854a1348e18212238248ac4b3089523d618788598be22162278c5610b0a1fcc9768843089613c428548e18a8e069a43dc58d208121c624e8e4490d70eacabf919c90b31a4430a8eaa81ab03544c085370ad2263242bc3a50c1e4ef2097c0bf00f50196032812f10e20af6ab9853705791a360a0819a83fb0794100412f80ca0af42b3856d131a14dc43540d58a6e55c2032c2bd03fa24ec03a807100de009c00d817900ca03540a68f4710f616ac294812f11fa274409882d9a00640ac2879030825f01c4037801b02f2009c0a685291e8e16ac039812f0d1a04c480f856d05b11a360378071003605e4013814d1e8e07cc039868c825f01c4037801b02f2009c0a68e210a52167c22f80750d2a469c41b88350f0e1f94a6b88f509da0574289905d1e6a400c25f812f1c0d03560328179057a117c49d807500e601c4037802700360354477814d10b23d1c43d81f30a5238844d491d7106e21043c3877707b20ea41c18915246605741d9812d20ba3cd482a84b31f311a3647088f50706475c1d48e0281ab07f44e0406592760354039807100de1a34845928d1fbe01944e38857122a0f347d2485780e601c41c183a91fb10196346806f00e201947b38fdf251a01cc845893b10ae12042f18fe52141215e039807107520e0c8a8885680cb24ec0bc868d00e201bc0fe8575207a15042d79515258612040328857875624ba032c07100de1a3449d903d02f207f42a08575271254542b085af2586120493f859f057a117c4a283b510ae24a42b68064a07b0af429495709fbf07f47ee4065a51a12cc038807300de422c032850f0b063cd482580e709c61f443e7858b0f023ce430f82eb20be428489a90568d1b07f43468fdd938215b44d04e078ada49aa346c1f312764f140f9893b00e601c434689150ada243a346c38325160ea43468e069fb3178c8ee4fa5876a12024dac07100de066c7a3948a9163494441b87ff048609a4a6189b50ade22c229dc5352ae507f694b81fc86e316cc276869d08464a0a0fec93b01aa032c039807100de0f347d285350a5e263406b95890a76562c11281fd211612041b8904a9f4b03541e6893b00ea01cc7db890b12f60ed480c8fa49f970ea47d2c07300e258027c5c6150c8924fe2d985eb0b8924ee49d893e9d1f1064285493b8ada24ea47cc29711f1246e34986951235085e10b83f69d0b12947c591b523810c06180914a894b4aa42528f829cff07c439b44d58c3213543224af78c2a2bdc3224e33a352))) (q (ReplayFast.packedGroup 6 0x34ea447c60f111d3f9e74d84cf1f33309c2d74ad5823e182c56a8f99249e3f7e19d8075000e25b429b8f3506163f6634880350dbe3a6c2678fd90b5e3d3c0f98fdda6ce301a7ecc21d0b5d3f2ea5d94989f6f0e8c7154fb587d216ba7ccc11f0d56031c7944f358dbe0ce42204f298bea0afa56ac11f15aa182c003896d006a2c546a6cf4f1a35352e15582f726a535066ef80f729c12e56266847c95ab047c35580c70bea2c2250cc3310c1a196a47dd23f10821ddc41b879907624004abd935a823f17b46838d4d046633fc08f88fb1afe188447991dc91f748fc41b88150ada22c65ca8d4b0f2b18842dc8f288ecb37942e4d3f7164d029e50c8a81014e28b2119c2330bda3502119c5ed2989076e3b285c8823f353400381db1f6e0ea41e28339196208ccb078e110436036c32a86131fca1324266811f0ab21e541a58901272a1a442f688fb0da2213c4588d6b0aca2c9a458c561116236523cac5ed11f61a3c56a856f27ed08ce19c8334842f007c96241db9a9a3ed47db83c503b628149f18da30c72133c26485591a35076e3558d4d1f6a085c7db8541000e3c5c19c83c5066a384431c9537099a133c264920b272a258c92c85451f321fb40ed94a500a211f210bcfb51a9a001c79a8fb7078a085c2668339011e1e54b11829308fa0a541bc837f036208ca7dbcd4d1f4b0ce47d24f359a9a573479a4fb5a83235327c8cf91258a5792195c6e11c52194a10bc6e1000e0cac06d8335042d3e96370833507dd3e66ac395d708f93d9e02e81dc9eb3196423e4f3b869605c408783669e6b2cec2fd8b089e5f1014a2f4f27a0c205fc7b24f07a8265082742d40d18392d1e3bb8b469a0f341c6c24cff866233fa734d617142128762b78a1c9ccb35e42b48d209a9b17b46a64e458b1e036a71ccc191c6f15b46044e0b899e381e17e80da9c071a4c2784e0184360cdc14d4ad5964e2b542788a189be730b46c284f1156137962b793f49b934d5c734935a9a9b17c46a64dab8ada2a026b6c56d1949341e2b68d509a07163c93d4cfba98a3502679c10f071133c6895955c8287099c0a14ceb8afa1c12672d2bf0aea49ea64dc21b1ff1326667b856d19cd325e9198c16992b05ec8e74579869e15e25f8c15510c929be46593e324c2087a465c39b1d611f0e10c829a82ab0afc0aa94948da715b45f844a588fe36b20aac155196212922bcc20f03ba4ae401d8dab271105563ac869517ea1d1c3e181551932399435886d30aea15e441b8c95192e1e648fc8e4a82ab06cc0aa88cb19e505560d981548e970a5c30683a527b505561a391a71cca57148728f070e9620dc26181e5228a33240aa87990ac21fc4abb48cba28a1d2a3e1c4a50eb21d1c3e188a919251d2e1a391a71cca57148728f07106e210426187990eee4484abb935b05c61d2a42fc56d14dd1f0e73293e721c91d663ac8c4c8f8305742bf848a8e9703b43e146338dc608543a544a590ca129415f454b8dc641fa252c8cb0366129467e8cf5189a33e4b048bf3077a4ac43e093ab28ba491c7da92bf106e07ac2a582470206187c30b879905fd129642f8759094a341c31983bd0d1e4ac495f88370aea1e649a5819d0aae13ac2d994329197232c432c86519f5232e64d82bf857e232a671c56f15c1326e50184a50e8e4ac441b88350f32476464d8c4d077a4d2c91d819d0aea392c2ab8cef0d06332472b8a7099374ac441a91d9106e1e642b68c4b077a4d2c91d819d0aea392c2ab86831cae150a346c6170d192fd65fa8c9b186d2fd61d583b1189d22161d588848f5b0a7c3d64b018ad62fd229dc53b16012c1e14f94ce96032c1c2b18b0098d70a7c6f84b09961215c42b58ce296132c242b48b00865f0c8c19780da984f033c10e45238a462c025a6cb4d184e127c24d8fea984f45d42548fee969b3fc48c284a322ed28e617190f294034964af249fd992215a464c49f197ea15a45f849ed85220a344ecc0fb012125561468955052127463ed843e939722ec9ff419f866e067a178c0f70175006e00d82f0938f006c6e449c18036309a4dec01b169913f600d84fc9353006c87c42638036098a137c01b04dd223e00d888e8183006c06049a180363cea4c6c01b1c6d261e00d8f589303006c7fe497b803628024a1c01b128512f600d84bc8ecf006c3b349778036382a2ccc01b0b3125d600d960a833f006c0cf4973803641ea4b6c01b18d525ae00d958492c7006cac94959803644c24a2c01b28cd24ee00d95749257006ca9d4923803654d248dc01b29c9243e00d8e389217006c79748fd8036340a477c01b24e123a600d8de491cb006c700480980362022416c01b10590cae00d832a91b3006c8fd425f8036097a06dc01b01b500e600d803891972c0c2b88cdc917704cc0958a38916f109453748b18d2637ca454c56d19210afe2b782be8a6707dc09485329147090c7c948998ade2c12448c56f141922262da8885853e1e72440c11f0ab121de15e8cf890cf140ca194573868e470c1d58f0724720f6408481b9034e059c2b948658ada33aa430ccf510bf15b467247019c9a2d8a332c76d0cc91bee1a2943d0a124922346c6ff2bfe191a009c60d002514ee2b885238aca3382252c2d919c2158466e42d98ac633c2169d1b72362154485542bf8ada2c0215ec56d19d1082600d94f48407) (q (ReplayFast.packedGroup 6 0x538c2e34abd96ce15bc55e4afb95f615bc65b4f2184ca0cb414a4e37842a073408895e496870e7c1068b429aef185cae24ccba93a35da0aac5f102a933266c58cbd25a22eb20aac155199108ce83b8c6c82ab055429b823286d709a469b836906ca04ec822423386d608cc51f836b04661aac2b6921286d708cc1b58d44999308cc6a24b418ace332a1b5c1550a520daa492d343182d0dae119836b023e54244928c6d152635946648d8e924b08cc7fe8233023e24942788bde924b367471b436b9682001c0aa8d3704e209a41d1836b027a268420c8123124a3c8429481549e43047c11995090d6220dc41a87e10f1e3c846368a931972438c6b24d378d020d341a7890f295d2496716925d124a051469b4fd982220532737c2cb1cdd3c86285856d09da34ba69bc433125534ce5668cbc968308cc58d48939626224c2b885651a3110be00c873b085d2ca65a0941b16512d062b785711a3d224e589889296372c6c5a04c05a0f63012621c39d065a152a620cab114ae0ed4533435d86ba17242fb8b4086bb2c6c2fb8de481ab45ac8b3905b22ca3fa406a916c846708cc78b8f2118860e94306833104c234dc32a835d0c261a44358883710821e643bb8c411a6617b49ec8cd29e4b45ac8b4916d212e00247f44f218466310c1d2811f1e420cc430682651a993c861198c4306620e94306811f1e2e19543098d4d0486310479085ed18593c869ab876d10821a443584d4d851a1ba416b4d37874a02cc7924c43846633fc58a4c419fbe47724d8cdcd051d095e010825713612d1e2dc8f20909334dca20463198d235fc5d292d119690d760038848846708cc1ae860b02aa001c31885370dbe01d49278e9b2a6e0c2c267927b1fb225b2424c26912b118c6119835d0c160554003896d07bb00d46a6423387ba0d741198cb1023e17b431843dd86ba310483e86df1fbe2d1c91f91dd109220dc42086130aea1e643bb86550b5e0c2c0f983dd0bda41fa5a3c11f247e47744208613168e310a83ed27b067215d4ace8632988344d4348907d1fbe310491f91dd106e20d43cc878f0bda41fc2ee95309883047c2f68c40a0fb047c19c907d22820ef48985141823e33e289ac1550a6e08ca898c11f0d2248fc8ee883519f22a243c793d29fbf047c2f688da86bb055458a86df06ba11043058fde86bb28841ae811f15e2322c15e435d86ba047c19c907d919641beab0865486bb047c15e835d0bda1722699c11f0bda321a609d53720f918c68378c8686570ce414a82930c620c1c182832a9807372c0a8836693c3182c34489e09513304c6014a6d906e20d43cc878f198644ac5368a890ada2eb49688d8a95132a248718d32998731842b68c6e94db312466190db14d944ae423856d18c244861d58cac962f235c1d895290ada2c5c61c5115987615b461c4cd799ae2dfa67cd4eb29d92b4667c826704b22b4287cc4f90352516a67cc3a319aa0db40a2892a962f15b43674ad18746032c4958366930303340678211079e2602510ca210ade2b42578d3dd0ade15b45784acd96e6323c65b46cf991e329a1aec6950ade15b43678b1716320d7456642bd857a17d6628857115c90af62b7856d15c505560aa85f519f217c415e50e58c4257123d6c3470f593506305826912b24374340827092df1834198896f26b209946a082de8da71b4c5f94f29877a2fea0aacf29023e1aac2fa80c702a933e62f88cf8a1571aac06350a1a87616ba843c2692a194206aa18f6508d645f283fcb79191e333a620cc411902321c8a28a56a0f7158c6104b4196822caa665cdb9199632148318bbca0ef15b462e4b1b8ade15b458d50758f0a1e3c90f45798d16395c1d181410cfa15e2837ccd31b862f1c831c29f0a9d415e7f78c68a09b499c9b4828ea0971b7c3295049a34e21043bb95c509864f0ca7981e51a11367634a8d9ca00748ccaad817b278540066b68cb49fdf15b462c4efba45a323a6d9cd810ace36ca77bcc6915d315bc5744ed18d560552732c1310cd136761a18ef69af306541f84bf9874a429a56ac03b03b929de4b791148e0b54940a441438d12427c2de896a823f17c43828ad5023e050c60c82692b82400a0a1cad5028605e408f8d9d069656cc1348eaf1c3e3354ad88efb2b821b248f380610292043c0b483891da209fc19f91130529050e3828ad5023e29dc2f88c1902862a4a53bc5f114ed050e0a18d7894ef2b54800811f15aa1c142fa8a7717f22b5408f8705086a38dc6bcc00704d235e25fcc11f17f236763828ad51c6d2fe600382690286387c09d89a094ef001c5fc8a7704d2050c6bcce1f1df604ec4bb47058be21c12675c56f16651c166ce8ad50c5e39941ab8fef1b1e361c3108d6519d635e48ee8705075215d482483b1197141260bc8b8502962b649b54d9d9cca3fbc56a8d9d09e141062b68d5a9ccb2b547329041152617d429b8cf8a08b1b244b6504195aa41042b68537150941062fa8ad5057940fe37191e4a07b26f42aa501b87522e12801c62f1832363c6c3862106963abc5d48af9053e45027fcc32d11053fbe2f88fef15aa17d434886b1106e20d440a91d92006363c6c393e9285611fc2a48ff8a00715b42948ce8a0032a4c7fec56d15093fe66d68d6e9fdf17c4732cad51a8b39942b38d4484b709ac12d80389fd715d4aef4d3b8ac2) (ReplayFast.packedGroup 6 0x1a44356883d0dfe1d8441b835709ee13b42b3856d122231742dc8c5911ea2bcc7c5882b287a10742148449046249ac2848a5110821ddc41f873f244a055c0c244f78d221ab441e86ff0ec220dc3958c7287b700641dd84f70ace15b41ed8c5689ef1aac58b43bb84a204b400c85f50b72055434886ad107a1bfc41b8815077631b44948b671b5e31a46288af728790eee34883a302aa1ab441b881518a20eec5b3856319f2319436f86b7202e31a4a1e84a118d50eee67f856918cd04b600c812d18c615b4629412d825a00641dd812d0032380ca08412d8d2600645298bd9025a4df4572412d84a200645ec8a53025a31b40aa86b310821ddc27b8c6902ea41942898b6725c205ec98b451384ca0e94a8f860f04ba529c6a6851185f20a0227bc1550d6620dc40a943d18a21284a7f82a58c2e31ba096c1550d6620dc00c812d14aa2f6c63181310cbe4c5a096c6ab0a82006409682a5077715b452842a584a2006435585410d2604b427686df02aa1acc4208777106a1f9441b87e1054a110418583df03e64e242ba85110a26110c0bd8e8f1f950a96276869302aa1acc41b8fef0b6a15b4415834517ad04b667f815517b22d9ca738c690c1651546a58ea280330a9400c8a8b0ada29f200cc2a504a2469c41e86ff106e20543ff8155003204b41dd866302aa09448d388370ffe205441e86ff054a006409683bb0f32117c27b8daf176215b44948b8e89ef0d5c8d3883d0dfe1d8441b869502aa13dc395c8151d7216d4a1e856d085234bc4948af30c2a3e3c11585e52b56093e12787390f7d0eee6b285b912522bcc42c8b9f052e0c2cb158d170c1e2bdc8238d60825b006412882a5025a0eec331c56f0ada2c421ddc3bb0c1609a430290dd086a19fc16d895887770a941dd84f78ada34aa1ddc1550d2a36e2096d0630a9e23e45cf4019854a469c41b878707760a948d388370f0e05544d68c0f27de48cc7ff812d0486049459080191ac205d468b90650ac605f46af8f691e9e11ec04389a0803326ac4d386950b6a50f41238e0f07fe006468b856309ed0eeea6b856d17fd0a9612891a7107a1bfc41b88150ffe055439583bb054a198c54985b912522bcc42c8a2b052e0c2cb158a7b0c1e2bdc8238a8e854b198c15248758ada15bc507466389da1a548d388370b7250ca152ce6910ea0a9430582691a6e09c2152c1550d2a469c41e87610892430c2dc8837151e50cc0aa8695287a3ae402791a710821ddc41a878f106e1e6433184f30756470c9e2854f054a0f5c1ba80ed225128de523834321a11cae39583bb0b7213b47078a278ada28ea395c25102aa1cac0ba906502ba2a4c6bb8a968e57055464591b5152d181630591e684a31aac2a18251222909c61388958877705548da425188be51cc0aa86ad107a1bfc3b08837102a289cacc859f04a232bc66085b90c2a3e3c42c8f8b0bca12c4ad580f125da1f4c2b684e284a31814513947302aa0eec13485c106ae51cc356883d0dfe1d84395825121dd0eee0aa86ad106e16e45ba872b0776570c65a43bb8d5a20f43b085b90c2a179c03586ff1f1621640788af3089220d43c78eb924de0eec86d472b997215b46544605944e05540ba90650c0a32bc5308d9d17d118160ae8a3684a316e48618af30c2a21647c5822b0c0a03c418c872b04a12dd62dc95c314bd28de52f8a3714d613b41a19082944f566467f8a2716ea09a430590dd0cf22bc47dbc68b1f6d2dd6acc845f197e2dd40ae947302aa1ab441e8761089240040aa9473287a3ae402786ad107e1cfc0ba859f20f2129c64e926b0a12061265fccaf0ada327a5baca5f0ada2972513c1550b72289c3059455236246d452f93c9146d289e0aa8a27236a2dd465f94e717d1289e51b8a6729ce289a8dac15d02ea41926d7c26d1b5e09ba8d8cb75055e3a8a8d4c6151f1e127432251a190d62f0a311c3ab241d11262dc862308921792861c5b90c4a430a5d8d2d11761466616b82df0dd2572a852c5b915e6185442c82970bce0c2c16a82752b9536a630a90a51b5115e699a8578966f03c459b4589896a16220acc6bd02b1458607791608f6b039c3da4975819e25d28bac6dd1be93d3e01a8f4ea2930dec8a44b998c2a56ea0abc06902ad042e0858b989ff70acc7fd49018696240228ac6a10a291fc60f587f09f2f11a47cb4fd586163f524a6c0ed1299288e0f28a228b1307942c4445d81da1172004c1eb001105663618158a2c30794af8497581a625d2037c69d00dd45467eb912317f91f2e198860d0f96184c32a441b883616dc2e2514ba2f24604230918aa28b30245f28bd71aee30328a1c0611089386e5148173069e386a8a0d19f1eea11948cc432385be0b7419182b0a26b1f6c32c4b1799fe1502346d2b10d1a20f2566c423084229ea16dce3505b529b6a5f856d18b234ac0ae8a8087b731dc36f81550d5a20dc42087990eee29b458b91df0c262b3495f86550aea0c2c2d781f307b64452566cc8b159a15b4367c6cf16e100960648225004936f6ab7828c9b731ab441a8347190b16d4a1e85030e4d2ef65de8db9190a323c6de48a3914654326ddd4d51b7544c6441937f17093ff67fe8b66a0fb4cd458a4ae7a0fa15bc2b08ae6a0fb31942b28ae4a0f731a42b38c80a0ef0c4c9ad504587624dd27fecc3b293631ba7efc5b10d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c95c83310c1a1adc1e48656825b00940aa812d04660eec1368be1208a2f7a136c3db1ffa09b451288fb14b50f6e52c826d18d90eee5e98a4d187609b6098891e84671aac00c81a10a52031c00c8025025a055435988370ffe0684294878707763b4482c83da825b009400c81550d6620f43b0812d04da099428982330d224292136c1a102aa0064012812d0d6620dc3c3826d07b731a45ee8e6514ad09b60aa86b3106e1ffc11985291da24d3413641a1804a33e2096ccff07b60684096907a8bcb185ca5593751e92500c322412d8d661f2c41e40258bca04b401281550d2a1ab441a91d90bea15b46a992cd1aad17d62fa8d868e57332c2b686638ace350a311c3fb1f2d00960968b290e56188c30580248c47006409681550d2a1ab441b87990cc61ce4311873f1afe470c0ce9445286d188e0aa86230e7f055434a86ad10821ddc41b87990ffe1efc2b6873f172d1efe5d3873f90d63972311caab0c4636c239cc12d15f61cac0968953196e35040aa86950d5a20dc3ff8ccf0b66219c499472b8cc6055434a812d0d5a21043bb88370f321e1c60b834306b21cac4358a2f29ae2e9a395cc1714d2535c65b46638bca00640d0860d02aa1a5435688410eee20dc3cc866304c24f62331c0190342055434a812d0d5a20dc3c38c1727de090c33145e5825a0c56653856d196d094626f8b92825b04b41288271a1ca2882128c12d15e108c65698ad9152504b60968695003205543568837107a1e6437f825104620c541388d770e56159c2b085e50e7224bca22473992522eda2f2d2d1178109c6096827102aa0944118831521ca418c5e7431584d20e8c34a86ad10821ddc41b87990c1e4f62118c25104e20c540aa86950d5a20d48ec883d0dfe20dc3c385e51aee1cac118892916bd1cae4948bac8bcb05542f292330e56535c2828a368e5743946c7431584a2055434a82710d5a21043bb883523b220f43b088370f0e04b400c82650c1e0684289919906160c54118869502aa42942f2c925258e30d218ac69529e642946c7425182aa1a5413886ad106e1e6409680190a1a0c54128872b0b3e34cc39c8561107a1bfc3b08837102a1a540aa85b90c2a4c7457990c31f1617942f386471c12335c07884b100da4d8473f93748e732df46478cd88e57055434a86ad106e1e646998b412b7e333237ccb731eb632e2128c26904a11b3e26f8f8a862b09c400c81550d9e1be434a86ad106a476441e86ff106e20543c383150e7236b423f8f8f0e550c5665e8b73197224f45f394ab26ea3d241e1831506860d645798f8b096a49ba37cc6cf02aa1a5435688370f321e1c37c8d328e7315845f594d714c51be62b386f917d91b3e0aa869504e21ab441e8761025a099428986cf214a1cae53584f117dd1b3e8528cb884e31b3c0aa83c9075645ba012c26921ba19e43408fb7004a09c2367c155003204b41ed86ce8df3535c53246cf8c165154157913f0792335c1de916e87b709940d08662849f0a7c579412d849e04b434a81550d9e1ab441b879907b641fc66946cf803204b4127869502aa1ab441b87ff27f63b4429481550d2a15b435688370f32197c87285671a91197e3678cac89df159c651424f849e13bc09683db8ada43946a8424f89de006409681550cbe13dc34a943d1d7215b42da82b30a1a0f6c8d3883d0dfe1d8434a90e51ab6013c30a8af31f161794115824f1311197e27b856d234e20f40d087cb228913de8d388350d2a197a277c4ef02aa1a54356883523b2334c31088db1d8913be27b8019025a1a54286815509de15b48918c9089df1a5422f84ef07b70f6c35644ef8b6a1a54356856d106e20f43b08ca90c2a4c742f2943309de290227bc15509ee04b2331c3310c1a353232fc343190913de34a856d17ca29740989316825b04b427b91a7106e1e648728cc889ef055434a86ad106e1e64699444999263f5c64e412d825a055422484f70cbe198c8728d848cc7469c4208777107a1bfc3b088370f321ffc13083a10d2a50f47eb8da91a4218349ec465fa1ca33f227bc155025a112400c865f151e188c27b465f88be469c41e86ff0d2a00640aa8eb9287a013c1ed85291a3635142a3931d24ca3e2a1edc3db1079112634a8cb50b6a1ab441b883d0ffe205437f9047193a0f6c57b8cb887b70e843e5412d82aa1a5400c83db089204b467a8d1d0ad221246ba8dad08fe4c9c6f9412d8a1a1a5435688370ffe3e4c82388350f1e20543cc8787025a15360278df90b6a1a541a19233048e383c1bb83ff020e1bcc37c854d2385112622494c509ef14a46ba444988be1a5435688350f1e20dc40a87870ffe14342da8df9208e3e4c2248529151111260278695068648cc1238e0f06ee041cb0c43db8d2a1ab441b87ff196a32747eb8c930a5215a4659401987b6006462d43db80320f6c27b8d6287b700640aa86910d5a20d43c7865f0cc60f6c0aa869108921ab2331c56d194d197e54890e3196d17d69668d8a89ef15b46964449906a1e3c87143db8ada2a0a1ddcbd918d2539c5b3426d9fae3142128c26d0c1e174c340827084630d0c919850521a1061645d89cb1595006635580190a8504b68a88bf2803304b400c82bc825b0f6c1dd8251003204b40aa81578d221ab441e86ff0ada31744948b64825b04b41ed83bb04a2055400c845f1b5e) (ReplayFast.packedGroup 6 0x19dc1b344df9652137c35587e10a85219e01a8023029120fe422836c85bb20f43b082dc8fc3137c41f839b0fc21aac1cd828910cd20fe1cd883f242e2dac1a6829505220c9c14048678a9614f241fc26904c2137c355853d02aa1364a7d44df87a2137a41cc3672292066a40bc03f007a3e5239fd30b0e7d1f96149900f07dd1f8e83883ee8fc3065c1b64601a39246ec300914c8a9b15343f0847308da3d823f0cf6908de45e23efc6e319351efe84087be8f97185c84a47538fbe1d4c7c08f648f7f3da48c5846923011dbe340841689bf137c2a187bf0ede471470d862f2616419c3e5889119c6057444c47cb94e231340ae8cee8f7f1dbc31785f30c2a464a3b7d1c50f7e33ac8e287bf1c3628743e58aeb02ba1dbc5a547cba38a15bc3dfcd651b1e2a4c70d8c6d02ba1dbe31788788e7f188468a44df89be14e42e746f1853e2eaa331c6630ade23da331ca0b165915f63788b4889bf2cfc36e93f90c5e1dbc31787bf0e7e198c30a9191231a137c582857d1619198e59986630afa2d2a3dfc62f0ad61dbea6c86dd02f20e6c4908677242e0d9c0ca819703160fdc8638f6b20ce4b9407381e11fea1f8c1034753a55211847b0473f8dba0e6c39c8d7900e60d9a39cc59b0d9f03641e7466395d62c2c5998b2b068e13b4922465f86ca0d9c02f91f08caf064c77c463180c2515c2b9c0350291153e73d84168a9b462c7b2847122ed0f6e8a1836c87774de468843b38d6e429a1d5c7530d5d0b7629d869107560ecc16e94050aca2c7a1d9cd270aca2c421d5c5630ae22ce4a028b3080df1b3c0378d2885bb34fca028ce0854b508c561425384a615c45624253958215945c84157a7d23faca15410b8d26502a038d14f22a619a200cc01900e2316a00cc10b003214b403882bd05ba042c038801902aa1aac88a83151e9e094c2a6815702aa0064038810b05ba445418a8f4f04a6318c6368b670d260c4c1528eaa84a70c5435b86890c1e0e9495c8edf18ee330c357883d0ec21bfc129856d18a631744b6806f1895094e6288c6d0776094a16ec2dd00e2415a16ec019021614b416e4315a9f235a216ec10b00e200640aa82dd0ada314c34991230a6e312a16ecc5118c61a4ca1e842104a714dc626423384864eaa085ccf900e3042c12980710d2a00640aa83150d5e20dc3cc83ab1651042e0388c1702aa042c2e083150d2a1abc41b878727de21043bb879910d60b72085c0711652094c08586950466055435788370f3200641d5c20f02820e8c49781d684e32eec2b38ba6821700640bc807104e208cc60b815525961a5435788410eee20dc3cc91a10d2a055435788370f3220d43c7834324924b2c025837729ce091c46983ab2386467437e837524720b8c153876f0b66042caa04325877a4d8a16ec6950d5e21043bb88370f324b2c1a1924900960eac8ce915d07ad09c61388071165109c6119869502aa1abc41b801904a601c43c3827117a21a540aa86af106e1e6449742718246050464b425384a601c4331856d04a701c4665423380e20c52096c0a1013a0b72038c12d046601c2101c421040508ce296801880e308cc13880708467094c1d1812d0032083c0a081d71cfa0774192900c825b2c54096823304a504b6129807100320ecc58a8155025a0f6a1d9cb15064b0064b17825380e209c400c807107660c94129854f228a15cc6bb95808ae715b460c454f8d56153629b80c68a2715b45c944a581d601ea192cb151512094e1d9807102aa1a5435788370f0e48cc0d985c1106a00640bc85b92812141496586950d5e20dc3c3923300960d0c41a878f0f32418c1d591c30a9e0dd4084822b04a60c9409b43b380e2006425285131e0e05540bc859f0eca1a54357883710821ddc3cc83b309ee15c42b285728a27144c2a685f5a81e30522a6c513094a006429b869502aa1abc41b87ff287a45445fb45138032129434a807102aa1abc41b87872466048c0bc81b30766006434a807102aa1abc41b87990a2624bc5e845138d2a01c40aa86af106e1e6483194150c611296252944f094a01c40aa801902f22cec59a83b2894b33ec0d9807102aa00640bc8a8907671a5475c943d009e1abc41b88151bf216d441a878f0f321e1c1a19233048e383c27b83770a9a13cc27a880082bf0ecc0af837488932c0456543dba0c648ba1ddc617115d093e1a094d080e32bc400c824f210e01c2136c55325cd01c60d08019049e055403886950d5a20dc13683bb0f3215b432f43bb8f322f440ce856d269632b2136c6950d5e048c13640718d2a14dc8558c9d192632e465e861700e1093e12781550032068429b86950d5a20dc3ff900120b222a2136c8370f0e48ccabe424f82aa00640d086950a6e3adc2248cb48467421c00c41a1aa2632cc2b68ca2825b1a5435688370ffe228a012c8751cd100660128c5b004a0af40128155003204b48748837106a20548ec823303423d6c5b688d726e908ce5b0824f188904b600c80250259068664683b1279d04b60aa82b321d220f437f883523b204b40d0856d18ba545c63041a198da545c637412d9206241c62285e5189100660d080190d5604b429480c6825b009400c812d034208cc0aa826d0ada15841dd8817107243a21ddcb6518b2315414f84a51be109b65b38c690d660a7c41b8815299e188463742338dbe)) (q (ReplayFast.packedGroup 6 0x241c9bf816f101213ea157c05b0736017c12c826104d2099c0138a0506ce21bc495834f032619dc490844f04860abc0b784fb0832125c229448f968e2f12229c62f123e18bc34890e9106e1ffc3cc85cb101653143f241938cee064c4908656832719dc4908243167e1a442474027832647142a080271dea346a013c05f0326009c1cd8eb11c22304c10f83c504b218040654027832647142a08193238a009c08f8d46804f016c02f825904ce064c58a813d08a61a9c8e2836104d2090c34584d90e720e2414280270b7e1f6c227847c804f0ea41cd868b213e13f492c809d03b20f9c0138da128b252249ba8d9e8e731a2c28f953927aa375468d44d98c5e002c14484d888a7017c0c986a706c2240c6d183870a3e23fa013c9eb13c6009c4f3419380be09841cd886f03260ce4758819514de064a0cac9810d9e1d9c32a419388a6017c130886f04b22c54065819306c2099c3458d1b0d6e26f43f18da30536065439c86a924361552229c45300b614bc6a34453962a346c02f81930d56099c130886f04b2261c065836104d2090c3458155105e3bcc2aa8da30aea147414d8453138120be0aa90e9107a1bfc41b87990d221adc911851d1c96368c14d83a9101620bc43a86150e5521d632291df1aa213746db482f8ffe055472e480b82aa2ef46d985691d72354a404c47b05251f8ea46855688a70ea4229473f9d663642229c26921d24afc41b87ff1fbe5144229465782aa2cfa247cb3b1d722cf20c9c657117a017c0c98809066e0c9c2a089210cea346c47c80db1b46123c2ad4657917a017c0c98809066e0c9c300cd1b1176258a2b9c3eb2bc911466ac8d8c87db3da4862817f20c9064e22885730326180446983ec8c031504228c573117a0cdc193805b08a2036a2b9c05f0326016c13482891eb10eee9bf83f08327017c133857280bf56d490b834d00be0ce4465900f0519017e02f839b06da485c0c9828d1b9a1b0439f4193a42e19dc490854100b6485c33b89212b6a22f402f868b07360db433e8681069a064c56e8683089e11ec20b828d04760a0480780d9060e0a6c05b92fd0776125e0aa8d4687772aa41dd8a45177e474a02fd2170cee24842a0805b242e064c345839b06da19f433b8681069a56d445e8add064e0a1c341844f08f6105c02f89548327064c14a43bba1d220dc41a881523b235ec0ab872a84132a1c2b68a94832756d447b405f891e125a02dc20900be016c0c9839b0fbe14b4117cebb0122014c1b642098cfa1ae402d839b242e0d9c14492092bd9017e02d819307360f44345805f0cae0dbcada8a051e260d2c353824305120a14904829b032a3bc41c483a924ce02440b695b11d5e096406480cf01ba08244a182a91016103c9118a030fc60eec300914d223a47248af8ffb045d0eee43a8461077620bc8aa912d0172458a43ad1170bc646e23f1d1d3224e178c8e04657962a016c1cd8657041a0504b178ad48caf22f4568802300b60e6c43c8091019a0cdc1e7829a80bf4f8c02d839b241221e432b836c80b7064c02f805b10ea2e141e287e290eb016c02f9335238a1512417cd051a1a4c34688405b80be016c4418b8505f6064c3f1cf2b07361f7c06d859124f518fe051809d169a258202dc8bd00b6017cb17805b00be0e6c5688261065a00dc3f144539b6a4afc6db405b88a6017c1cd863f041a0504a86829b07ee44bc02d9443079d13ee01186810cee1a0c27d8527260a1fb23f1c7e30a89114e229805f1cae18fe0c985450d462482229c63f08a50ede1db905a8fcb32046d88bb920da36da31fc3610cee017c1cd8267124215141068e6f03b9114e02f8cd50cee5434490854480bf0e6c02f867d06ca09a4229454d89322422229c05f03262c54295863f1406136202fc05f2b66017c0c986a706962c541cd8a0518065114345882f0a9a14ea02fc87504c22c5402f887507361b8c12c87e480bf21bc02f8193162a0e6c1b387df064e21d41a7891b26fe19dc34186e3073626d41f880db10d6114c484405f90ea4dfc58a826900be064c29589b5029200d421e854d17e121d658a88f70dc621d247bc32711ed18fe19c863f119523e647c819490eb0e6c43a491f948a464a483c305079d240e1c28283053523e69bf8fda91ef485c148834d0501234e367920b1fb521ae24c945302dd125ea388035092d20e62a88f868fc31f84469846508de466a3f0d1971eda11a48ca4193873620e40c987e110d521e651a8878832720e40c9853d11060a24a868542907323dc8e281932262064c47b86dd107214fa47bc1930a7a1b8c2a18839841a050441c48f58e2a1d4a469cf6f08c23dca45dc48f01b50b7616e86ac912322447a8473f9c520fdc05b830105a90eee39f83ba90bf217c53848a992fa4ee406f8ff08aff312c676857f2a35228e45185dd0bbe460a451d1070bb644422bfcced19c215fc66f4899a38a150a3f1c6dd0fc5224688384df88d2442a0cac39b0dba0fda0c9c39b09be064c0ca93e310f348241b641938326137c1cd8195146a38420cac19309be150c8e2832a8327137c1cd81950326195e370839b0512195c1f7924320dd065626f8879032a4f8a43cc6e107360d9c33b92412c4a20e61cd883907e1064e1b681931c2121d690b834d0fc521ae36e8921295219dc3ef8ebb06c91f861cd8921032e) (q (ReplayFast.packedGroup 6 0x105c12781d90aa64e220edc0270a16017c05380d504d209842bc8267028206542a192410cee0d9c09e86730cea198c36f81b31016076c16d8ad083b710dc36f844d0b56496421b82430246076c1e4822f22de45b45a686310afe11c42399196845f10dc1e488f505b215fa0a0c50b0a52009c285852b01aa09a45f8801911720f2421b830522c90356013805f0a161a2c053857906da0d94341867d0cee0d3495c8e2b248203542a18c13089e0504404822f049f0714736422fa7122b5c88984790aa6197a0a0c05f014e009c00c836d06ca19dc920834d027a051456880d10a99035602f850b014e0d9433b9241004e0064341858d1d59034e73c85ae814f142c01383c9003218bc05385350a9d029e02f850b01aa2b447e68123003a3b7c06980c9004e00641e48457045e029c462852b087a093c3f0863e81ab009c00c850b01aa14d4053c8b90792029a06ac50b0d16203446286db01aa4a1c0a088b50c21050602f850b101a035434586db250e2314011803702820abc1308610849f236c5fa85ef049d0dc63008e790aa9093e0ed824f06e10356406850b0a72142c40688c501aa22d41b3867d2a090356285880d0db614ac46280270792017c091880b01aa394466a824303b61684a8246319ee23cdc79e8f731e620424004437188a6236c27d837117e90356285880d0db6017c33e93bd0d021a0c295803502e623140138437089a18c430881cf038a16ac1598437004e0f240d980d50c0220be6ee905b212e0424792480d8c5e009c00c83c90a9d202e11788792141076e22988db17ea108c0ed46639cde4b1401d8662855f113c4f682af045d202600c8eac8b1b38d46d6858d15a2103429690f88fcb03641e6454d800e028c05083c913f222e4719450b8a16009c1e4854d22e235ec310872a8edf32ac62f8b9b25a2355239cc3ef0ace2bf4a6c861b1b751bc63788d8887df0fbc310939c8e0b361c93c8d8e8cc70334467465f8d061dba32bc50d1f2d18c6229856d0ac232841d88d3e8c03028c2068ad08acb36244448baa8a171594288862f248219d43518d1b0aaa133c2cd41db91b6114c27d84ed0b66076c28540d195a2480c06886388b7f00ec0cc81dc867f0bf419f4511804e14422b2c47f0a9a35ec93c872a8a9b35ec1de8cf889f713ec40645118032351a27dc3bd18790fbe6c786151b150fb67ba91a508d2467a182c3ed07de360a02fc05f162a14e41824497947e3632240c6910d3e317a229c847076254a2227c2950a220a421f7c41f0846353a1f6c4210846348a02fc05f162a14d418243db804e00621a7cab715722aba0cac7eb02e5029e31784fa810717ac55b405f814e08bc0138083107e09a412180cf2a0603ec58a834f0a561b6c35a867706ce219ca2b94e108b6017c5fa8194869f150c601944517e210dc227916b22de11b48b240a7804e0f24053801d005a032410e814907d9029e05388b504c2211401183db162a0c1429584590ea60afa182c02709b1097e578912b076a0af2053c027162a029c2d5825f06ce1a0c1a781ab0aae21ac1e4844f076e4c4a12fc0a704be23143188027162a309c295845b079249a46d185ab0ea60c1492086750aae15fc97e8b4c860b009c7dc91ef119d097e01380a7184e2c542a1830504d2097c1b288450cee008c22b854c860b2c540538da30a8651140138c2724d210dc1f740a7804e2c54053836d06ce09a433b834f060a14ac92081731e8e21f41dd4305814e0d9c1a7836d04b2099c01c8b150a8605bc1b386770d063d1c989858d1b5a103429340a7892e23143188497162a14ac51488c5004e114c920867706ca099c05e8149006a116415f83c9060a450424085ef014e2a742228ff688a7125c58a86db0a5628a4462802707921a2c308928708a5153e45c84fb948a45c226cc0190b9d125e24a8543162a009c24b81512889125e1e48453889e1204989444f95ce0ef489543ef80324bf41f7444d8b5e4ff42a743ed9dd2027404f8f4710fa3b4c42e439b8792088443e8ed3142d0c1643e80cb07d90abe0668280819717bc46d405f80be45bc8b3846722d5017e46d85ef2295009e013805f0a6e016a02fc05f20fa009a02fc02700b6023c58a81410a622d0a013c39b00b6009c3ef805f19620ce475885350752195430980cb18062404016882d248604542ab8663023e064e8ef8a2081970e6c02f8eb1067241ba02fc39b004e1a2c02f8e2d116a0d9c33e86e3296d017e1cd80270fbe1b8c02d868b03260964130836100be0abc09e8b851106085479580cb0a520f14141828902e2036c1c4844d0b5e19c423e858f207e104492c942e855f064c134802700be0d84121839b0dc6197c157830487df2d3458e85651a790c161f782830705017e01391310736009c371819300be0a241f7826906090eee1218194860b090c157c3a90329017e013839b0dc6017c1f783cf060a0a4a0cac76516364c34510405f8326099c0138149022a04441cd805f0dc616ac1dd4193804e0e6c02d868b242e2dac33e86770d0244c43828087052a0e6c5b5937f07362dac01392170d0644c437183f11b4616ac02fc5571125009e1cd805f04c2009c502886f03260ce4758819514dd064e013819307360d9c33b89210a81064e1cd802706ce0d3c02f8261140a21bc133892b04d2016c2278193055e) (ReplayFast.packedGroup 6 0x382432283770ff603c425a93c7056a1d04303849d09c50a860138f0684b32c5458d80190b3e009c0aa86ab1126151c7838a21057a2ca415f868f256252aca3f93750c2e0d0c41b883d106a0c2c1d483c10786205437f878f0f86382426a864506ee1384947873684a30b9c1e9877e845f13ec2228bf483f71914a138250832b06545ce41438d12427c2dd8142832b32b44948d5682e71acc41a91d9107a1bfc41b881506c60d841b241458dbe4a1a0a0c6e3250d04f64bb89c08277182c92740758356105202fcf770fd900c62b48dfe804f1a2c013813b0746017c1a595b1266a39dc5b58145027a096401880750d4a14bc0a081730d6e25ac27c92230aaa147c0ca8a9b1c6105ce02f834b02764cd41d18b6b1cee0514018868b2b6204f412c80750a56346a0a0c28505ba024203ac6a506d2557414293f90d7214fc89a822f08f900c602f813b07462dac12c95b1266a0d2c03a868b03f600c42948d46806301d46a3813b0d16009c03a805f06960e8cad893351cee2dac12c81fb027a05140b98c130062050435d8ead05420a14144838b24ae1952150c47d0652574c11786751c6a39142aa40319826196420484bd08f63ab40188555065239120b9c13b00be39dc03a83a316d6090cad8873f0d2e1a2c0138eaf06964cd412c81fb027a05143178a451d5a18440b992870b5a16a415089bd0aaa11fcae984bd08fa0a148c9955724260ea42b686d115b61c146c48313173107ee2a18ead03f6351a1b5c0c901210da63528fb082770da409d805f162a14e429a826886d304ec2958b1484d31a9435a86db0a7d0656149935d0715029e0538dc08277173c03ac0751d5e017a03ac07504d20f6cad886c90276175c339834b19aa009c1b4827f112610541e58dd3070d04ee03a826907b6387cad886bd06963354345836d02760dac0308c891a6a19d44a2819486db01d413483db1c3e01841a58cd5004e052408795c1154d0dae1ea836a86cf01044f942ddaa8a0e1216cc33b05b1099e618802883f7427c9ea8dac80eb01d413382590486017c08f86910ff2212434886ad106e20d440a91d90ff2341c1b8856d13720e846bf407580be047c1a580270d16387c66a81fb00be2dac36186c90696335408f8367004e0db458a82dd00ea14dc7f3436d80be0d2c66a8b6b0d861b241b38b1500ea3a6c2c784c9110107ee353836904fa0db40fd889f0762227c9c98b2886db427c9ea8f5685bb1a4416e8b288283150436f814100e90da61a58cd506960e140138e1f26ba0e24984828a86cf017c1a5836719aa090c08f8369004e017c08f83671cee0d2c66a8259028a0db48748837106a20548ec839b077633445bc8f5b199d0eeea8b89ef1b7e0e864de81568737371c5e38f5b1b850dc64588d0686db090c08f92d686d34b5c4244367804e017c08f835e86cb363c1f788c086c71be465b436187de509ca8b8bac86bf1acc41a91d914422bc4a8b8b1a869b13bc64e434189863422182c1090fe10b66a9b904a855f114c2b680d084bf477c127c61b1635076e6c1856d1a9d06c6321857c832b58b44494173997615b465540cb9a6215b46b3405f80be142c29c819480e73b04328405f80e60abc02f826921ba1a041b4405f83b6017c1d083a30196274c15780270362093c29a852f044205cc23d8f4703560e6a127c0cb0362076c157802700be0f241d1868b04be144423d82d90a520964133835f0d52093a16cc369069a113a0edc0cb00e6017c36186c903b610dc69a8269089d05060a094bc8197017c1d1802707920abc03980cb04be1b243618b1500ea050423e94bd010e0da48b780071256197c2648e9a8283133474d40cb80e61814157805f07461b0c364802701964904351867706d252a40a0825f060a0f2416c43058512196a16cd16f05b2459406a8175076d0b6616c8f6d08d6465216cc47108c63dba06aca71116e29d2065c02700be0e8c5f880cb079245945f880d50197032c22988db084622e48ea88da855f017c01383a30a160abc29a84d8855f017c1d18fcf06c601cc36186c9280e5214227426180ae02420edc057280e0242039c05f00e606541d185351629050673d8f9908b501ce013805f00e60e8c12f8269077501ce0ca805f0d86050403983688283142c0ca852b00be0e8c3618261241205040ed426180be142c0ca83a30a723f3c22741dba412014c2d785390292024408a95f928750656013805f074613620a0c5af032e219ca4f40d5860a1d945668421084617ec06a8c9d1e3a2c3a06acae318be29447868c3881a30ef41d88c38814f0a7c5e2405f81aa09a4130850b00be029c2bc8141032a099c01383c90032076c29a88b901a20d9c7e687ed15a2067410483b7050a0a2432a8613079222e41db834108f611e432f847f055e459416c848f1b810b6645c85650a0e10942d98d551736317c24087ac855f408481b85df2071034605381db01aa099c13086630282142c29a86a904d2017c013868b003222e42bc819504b2090c1e4813d06c2093c1428289249e195435d861301a208bc01887db0e7e31d4756921b09fe27042aa85b10aea1b5c42687ff0f321dbc4538a6d2032171a127c5a1045e274423e422f881e480ca5c41db8a16017c05380d504d209842bc814104ce150c92086630cea19dc339843706ce076c1b88d7d15a2)))) (q (q (ReplayFast.packedGroup 6 0x5d20fdc1df1d3107e63fd8abd255e3c1a0cac9cd1e0d064e802883682e73cac68180da82d7539c0a7415789860c120a8d0131209053e5ce856d17590506212842119f904f621285ca81670ba413d407580ea05b2049c2f129c202ea042c9452079002e059813d010a0e9400586ab01261b940a74093816602140a0813d01260f74137413d801602cc09e949902aa054209ec0b30016055409e815182e615b46a2872b1af641141a6413d8166050421a808521ba560c34086731a361a247a782230279050635580b30016055404280c70dca05041d2814f8766346a0a0c1730d6620f46a287390ada525437f81fb069902ce0a0951f010a05041d2860f029e02cc3178027086a05ac9c1911b027225dc7a791e308ea11ec2d489b109a20cba0a0c00b029e055401381730ada15840a085d502a22e44603885311f650a20a8c67f02e615b4359883523b220f437f8837102a10540ab819d02a230248d18ca8828305540a7800b02e602143598837102a02cc21a81951e9e050436485d30cfe0b6c4bb4141810a053c00581550d6620dc40a8173004e09640ca8f4f016605ac0a093830b9a11ec0c941958ac215b45c88d3b1eb650d20c9c4350866248c487827d048255bc147414182aa009c00580850b3e053c348816b028216b409c414182e615b4359883523b220f437f8837102a1e6431781b30282065430d93af2a2e3aac86b845d1eb6329a0b5c5370165042e0728d7281671aac0b58543010a083c0bc86ab02aa053c0b5810b01660acc317859f23fa214c30d8217218d02ce1d28f4f076607e405981930a8502ce1d2860f0165064e10783a5076607e47a78d35032625144de85a90aa9085e8ef91db28c607c4128410b8016053c0aa816b0d221abc41a91d9107a1bfc3b081730ada085c0ca95170c36327c653810b1921085e6978d5b1aa650146744193827e3d9a0b5c14f010a002c013815502d6183c2ec860f0326559490e852d2b0e496477f85ad04ce2fe20c9c3a50c1e3d3c77a8dad076614b42d681930167344c2de897701660c8a0c9d08f1c7e07720b5c17302d647f46038853208a50d20b5c56d0d221acc41a91d9107a1bfc41b881509f214b40ab816b1811055e0ca81572a2e329a0a7c08500161aac30580c721ba526409d86df086610d42de830b0ca23a6c2679203271206a40f986911fb902160aa800b06be25bc005802702aa02140a7814b15e22ca458d861510b20c4c31787fb2075053e58a860b0d12009c0058893074e0512042cb150a6e02120a1c29105f247ba042cb150016055404281430dbe0ea40aa8fd30c26064a0a1c00b02aa0214a4c8b150016055404282590d12182c36f90dd0cf21a043398c89003a015c16c829506aa23640c785ae810b1a44356883d0dfe2bc458d82bf1442518412784db284e2b042b782a480df0e7c10683f68017096400581432145002e037839f04b2055400583c5171a021418583e5066e3b640a7816981b605b493d858f00e902160058b8d075201bc4418d45275e35ea005c06f04b22e14013800b010a05a4185839f1d6205540a74169873e0a5471480870ba64e0c4b681691e9e043c93a87ec828347f40a88f4f296a06740a0816b1b0e0e645d4416b8ada13c45424141982e1e545ad40858016055429b80851e9a0c2c0a74085ab9a01be58a8141010a01ba0a0c33900df002c12c86890a6e05ac307839d05ae0504ab2806f073a1b8c1f98029043641ca0b5c00b027614dc0b59277004e052c0aa862f052a4ce455487fb06da40ea0b5c00b052a38a470a4075a4b2085c1b8400b8d5601d4063800b0616055419b8327029e3cac06d8b85075233940b5416d842a0e7c7c8416b9a06214a0a8d0411b1d053e6a2872b295635ea042c30b02aa2ca458d94ab144101d6005832d162a096400580752ade0bc40aa86ab0a8605b40a74075962a002c03a86e304320214449823f050e17540b58151082908fe03a825905220644aa885d4810b0fc436485d880eb2c5403a8219243a06ac00583e52ade0bc412c8155010a053e99f8252810b05b4ae88171170d01d612c86ab06c60214364921d00ea224a042c027029e1b8c1f8816b010a0d94449416b8522497c0cd4143a6d2446c12e955f15d904e634485d30cf21b2a005c259070e0e7c005860f05ae0b7c03793a1209901be1e2823e80170e1c1b081550d56031c00586b3106e20f440a87610dfe35143959495235201ba005c6ab06c209641c380c70a8a1a9c1cf8689274208340b5862f00160fdc360838b03360a2c09f813906f2050c64492590bae579404e89768717065c2df4389aa42521a1c3cb1506c3220c1b04371842a38dc500436184b21aac1b086c90a960d8e449854302db1a9c473816d10f50d862ec888311260d84013814f04b21aac1b2805706c6150a1b6c24f14410d8e10c836286cb487469a8439128a1024b1643638516365c0cd407580ea174a1b0d21d11ce224a12cc25906c233e212cc36302aa0d8412c80190d6e278434a86af106a476434a8d450e5635ec1de8e4886c7346c1b0c2592262006216ed32917f5096658a82590032183c344839d0282224a12cc019171a2c5458d82a10b3e096422f8019004e055451082bd16521a3c95894ab28fe4dd430b8343185e47cc41b883d106a0c2c1d483c10786205437f878f0f86) (q (ReplayFast.packedGroup 6 0x180a1c3c24300150dae0aa94aa86c32f541248b6286bf00741b5434f82024b8a1a6c81700f508a61728228854b0a94ac341dd83ba076408895d68683053c00c4321804e2a2218fc235004e09ca18cc1f32ab10bae1248950855309241a288c885230ea4714428b8962126c3db427f88c2402a040c0f1010249b20d8d2c1253e143c25f888725d50656021807b1bae039c85b419385a2017a0b4cdd10449058623984671edd0506685814119d9056622d8459019e263a0a3c06700da3d8a05ece8b028e248c67940b983da4ee2049c0930172226422f8e171e6a058408f80bd00160a24441814b20660d943179192817b443c1b7829305223da4160913f0e4a4a94383901110963fca05dd56d1b7902e604991c501760a1400580b88177024c8e280bb1e42052c0ac8541068201d63ef8074817709fc04991c51e42058408f90330a821b8c05d811f04fe1fec00582831bf602f44454161a38a02e61a68e168127385c371809302963fe41a090e100e9024e0498e17113205840468169078a036c05c832d06c205a444c8e17012605841e2808d01b602e414491c5032a287c819901f08f2177c81540b9895e0ea42cf91c508be220c05c811f206621a48ef86130caa0e8205cc3d1143e407c812902f05ca03c405c82b306321e0c3a0890d206502e6812902f01e2407c1e283d106de4ce47ca828d036237ec1139023017213020b4c1610126385c3718899238a2e146fa816906720c7c1c195d9055251bc019817082d3021c3718df5070605c40198273051905860498e17238a05a41d4828b065a0ce41f283e102c20d0493d835f0aea3d1c1a78691023e4afc35681931465058644c8e17012605a4145819f07c20f9419c832d06160f148e28161023e40cc521886904621feca55945d182d0586257845f143e388c80f8f33205e405419782eb15760582175ce232bb20e040b887eb20123b3c80e809703be408c02082eb12f90a2e049829282d31b8c8e28b85070637d4aec816906720a2c154831f943e290c43482310ff6517478342a9a04e40241c8902285170b0414841698dc637d414583828127385c371889904fe024c0a58ff9017743840b4409384fe09f42cf91c508be0f44049808d050e0a1444180db095e02ec0d88195143d06c6812902f206603c4321890d0fae1bdc190831f05660aa481140bb81260a1c44182850dc647146fa8e2901764ce49278a1f1f2a08ec812902f20663f543218bcc82c3287c54a8aaf14922a7c27683450cca19a2049c27f070e497c13e859f238a0f441b781b1023e024c1f290331ed241948c58f47218a040407581608127220c1d18cff1a9640cc049839a87470ea481983a1948621a411883651e9506c692f83a903620cb419c83e51e8e0d3a0d8c883143e40bc0d88cff0caa18e414a8063172906c650f9025036240ca1c3cb85070e047c34886ad107a1bfc05d830b067240cc521823106ca4e9a05dc11f0dc637d45c28e01047602ec819839b91161fea1c3c6e31bea2e1470091c5143e3ccc1c3828320664074020859f08be067c81784af01d624b493587110e8202ec2748f950c7a127c81a84c920590e1e03390270dc637d4700827f0b3e117c14d902501b616ac81784af047640c481181f101324bfc819434f869e5814518432f8cea0cba0c9cab10326292a145c28b02e200cc00f827286e3441c25f910c86db047c8ef43658462186c434426384c60b521a9c6a706a50d8e34b909086c30d0403a435fa4ea01940eb435d8b6a185cade435386a6336a1aad5d90fc50d362e78ead0683220c681819e865f19fc3418cf08647108c5fe43058bd630ca178c81f284d0b7e5c5824917f50b6e6ae84251b210b66544824900610b5e6e8833e854b0d2c6c98e1e851f4e8c9c642718f0e1e640b540e181c21d3a0a7c02702aa053a0b9c671270d05ae33490af2b1d053e0b58d7b029e05ac6a295bf19f100c60188513174505ae0b58ff904bd05ae12f927b0aea05cc12f8633272e05aa0b9c337064e05cc03a414f9e2e09c4742814f054a5334147427185ae09c467c8a8909ee539c0188ba284e3305c4e6827085af097c19c86552ac218ca0b5c16b1d090a96a738bca851f539c5b6427b868a321212fc02704bd09be72e91ab0ff9097e0aa825e84cf08cc127425f849e090c129d3ab1e0d01c641b88410f0e1e643bb8070849f093c0138a2104be094c08f81951e0e2bc459492b110821ddc41b87990f0e1a3c03886fb161d097e0138f0704a6065408f8af129ce15c42b68b2914422284452868f100a0ec43ab82a3257e477c37e81e50c2e0d0212ccbe729ce2dca12bc56f1139094e00c8195832a2c52128ca81151e107c53a40d5959a03520cac195049f002c3b24195849e065408f95b50dc609446fa83a904be2882128c2511e0d093e0058765032a094c08f8251049d094e19c86e30c1a0ccc1ce8df50fbe095caaf424f832a56d47834195832a002c1ae824e84a3539c152856d282d093e005824f0eca009c78393ab048e093415e8b290d2a0d0c2da86af255e224ca1e8837107a20d42a3881510561bfc3c78df9020e0ffc1bb86ef0f8e573c30b8a20849f065458d41f9982a48cc634419582aa33fc19c8195066a583a0cac027001628843b2868f032a07e2120c6e31f6908fe6418ece844703bc4ab42179e76) (ReplayFast.packedGroup 6 0x288c001807a89b3123c25f910a8217442c88684b5091e037406780950216415403481ef0f024f1c3e7874309c612a424f910522124864268c5470b0a14346f1410ba216443425a848f01ba033c06680c9021642d407c89711ea243f401e807d0e2213063a084bf921a443a240cf51007a442c25a848f2c21042e04a910b221a12d424780cd0902143425f8a2300ce00047a880fb21fa1304884810b05660aec15b90d91bf643ca260c0671ea2023438a44bf891e442c06e80cf0f9e138c2548de32209120688681e5012a442c25a848f01ba12fc3c087370f9e151c271849f090112fe24780671ea202342908968894701a482a449da03e1054884448f88be442c067845d221e11b4882840508ad120690c910888bb442c883844f88ce443a226d089126e415221ec19120a910d624f84339c76442220bc471221d10560d981b721120444978436383160192199c1792116060428f82d685b3253c05542d780ca407a137c51f20a90686735901e825b42d47a8908b0302125480f4031806204b40d0836304de009c544812d03420b5c67c83430062006439583331a8e0a7c489879b0db21e5c67d92290616182c9f786530486184c86e85b1110909be16b8cf9004e2a24018812d034209bc67d93f10f0a1e3c15982d9068635ec78c85dd243d0cce09681a1082a00c2137c02715120b5c67c826f0666351a137c031025a068416b8cf904de105c1898d4506161b642204417825a068416b8cf900620f5c3d28799082b4b44395440f8d3e0ed430d929485af04b40d0803105ae047c6a38e4d06c735141898d7b0c361a5c1d8929485af00c409681a1004e2a241b18d471c9a351418982b322b635ec16b8c2286c700c4355840e825b00c409686ab004e2a241b1811f081f103ca73883719f60fde3c383f3aa5e002a1b1c027151204b40a78cf919f60cceae4800a86430a7c148412d864204b46a38345162a346c35b89e100621b746a28d7b0e560a7c14883bd27f233e2096c12d19f50a4630b83930f3a1dc432e88551c9104b66a391c519f20d0c096826f877a35ea096c72b0062092414f881a806304b40188d7b162a346c35b829121be3514395839f0dba429c67d85b522ea0cb41d485eb04de0d8c121827505190a460138d4707e6047c20788370f321e1c58a839f15120d149ab82430666351c1f9811f081e20dc3c38a8926ae090c196800b19f635ec41a91d9162a0e7c6a2872b0d1e3924148868c87e7053c1f9412d825a00c41fb840f106e06846a38b15074a35ec1d8875703e609c4190440f8d66351a1fbcd470bda0fce1d98cfa825b04b401843f1909a07cc138412d9a360fc46a283f3025a099467d412d87e62c541d28cfb1e9e183ca8f9455025a1ce4317890f232617cca4a43f38e5635ec30b862f0bd6464a1f8c031162a437c35b8d1a87df06145388b0302522fca090cc271f72271c4ef812087c32afc3fb43db81ce20421eac027182d0f161fe84a31d425374055438b832e561a182c0270da508361828c2a827f0264456408f865a023c1cf838a811f0f543df813f041a023c1ea8f62811f083419c808f10ee397c1e283d589963b8c0cf43c5a2fa460431e9182841b04fc19383392166060e2218183050e228c88785e32325060e7b585db1ed104fe1e2820d02f206cc19b832707a201dc09f83d5271a1c3439983db03fe078c0ef8183213645a404f89df105a132c8c3851f22f6178c1f0837d2211060e0bc820d07aa4e34386873307a206cc1ed81830b3e07fc0f187070ef24a9494f813f065a0fbcad5850d0b2e151c2b48f3887df167c03b851f07c20dbc2cd84cb22ce0df493b91070e4a44ea1edc20d078a42fc0bc820d07aa4e34384931903660f6c75383ef07e2133c0cf809d1f790fc610690c687df06cc0bc820d07aa4e34384931907b63a9c1f790bd1f7a132c04e819e87df08342ed90c487c320ec5a143db841a430209fc077041a0cb419b819b027e0f6c07380df01d64b147e243db841a01dc0cd83c502f206cc19b938d0e124c641ed83e107e2027c0e5819f105a0fbc26590bf07e63a9c86043f39f82176c7e343f187c20f6c0bc938d0e124c6438383c5041a06cc196832707e63f941fb8415081e0fc220ad0851d4e3eb2207c3ef00ce079c6f582ef055a42e47538fba87ef083485f43f3841a01dc0cd813f065a0cdc96243e182f24e34386873303660f440ff88ab03be410c0bc938d0e1a1ccc0d983d111560f6c3849319041a01dc0cd83c5066e027c0e5819f105a132c82f83e11f563e8c2ed8fa887c300f4055849f20c10f6e0bc938d0e1a1ccc384931900ee08340cd83c503660cdc19383d1170a166426584cf07b62bfc0e583e11156078c7cf90691d4e41aa1f0c3ef07c207b482783f1a0a23a9c7ce43e1a192176c86743db864e0cdc5c2820d0b32133c26584af02f24e3438687330e124c64383877900ee066c03383c503660f440ff83db03960fbc1f090cb219243347df8deb0802127c312848887df434c7e4803d1d4a43521f0c06705ea414c6f58fc287b70cdc106839f07e201dc0cd813f065a0f6a1eec63d09c90f6e962857287ab039c07590c0878b028c263819e8787151c2cb426f8c4209ba1e0c38725950eee1de879c8767099400543339d623c4419943a39c22066419543a1823e27321cdc649093a))) (q (ReplayFast.packedGroup 6 0xa960db8dcb211108f60f181e12206070e8a4905482ef06fc15240b9846e42d40bb905503c201dc11f80670006442c06e932b220e12cc0e180f721fa02e43858ac921e608f415d809b012e4424844811d12f50aee0018077046e42d49959107038603dc87e806702ee41540f0910b0966037411f80b90e162b2487982bb0602440a15dc077046e42d49959107038603dc87e910b096608fc033894d0e0e05220bbc077047e019c11b90b5001e000c247910b01ba452408c817722060d4415d901f007e4cac03d91070e0e12cc0e180f712f643f4884809b12990aee001800f0232062c0b8423f846e003c00186810cee3a7474f81790056422a11bc00f019e3b32108c2b305760adc86c90f3046e0aaa0d0c5470341082e00186770d06033474e82b3056e082a0d0c7212211003e108800f0a36441a007c00f220a03cc7e88049221612a428689890f72162c98c81a084231434007910522163d4428d91070086188a007d10b001e12cc9959106841708fc87941499ea202e6247938e801f1434001910b0172146c28f910720aa044c0078f51082a49f485a92050b5643d48448dcb04160844ab3400f8226441c001848f01ba033c06680fb01f243f485a81e1001e0ba4171911121e608f4155931f1e2e18d2089c003022603e424090b4822705e400180cd1ea20ccc0be901f022601840a4814d04220d2c1e340b9a206032406780cd087642d447e90fd05ce10d47e880f91ea200f404a848f01ba147c05c90548877440c2868003091e03740f1843b1ea203ec87e82e70a36147c8839055001e12060bd901f0717009c089838a887710548854435a21603cc07a8f51216a105628d8493220d1036255910a854b105480f41a181e63f4407c90b51cd6407c06e80ab093a06cc0db8547000b3d5484440038006442c06e81a1220e12047e882a501f603e487e90b5000a44142548049221e190c13f87d30fa24bb42c593191312127428685472875001615284811fa2442c02b847b086a0a9407d90fd09023f4488581a1220e12cc24780dd000a436496c871d0e8210342724005854a12047e881a1220e000c74e8e9f087603e485a910b0966123c06e94b32876167c2a384e30fa24a8c2c59319093a3ce473580052212407c2a98415032e01948448b25034d10ee23d80570a3a145c3ed843b0d090a962408fd10342441c7a882a5221612cc24780dd09b24042270c50d1311136601e87090e224c643a080ab097b15ac27142a5800612047e8910b093e442425494832209070e7e88f51221612cc24780dd03e60a9419987510fa6070c88284bd09c643dc24f84d1a112449488444bd8b4e442a24ec0dd1cd602ac79c849c8387070c53c44818006123c07980f51ea242d4199938f2216000c0d0910701e63d4407a90b5092612cc24780dd019e1c443a0848109d2167c2cd44938a1a147c3da9054890303dc87e8413881a442a1fcc3a907a6253414d8934866742d41998f50834306841b3c3671fa106860678003221e4cac882851b091e442c06e84a907f243f407e80fb1ea206841ee91112ba6442444d863b23d10f7625b83dc834342d43e987d10e164c6427081a087f3000c99591052216443c28d86431cf211e47a8875d2ba64422001c0030447442c88685a5216a03e407e829280074434001910706ce3f4411190b501f20b5e11a8481221108d607c8f51007a442c25a848f24d6442c06784a928da4412111c09500da442c25a848f01ba079411a822325de0a947a880fb081a43f211ac2d7221612d424782d91ea203ec87e82e321e613643e987d125da162c98c82352212100424f95ab1d42121c28790890a8e49d482a4235a2160fe496c90d9046a1e821fcc4a90926101c88242d9a21612d424780dd054a1f4c25584e2854b01dc0f9848f2216032474e8e9f25da1c2c241817921160604096901f021e019428686a70a32262448a910507f201844d482a485af444416c90fd01f63d4407e90b500da123c88584130c3a1c3c3e987cf0e161fbc241862b0b1205e484581810a1a0b5a209d0b522220254885848f044618f488742d9812a01b488584b5091e03740678e9d1d3e0ba43208b3704461f4c3e887cf216a1c2c98c8781157e1f6407c810b03de440c8448f510902415401e84832212045c16c8179095205bcaec91050702104c90084bc881b190c887436781ee03cc149410b9ea20d9c86c4003a21a000c0859109081a13447e880f709fd134688680030216442420684d11ea203ec27fd0fd05d2124c88844d18186442c25a848f01ba13fc87e80fd216a134480f8181037e20a424144ff891e13643e984ef8e164042268c10b2212030c88584b5091e037406784e10e0e1c443f7874109c612a490c84d12209138603b848f09de120a085d10b096a123c08587d30fa21c2c2c5931909c243f407b80fd01f63f4485a8f51093e39ac241901f09df05e4845852100c91386247910b05ce0b8c88184e11fa213fc882901109de3d4227fc7211032151c2a881b309ef4a4484444ef819e101423b845689c343cc88580f31ea2443c49690d9097f0b1c878410b891e442c06e84e3093e3f4407b84bf21f9000e885910d096a123c0858fd101e603dc07a90fd097e3d4403390b5221612d424780dd0f9e000c3ec81792116422429095d88007019c3e987cf0e16) (q (ReplayFast.packedGroup 6 0x441488583bf220e0fec23080271fb2422408480970966078403480c9017a011c82a817902f6407c0158f5100020224882910b077e441c1fd846101de443c259828921b24c1c3d987d30b4e138a064d10f00024b1415980f705123b1c06490d921e61094213822b03e903de88790fd051a190c04082c7147103261448ec721b243cc02785c3045610ba05ec097221e43f4146864301020b9c1719103097e43ca045c4a9200d011e8878179008e00ac7a8910b01de576428680011cc602244989107220a44341b884631312169497687d3121a1c3c27190fd0c7a126c88889dd2211011e0158f5102f200048448047011600b400f809108f2443c05480b98002228c416801b220602be1c890f281530004045801f012211e4883910b096603bc22f8089220a422480f81b503e644342d280f51fa2376c223408b800202248829089203e06d49bd910d0116117c23c910b06e203bc2d280f51fa201440b880e90061022e80f8001011207cc75d9267004e075488790d926f644142e18171009a1434290910706e20fec2318843030a311a044c47b00ae27b414494fc808f00ac7a88179021e009caeb402b83e605e403b81812116407c08789f50055010e013814a805701dc0f9833306e2441c0c0901f2116043c073817902e214340139587220a265c0218dd91085003e04a82ab0f420acc88880a905ea4dca002c0270299000e3889010800303240018677011642d40008fd101e63d4400281b3001e05e40c0812d203e0d2c02c80bc801f00047e880f31ea2019c07b90fd001e443404590b503ca442c2d28089096a000c24780dd271e1c1c38687110e661d0474682070e1e422418787d8800b00047e880f721fa003c886808b216a442c2d284b5091e00142608754800b00047e8802b01ee43f4079800f221a022c85a81e52216169400180dd22c208041e9817922060dec0964001801e443404590b52216169425a848f01ba025420684e30fa21f3c3ea93190e6600148b080ab0002011c01e8a2321b23d4414490fd061a02ba002c0b9203e022c85a8089036606dc00240b9a216003c886808b216a169425a848f01ba01140df80f5220a02e4a6f80aa8173022488580cf093e02e2045c003019e033447480fd1fa243f4108808b0e2e033406788e91fa203e47a880892216366c706910501734954884408b8116407c06680cf11d23f4407c8f51001e4434001848f25da1c2c241817d20aa04644ed81130a1a441c11195ab0171022e044800f221a44cc84481eb0006033406788e91fa2025407c8f51007a03f487e910b001e443425a848f11520b9c1719103060243ca044c00f00061a0c2a38557011206cc6e580028113022c0444113823214844ed408b801e088a044c089216a03e40458fd1001e0b5c88640b9846a4422044c08b1fa2442c007910d096a000c24780dd03e616940f280b92206022482a80f5220a044c2c287f30e864b243aa94f70402407c1c5908a8227003c88680cf0a1a143c6f1910681eb12a4a6f88188173003c88681e5221616940f9808b1fa2000c06e80b9040245840bc83d321fa03ec7a8908b023205c429082d9220d02e6007910d03ca442c2d284b5091e1d343aa87ef0e82161c38786cd0c763744888408ba216003c88684b50006123c06e80f301ee03d47a890fd216a019c2d281e500560224881829b07a60b9c8b0874d0fde0fe455f87d90b0a252c844850d0a6e5762044c11903ca45241bd850d02de16140bc87430eaa0802015d10b001e443407a90b50b4a03cc06e90552116193c3a8870b0291003e001848f221603740078237216a08f4044910500563d4411f819500861c1c384870d02ce4c6439980b92112022c40c931b04023f442cf80f728ea43f42a383d3034e440c08481c28117022c1b340b9811244142478237005608fc7a881950e0e1de405c8003221604740d792f10341022e0449105091e08dc015823f1ea206543838779017242d4001910b036e05dc8449109023a06bc2a38720805702e411b90b5000603cc7e882a50112441488580f31fa202e4001800f046e42d411e88190e26059c01591491b9650ec82a88e1211100ae88580f31fa2022488288190e321ccc07d90fd0172000c0078237216a08f43408677091e037474e8e9f22060a6c20a83d301162bd40ff802b071241540ae8ade817302248828237216a123c88581b30172422408980fb01e643f47e880490952206438e8741001a44447f2910305360f4c173893919221eec25981a588f2441a089c0b9211206cc04491050006003c11b90b5047a123c88580dd1ea208fc0ca804314f21c1c386931b1fa2059c39980f7040243f42cf83d328ea440c2a39149034e042482a40b983660224882910b01723d4411f8a7906cd02e60d98089220a000c0078237216a08f43408677091e442c06e8e9d1d3e03ec07990fd1fa20124254881904161c6438d871d0e661bdc3a0800d22223f9488183d305ce08140ff831d02f2135c01584a303490226001800f046e42d411e848f2216037405c8f5101f603cc87e8fd1012a4cac23d910700da12cc15d80890716407c0ea8045041602a438983f90f02440c1748fe52221022611b90b501723d440798fd1057611ec07d800f0006123c20a914920aa044c0448a0c882b43f485a910305362bba15dc0030366) (ReplayFast.packedGroup 6 0x120c384870d26321ccc75390f709a106260778003051d00160878053031200120d2c00111a20b9c888882d220506867a880030fd1064e5678988830b03bc001864f01ea1d547e887410192138a0bbc001095212147e84149832e5212085c34320ea48ca06bc4cf1d35030e0cb8088817f17b4543408387f61ee497687310fa64c1c86c828921fa03c4321827e80fb01f45568aae80fb17b40414047800211842379107077e3d42015c0030b2e2a6488640038006442a004c027012605d2001c047000600ac85a8fa102f20004023802b216a01f410e80d7017e030c37183d11d3e3a7400184470012441c159907305a20b3c87e877d0215035e0238003005642d47d08e9f1d3a00040bc802b216a000c023807d088e3d4407586e307a2002488384b300da0b4483990d905920b3c06b407d808e00ac85a81790002087a023c009220e12cc0368003005642d40bc80011d3e073c0e3901f2112011c7a8889102fa00fc82a807d044a052408e910507f600fc0e98657013a05e40ba82170125052601590b502f207ac88689470a3e046c1aa8596823b0f447a880eb012e3a7474f811d07c60fa488190fd05ce25f208ec05d00021f3486c84111ce20b2406bd0fd24de43ca03ec003005642d40238f5101d6071c84481d30012441c259806d00023a7474f85ab0b5a443436581eb00fa441402e87cd1ce24b1408590fd05921c2c56490f280fb000c01590b5038e42240e7901f008e3d442d5910d03d6167c01f80091122025c88380eb096601f49dc926b0e220b8424d874111d2442427484c90c3a4442023c003005642d40e98009220e12cc0bc80011d3a3a7c933805108be035c023905501124414887811d0b3e16ac2d6910d0d96143c4c492ed0fa6243473890fc823b05e4000802b216a089406bc00300a200ac85a80091d3a3a7c04580b79ce20fa2045d10f216a441c259806d21fa071c844809703a6073c321808b07ce440c0f482e70101022e1468e9d1d3e064a023c02b216a000c0e3908903a6002488384b300da000474e8e9f226e16ac2d6910f221a1b2c0f588a3017a0b3c326833e8013000c0bc800908f2499a004c003005642d400480b7203d005e176898480133d44004910508de03ac01590b502f205f482a852113b6576401a9089221e2d14ae98979221a4424888855109361c84a7783dc801f23bc1494009800600ac85a81791d3a3a7c20280b7203e05f482a852108ea4cac0ba95d9065e517c38a9311221a42242ae911122121544887811f08e618f4680924110ed000e0019105008e00240079055005642d40bc80011d3a3a7c0448f5102fa407c75f91030116087484980d703a216b484480170d95022e0008179005642d40019105008e0024007905501123d440be901f1d7e022c5c280428117011c01590b507d6002482a8e9d000205e40019105001e02247a8817d203e3afc8818e9f043e07148f29089002f0e4487982f7058a0ab2007c38300564a6c85a400980064414023800f01163d440048891005642d47e88179002d022e01586ed2169005e0b8802d015a00048878149093e005a004c02b216a003c0c3901f1fa205e4aec9089037605c407f8003220a11d42928715221a0024884400f8a423f4401590b502f2022c023816f005a02b4072910700da00ac85a8179092a407c022956b211206ec0b78033023a440c0f4839121e60bdc007411d82de00b41f287e511dd022e28680471fa2022c80f8045023a06cc290910f000e00048838467231e052688488a3025b0bf426489de823b0d4c01590b502f2000410e83e5220642640d5835121120e4487982f7056103de7a8803d00c2143474f84090816101c20291192212441c448961f2429022e001910502f2009c02ac10f2b0d011e0019105005642d43768292802f00f448e870926320394055926b0366167c10f400380060036236910e80073f442548049002e00340018047014644241fe842b004e00b400e817911da0534098901e808f3d442548049005642d405689f724d61c2498c856b1031000e00b8f511fa21cec001400d802e3d4487e8fd109de12a438b87d30f624b6400682b3056e436488890eb21e5005e7e884a90092011c00e801f00aa014c86c901f221e170c04580f721fa4b6497c8717002e569a07bc0f70349022e88785c30952012401590b502f20004a7e80ad023a1d6c3d99307011610c208ec4a901ca00ac85a81790e2e1f4c40c84e30366167c87f40f78952012401590b508860fec21688a30f5e25cc94f910d1312143c28680af93b64152023c02b216a443c00381790002024402380ad1fa20a2486c84a9015e1ecc98383fb034902be25480e50e2e1f4c25e8818815b12dc25a911112e64432045c01702620952023d10f004e3f44254804901ca00ac85a8179000243f41468643008e422404584e50fa24c6440c80ad03660acc15b821f043a43cc371831f26921104118901e811712cc25884b5220e4424908910c808f190c00384a901ca05e4000804712ce00342729109222212bc25a8767221a440c4c68303015d011e3e89319103206cc0dd814b203d00ae0bc800100563d44023905502f6407c1df808900a6441c882910b07f6118401380ef1fb2422408480f71fa206dc254808b0ac207ea07bc04720aa05e40bd901f00563d4402980010112))))) (q (q (q (ReplayFast.packedGroup 6 0x1324888813f05d243cc76390fc815f12cc04a80830006005488280511ea2375c38392c10e1603ac033800125d644342d589d7131a4224170809703ce4bba041c005203e03fc08080ae80a301fc7e88015220a028c00080510332024422f8479220e443c03684b30172020c0db88a309921d9c0649103258204b487e864305ce56bc1599227211207a405e412d8146000c000812d12e64154975910c81930fec002901f009a1ebc3e79307085a43642f5828904fe03c487e40b98332000403f8fd100a2024423c91070966005488283fb00da443c22f80a3000a407c87d9089012e040c06481eb01724432062c00100a2001480f9105009a000c4c48083255a43ec96281b32112547c0818a9d084a04da04ac015220a000c05287071bae3d440cc8094814b143400a9105253e4b044c491070a36016488640958a1a01fc7e88015220a001480f800300a2499c22f8479220e443c03683fb131212cc04190fb2112025c0818193019241540f5851f221901fe00a910500fe143404a8199014a441c885805701ca12a44c484b308c206cc97687d3138a43fa052c1d100fe148482a851b221a13142868005203e015c0dd9089221612d40d5409580fe029400a910500063d4406f80950a36443402c92050e1a070a04acf510a1a00548828005203e000c8838997069a1c1c94f92c1108603141b8956304dd01fe002901f00fe42240dd805680ff072c82a89ff221a07bc002901f020201a404a8015220a01340018001221603940a384b5220e131438a89c708be11e417092bd00fd051e23084b325d6143c39e937710850056002901f000606a47e88015028e441c885805701ca06fc0dd90b521121bb47a88891069a1c1c0e59055036227fc88641cb822e276a0d4c40700ba10fc000841104ba25eca36805d00024ab426381a923c5058e0d98dde81133a5c03d4057a2160394002901f008a000c02b8f51011244247498ea68113015c7a881cb2216001480f8045000600540a3889102c5015e0e5910b000a407c001800100ae11ec3768089216a064482a843303c2127c2d391588397442c002901f008a000c8828a7910323d4438b92ed0e5e06dc2848136836f001480f81010206415484481911cc65764270910682c712ac0db414788ea1c5202cc005203e000c286852102c6415200ac4070a1a028c0018001012a016422f847508f6441c7a881472216443c075848309661c1c94f844b002a228c0fa84c920aa147c88681fd13bd01669e8910b039601647a841cb8a1a101c88381cb01ca000c002901f008a01ec2598707253e112c00a81f520aa147c886806d012a028c00081fb0992036c0fec76705c22afc88141fb9146443a0fac00324fa481487a92eb2112273c8864059880e01620e5c40708be016444841ab812a001480f8003000204040f78e8705c2271a0cbc00305fa0c2487e910301da38720c2c50d0a1e03dcaec905482ef415408092ea81eb000402b80912216010c883910f08ce1dd407a80f7221a133c45140f78a1e10f207ad10b221e119c003800101ea18f432191111c0e43f207ac059081621dc36f843708820a2486e405980ae10e2021c043080a016402b84770871016602184050b3e442c002901f00063d4401f80eb08ea1154257910f08e6225c02c40c3893e10e402e8fd080b3001c00084e9121a18f487e89e52221010e882859f2216010c02c8f5108f206640ac40598006011c9e8910880874414002901f0a12442c85a80ef000a407c882804d0b3e000c021910d03ca01647a884790e2a442424d91591fa2499c0c89055192a01860d9844680b303bc2cf8005203e000c0008dd7008e1c3488487330e2a080429a8537036606fc54a8fd127c2093a021d1050b3e442c00184cb0086415402c8f51008e4424afe85350a6e2a54401811f221d016623c81911061011e6eb93a30515010e265910b216a03bc002901f220a0134000806903c232540d981bf036a3f448448f0b01b60b840239109008611bc2238f50808f132c2a9859c8087026c258849b23d500160308043000a204c8824005a216010c0308005008e3d4402c84b509624434afe910880c300140238f51220e010c88588910966016488280eb000a00c42cf80030002377ca348fd1080e120c8848711093e262a021c031000a14dc0214059800a00c42cf800302ee375c9d187b6808f065c02140058062167c0018001036601847e88059039e072c85a9089012e077c0619105221603bc10087510e16375c7a883bf008e0014883905500da0fec25981090309030e00080f501863d4207ac0611fa2073c85a81cb2112077c018859f000606cc88580ef04021d44385938f221611cc8874061806206cc2cf80f5220a07d47a88061216a442c07b845f1026224207bc0df0006120c0d5870d221a1ccc0fe406183ea03d48828061036600c40e2908903f6415424c8187221603dc73a41fb9ea2167c88581fb221d07fe0f3800325821e0439182e107720dbc1e3910283f7079c01e80df000611cc0db8483093e1c1c388910902ce1d04af3854724aa371425791110c7a13a20fac0f5220a000406140f581ea0746072910a81eb06cc018859f000207441df81492216441c22f84b301e907460d980031ea229e488541c3a512443a0dbc48301be293a03fcf51000601fa0d5c0ef0006) (ReplayFast.packedGroup 6 0x17410a934080c306cc00690b5000a407c04f81c712e63f4487e804501c602aa02ec001003643cc1c89257220501468839055000a407c080800300024bac87a9613221a4224881809f105a07ea026c005203e040400a9109080212e400180010f721ef42c592050912059497590f52c260dbc88690892206027c4168def1231010e82a9107002a4424002901f00063d4401f804d1122010cad5404d9ea200e482a91070a1a143c88684df001a42d42d58005203e00fc00a9109220e100425c8003221603ac03d87070e221de43a08f390912139430a854728f2444201cd0550072442a021c7bd26ee4814388812f2ac500e600a9109001a42d424f849b1fa2441402e90fb211200e407586ed1ea100e60f38005203e00548849107097201b400690b50136000c3768f51112200fc03d811d03fe1c1a006c005203e000c000803903ca442c03f80ef0b4a3f4400691051bbe06cc100875125920134883804302ed0136885800d220a0144026801522121014061405180fe3f44026805100d2019c82a80951ea1014601c910b0b4a03bc00a91090976079404d8005203e000c02881c1102101460069105009a014482a80610086021488882e9010243f2021c04d00fe3f448838043112202560c892668087005488484010e164bb488580ef000a407c0018915008655347a84085880a1484a2f406180fe3f44006910500ba027401c910b0b4a03bc0f28575002a4424002901f000600043a887d30402081c8fb81b3036a0c3c05a908921fa0b0c1658117275a0214939855480a300e488585a501de0794002901f0006018487e808122220144964875125e90146002901f02020034882804d0072000c028408180fe3f44006910500ba0bbc0544061800a407c080800d220a013401c910b0b4a03bc00a91090976079404d80030166444420984e70fa64b24028d4f725d614347979106801b01fc7e880392216169400a910909760794001849b008e3d4400680ef09c61f5439980610401013601c910b0b4a0054884800300a2441c0269105008e11e47a8405188be0144026910480a3005488484010072442c2d280ef0976000c24d804709c63d443e9804325da2452026c45f00fe3f4401c910b0b4a03bc0f28003000211ec0d0875102c60802021c0390aea00140c2850f01ee025201cd10d0086441c01c844f221500e60018005203e44340408f51007e039c03d87070e160294021910700fe3f4402e803920aa07840564039a21a029403f8fd100ba027402680510eea010c8838015221210040018005203e02047a8803f01ce01ec383869d0e1601b404d80011d3a3a7c05681df047a078c8449103022e39f4416838122221f6c2f08039044e1b9c08281070e525682056c09d002a442425c806d013600043c082e1034a036c87e84cf222204fc054cec721e502060528051009a000403f8fd101ea058c03f8fd1221602bc03b8051002a44240219107097201b404d80a9099e4444040818321f902061748641010102a604e80ef00ee00548848401097201b404d80030002165406d854705c24dc40d688110b161ccc243819709ba060c04090fc80ff001403f901e814b00548848043220e12e40289105015202943e8870900da07cc04d800322160654077889b1ea202b49b880af83be078422640ad8c760b8430e90b3222102a6882804d002a442402191070972001480f80030b3e442c077849b008e138c7a887d10faa4c643998e6b1fa2111c93381b30322193c82a40a5802a442488580a38b160f0c39040518086441c00a9109000a028c80f404d8086441c00a9109000a407c22f80a5009a0144051c50d0a3e56ac0519054809b001480f80a5220a013422f80152212010c88384010972000c2cf85350a6e442c077849b09c61f4c3d9910f017e10b2052c45f002a44240219107097201b4000847b2216443c07780070342228c416910303c6252400d90f280a3010c88280152212442c24d80ef220e443c028827f0fa2162c39088a30a8e51e2028c0070002190c31e90fd1c164442021c51b0086146c265859a802b001480f8051216a00547e8807f837e015a00ac051216a00548828005203e000c000910b01de01fc25784c5098e1324883910d014a444423081e50b4a08040d981b5088e4ab48448f51003e375c0c481af0e0e1c3c2a387ef0c36161a03fd10b00a242d400a9105000a407c054807f0a1a146c28f910720aa12cc23088430147481ca7b407f8152442c02890b5000a407c03f80a3220e486438a92110a8e11e48448fe11ea1028e0548051000a028c7a88447007602bc77f40a3a216014485a85a70006442c259806d0152014485a80a3000a407c00080db05c202b484480af8aa6273c01a9258815b025c0ef81b507b502a602890b5221603bc002901f000644340f285a525ea029600a910500061d443a6870b014a375c7a880a9220e11e438a40a98e9a029403f8003002a44143a8870b1bae3d44976910d00a242d40028989030a03dc0d880958152415203fc015220a117c2308715220d0146885809500a2574c883400fa2163d4407580670002003c88181ed052602b4485894921e501460018015220a01447a88dd70e1603ac033809500fe3f44057905513b6072c00f9089012e02e40f5910d098e3b3205cc4b30146000497782e101b6)) (q (ReplayFast.packedGroup 6 0x2ee11d80ba817f482404880f303b102f629480308173388c71286ca816f05449f84039941200e45728131158d02d606680cf067a54ca059c5eb0bde21da058c0271c7101f65c485ef1789003e03e8027001e04c424b85f12b4502be36c8a18815b167c01840ab8c2e0ed4a5083430d36213442a8787102a20ac3bb92330c06100c08383d90a0a0704400407f82aa4ac430b836b107a15ac8ef91db05ce15c437f807f0c8902a62fb8644814b079caf340a38d42057a042c759010a218204fc56d19250216042809586d200c2042c865010a0222045c00b04865462044c11f0d6502161fb8836810715b46264081873e393a03fc0f1096a0f8203dd0db0ee901e634f861b076a0bc2034c93f0ffe20843fe91d90c364d8c411939f259a565c32340678c3617c4a31406194063baa02ecf0f08ca3c1202cc243049d015e295803080ab19fc27e4051800600c2026c5d90ba216ec12d402d87de111450940298ada2a32001c0290dbe000c2d740298c161b7c06b865080071b7c305865100061324b014003805a09ac30594550c6e16ac81e88930c6e000c01686df0c16196c144848d202e1fd41418339058219449b685ab0052170431d81c911ca0f2c06384cd08be013408f8ed4809b35c4000806b1daa17fc80c85df101e0bb48bf8fed22fa039455f40038dbe182c32d802d05060ce431b865126da00a400c804d11ca068c2668002809b1b7c305865b005a0a242469017058229dc19c8027074d00a6305804d0ba21b7c9f6865b00a24a6c01484c92379014629c860b009a174437685ab0a6a1b7c32d80fd26da4fb4295802d0d12519412087f527f205d474d83cd00e6087426487bf036607245fa882e809b1b7c61f402d8c161a2436f804d21ba14e42d586790cb6090407e821d009a437433c86df0c16519429585350b56196c344824100a20c2c9f6861329321bb4335867f0392155c01683150d42214c0048c06805b0f243ba84fb005901461b4804d809a083c00585ce809b1b7c7e9860b0dbe04ec09c8f3501fa3a6c10e84cf099207242ac800b1d59010e0c58054807304ac0948bd8806f499c0ee402d87da05848cd846b1ee500ae29a80308037289c51e40178d220eac2f34015806e008c139400fac420832006c3b106d900162dc8621000900261da9294800b0a7c1a383ba800722e480c916e8003003c22f8005203e006c7a8803f0012003485a80152212026c001800108ea442c887910501d6375c023849b000e0ff495a87070e22170c3bc874121b21c844b383dd0a8e43f488882c10e3e13343b3910d220615ec00b400f80363d440079105082e00b4886802b000a407c00d8f51007e002400189af00b100b6015851b001100ae88580152212003c882801b1ea2000c2378dd7008e1c1c384859f0ef2028c39085772219003e0048405001e143422a84cb221a442ca2f801b1ea2003485a80152212000c74e8e9f0056063caec8175065e42242ae8551221e11cc539402b8012132c886801b1ea2442c0759111095e001480f803f002a442404d800320aa07bc01590fd05d24e12015c0090996443482a81ef00363d44075911101b2019c00690b5002a442404d8005203e000c01587070e164b044c9834f22060dbc75e402b80363d440758005203e00fc0018078801f442c887801b1ea200242398775001e148482a400f8006006c7a8910f08e6001480f803f01d601ec38392c10e16001c004800d216a558c0f7910d0996003a00dc009001a42d400a8005203e000c23c81990dda499c7e88b4d004e015c51d813314f500260049107002a4424002901f0006442c22e95ab26ee1c4400d8f51007e129200dc02b0366015c7e8800d216a117400d820f038e074c97980152212002488395ab0f724a14885800101d21bb4062910e803700ac00690b50366015c7e881c703a6442c00d8e9d1d3e00b407580f11ea243f497980b7226d00b600a91090012441cad593770e2200ac00690b50366015c7e881d3038e442c00d8005203e000c000954d1ea24bcc89b92c5065a022a015c0090036441c00690b5002a4424002901f0006442c01591f51ea2224401f80eb011100ae8858009220e0054884859f0056111c7e880e5093e113c8f6402ba2160054884910709723d44448800d216a00548848005203e000c01f80eb008e01ec88287110e82138c24f91011fa10026015850d001a42d400d800500023a7c4ed818f005a046c08c8009024100ae286800d216a006c00a9109000a407c00181b300723d4401f89db031e020c0e5811b211200ac2d5910d221622440f5855101d62aca015c7e3005500e6286800d216a006c00a800500023a7474f818d02ea57640b8832f1cee4224016801f0122024c89b85350ab6003485a80152212000c2d5910d221e154408f8aa48037441c00690b500024154021801b0a1e44340cc85ab07ea08940d98039013a442c887808b0bb625cc888403980ae3f4200dc0430072001480f9055020200548849107080212e4036800d216a026c02695ab00a21cd42c593191e7212242a3801b221a1544844805d0366071c7e880450156038c05886eb21fa0acc113829d28de43ca02ec00d216a117c49381ae8037441c00a91090072014439a858b1e72151c98c800103f6006c879805d1fca440c1c884f680bb003485a80612112) (q (ReplayFast.packedGroup 6 0x1b744908173073e0afa04fc07f004e017c5f186dd12423ca402b81730eea0e7c86d809f0891017e182805f10c204940908c910d921b0435d90a70ada0152090c6c90d76017c43086c1214e04842b68b83024215b43a386c90d76017c430807f28ca21dc1898085280233da090c7470d921b0435d805f10c2429c03f946510ee339c5c083132802021204fc53910bd017e02f809f1716048462793f10f161d7c1ab82df19da344498a8cfc82431b04090409f824a027c648809f00be2e04124954f19cd021e1d880872a2d04869fc807e813f017c092807f013e21dc726856d014e217c08ec07f170600c40908c4d049214ac248815d0ee9027e04f86c100fe15b49fc805f17060c4c124943f1899027e092809e80bf017c018408382ba04ba02fc07f00be1b049fc405f8d9201fc35d8e4110ee04940418c4b19da339c4ad8c910686185c2da94a1076a3c64097884d10aa093412387870eee1e8c02f40838d9201fc35d8e4110ee04ac29585390eea217c08e812500fe020c0ae812d025f5284a93955a825b15b4090412b8ada33da092c6c9024a04ac43b807f261618bc49086a30eb2029c3ba812510be05d49cd412b80b600541d1885e824b471403fc865004e055403f88610682022441b87ff024a305c0629046824b219403f8861024a04ac0aa93ab29ce4234347824310c20d04044883d0dfe20dc40a87ff02aa3264823812d19ba56e425088770e9637c2096c0890d1e09ec41a412b82aa099a092c8610682022441b87ff02aa34440a0904680ff2194018807f0b8205541e0808480ff000c43b802711c6305c0928acb00fe2fea092c027182e000c43b8155024a1b8c1cf821505b9049601383b316a2305c001887717c60c4c1b58bfa81371d5c0f9809a823b15b467e409b876205aa008c9b3013600447f1408f829e212202cc05926ad01be047806e8233548c4ef40ab806232d464e811d024232ec044883d0dfe20dc40a811f015632e408c8caf0d2632dcadc8cbc823332d401380ab1972327408e81211976022441a91d9107a1bfc41b878d0f321e1c3ff811f00aa0acc49e8be7288e14b4a228dad0a5232f452f819d08fe324c10195190cd2049408c8dfd115e136c20d922b0959015608e8095025632d40558cb916e632ec42d8054825704740908cbb011220dc3c380270256002a090c095023903c608e80f1012a32ea07ac297279903c60788cb5070e047404488370f0e009c9ab8be681e332f408e80ab1972005c65d81210056324a033c6970c3617ac2d9875f0ec2398411485e6802f186c2f585b306de022400b936500ce0a641b6883d04521d8437f932f259e518425980f101e904862d980ab1972186c090411d993a047464980ab197232f426d85f308a642b2095d52f17cd0486ade8c9c823b04740158cba823b047461d800b0486009c6178be6823b32d40158341197502ae0188cff000632d45b9802717ce09240558cbb1c9a30ec9f8878b0ebe530c29a8c928157009c65a85ed04b1017e02f80aa80ff017c03f411b80be488208cc05f0bc9045e02f9048820f017c408410580be1cda080c05f132503fe02f929c81ef017c78a40f580be3b22079c05f0de503a602f86e681cb017c0d640e380be1bd206cc05f0ddd035e02f86288193017c93640c79e8e066c10440c59f66108419140c39842000c60f40bb984a2ed4a738da6816b009ca1c40a78a7200c204dc9b31faa0ae487340998d0e150a04bc69b268d01a602f8068811b3924043c3f12525018e088958680bf017c03188370112021c488856d122d021e0318837234e017a031c0270f32018c99888f080c71e642b6933111d5017e031805f006101f6189840e80bf01f4013852b0a721b6c992805f128221cc4d593310f361e4c87193f9122d01f601880630a6a14e402d807d010e0e7c10a8037011a231c2b688c2811b026c04c808d0d6e394c316867b2782496a046c85721be02344b289bb136e26fc4c18df9084217e43cf408d813602642b6895f1322266c3048994810f02342b6825680fb01f4043808d914a15c44c140878a6a016c03e852b135623c404d809913921a6404389b7000626ec4df901b26dd021e04b80990492390a03ec53500b64c9429c805f80be15b4436405f8262017a031c9c30ada268a02fce19266101560138be6803b17dc05840159e2e0ce400a829506560a4c13e8055003a3d4c717827280ab0ce432a8015065605e4246809306720a4c1948fa506f20df41bf805504fa0a5478b80c32a6e399c31c8fe50b26133433693950f7e2e344a1854526662d34658852280ab1b8405a832b1e2e0ce432d829304fa0ca414a860b04e6018c00e80db172a195200ac3390dc205e403e8087002a0a3423c865b0caa588c35d8e29060e3f947a9925f079e024c353827d06f20154293401580fa05e40438f1706721b84053865b171a195419a96230d7638a400a8273006608e47a9808d010e3c5c3b386cf012624ec294925921fe575c02f40a786720cd4708407d867205e403e94e11d7501f60bc92671e2e02ec06183390dc20f4422080c502aa01f44d980a70bde0a7c68740c582f2456c7f9913f111644e43bd931921de03145e292d9071a2d745c481b30252108481994cb22f10316877838d0366093a061ce4d2c4e0ce437080b50cb6506471486cf0ecd) (ReplayFast.packedGroup 6 0x224420877726b603b4466883523b23d140f280610c76003417480690c4e0322034c0691d5a02244208777106a476441e8761106e1e643c3811f0d1e017c01981b3198e2ecc3ab935b001a3d140f2830d0622130c013806d182e0ad49ab406980d20f52036c3b115460e5c3308349034e4aec06b80e500da17a2034c033074a3ab404488370f321e1c08f806580be026c60340619d5a01841d9806500d2009c61040699d5a1dac347805f00ca0064044883d0dfe20dc40a815500d2009c61295b9180101a61ea8065a3fa3ab43b5868f00be00cc03083a50032022441e86ff106e20543cc878702aa026c6628cc72b723282030cead00be0064030806900e601945bb8bb30ed6185c00640659d5a017c42d8cc500ca3692039c0731d5a017c00c8089106e1e1c9ab806880e70e1c756406980c23ab402f802717d6305c5ab806586260dac3b5406180c2009c61240619d5a05541ab80bb070e017c75680191f5e0222010c3b10042201202fc033073e00c47fc807480bb1a6c1de914700be4d2c368815706e9012e2118008808f31e40288c7c808336540288d9880672c4c68c8571164500be1b7801880431a3c8ef92472a321bf430f804b056a1f12007c021001e588a010ceeb02aa1a1c034400f9dca003c0108041005e13344fd8eeb00f60022017ceeb001e00bc01940418082011c1438de0808f003c01086890d7e1a1c362804700e60182023c8951dd50106344800f086e008402e871500ee0024343806502f214f42cf804708e6010478140479e363c8c0238f0480bb003c0048689086e01dc02e807925be37a203cc46308d6379a032c00f00420262020c47108da37b2019c0090d123c242368f00805f3bac00780090d12118c23384371e05003e03c807f1dd6003c0108065005e03ec143800100660214020406580fe1a1c0aa8208805f39cc36386bf0d8a3784017818100ca02e2007c0fd00fe3bac0aa8041095e117c042800105060a1c7448de1001e0ce41128ee50b3e24b407593a30101003e01086890d8e1afc34386c50d16003c55080b9059a368c0c3814b1c0a396471e81b320221c1c0b38561014902162ef85dd1dba13347764041833e030406d941d0081020627484e30c7615b4550407f8a6e00c2017c02f1c7901ee2368eda80f3001c77540698c5e291477640418cce19bc34382fb05fa0e1445c8a451df900be6f0817f1ce5008677580210d121a1c05e8a0280431a2434583310042028404e8007005e3a547618e1305723d4c46a88df0c423cb2010c021018225d4020866c804300842908eeb1dba177c00040678a520022020c4cd1bed00ce0aa8eea80430a1c01085310012378477584731dc9008619c828705f21b1c35f86c50d1637840208281004200cc0a680b902de38f40be83c910fa3b5a020c287067237841418e8900823bac19d82f90a1a019c2908edd0bb611ac7768e671dca3b840758f5c80cf19bc8ff405f8d320ef49184013876a0d0c1ad87870f4a0f642b78012809f009c0494013876a1e443d2884d243e3c7c05183d71caa4b1c17980ed0b02041a004c7470012019c013807a8013019c004805f0026014443b861b064a025c426884f10aa009c3cc87930eee2d4404f955904ca4f640dc83a51595004e1de834700ce002434b807f10c2013c03c8775004e029c5a8885f0026057430983752a4e3b12027c5b3077a002434b88770166186c192930d260642b404b884d00d609dca1980690a060ffc086804f023501e602b807e80cf002403f806700f2014443080a710be04b42d983bd06861a5c86d87c102ba1e44381848b0f0e1e64a1988550b064fbc7ff881d09ea3b1412382ef0c420bfa03cc067077a0d0c004869710ee186c1928097109a213c3c38799102a1e4c9f78669103a0ddc1b98375009606f4081822b04f2079c01880790a8e029417f87450b723e3c06c8403286501e629d950b074a017c03f811d2779019e004806710ee01e403f86971c9a029c78b801310be30dc5fa861325263b1429981f3109a2b841d2827080f31c0403f40678012021c0338b6f0f12017c03f80790101019e31d83b1010a02cc03340798c3618ec35b86bd1f4e157c03c8b8516dd021e30d863b00be01fc3438087057e0e94365811d8c5e3bba043c07f0db62c2403f86dd0db61b0c4fe80798c361a5c04340678b66186c76287dd1d9642b4426884f10a203b403385a70ffe1eac3b48933259e1d0425396148013047403c8877001202141a28dce823b009c004807b97aa01fc1b489f080f3002403f80271c9a2f541a2807f1c9a009c053885f002a0acc028886106c22f542d9869700f60d62004c079001221842d980270d2e01fc08e88770166186ca6088e31e52015c762930d215a0d1c04b8775109a092c122882b021a13b427987ff1266046e253811a823b16cc013836f05661a5c03f80a710be00545f193f1068601ee3c587850e4e1d7c1758503023901e603f83b5014e217c03c92c7109e1e4c018852b00f501e6090807f0012218403c88770db20ed434b805f0c261774329830b07ae1e9c3c9953082430ed41e8836f079245ba03cc5eb00f1002634b805110ee186c090831300110486028887702421c0c42a8324824301fc04f8121024a217c095812d80ae1dd2095c34306de2fd478f4125814e01fa090c07f00be)))) (q (q (ReplayFast.packedGroup 6 0x22441b87ff023e00740418061048604f400b8d528107022441b87ff023e007403dcf930486018603d824e80b3003c044883523b220f437f8837102a047c00e82b300b234844bf8d250d1e347ca559381292e185c7248f9b05c600340f880f680b3016400e806100f73fe4018406181e201640138089106e003c4208777106a476441e86ff0f321ffc08f93371cba129c03080171f16362a030ce390102363a02cc24f0486009c02c400f804e003a02cc11f04a5003e0448837001e090c08f87ff1f26305c08f8232801f01640448837001e004c2b080f1004e007412783a50f321e1c08f856317fa026c692400f803a093c1d2860d001e00c202dc089106e1e643c3811f182e329c04d8d5680b33c5c00ec05b003a053c0308031004e022441b87871962016460b40618062016c00e8339029e047c04488370ffe3e4c1218883049d016e00e8061029e022441b87870ffe047c013805b00f6411caed8509175101ee0308bc900b701ec00e814f00c2022441b87870ffe047c334808f00f600740a780610b82016c3478089106e205441a85b50c2e4e04aa094ff0aea1524275847f00fb1554009407b803a053c0138061002e2d7a030c01d029e022441b811f200a018403d80270c2a305a03dc01d029e047c0448837200a02c2030c01d004e053c044811f106e401440a8b07182d0076030807b00fa047ca73801c80fb018403d807d10b6542412483450e5901f603d801c80c301f45b8806100fb01ec00e8341011221043bb883d0dfe047c03d8083179e01f418b83df01de192a03ec07b004e0d0404488370f3221043bb8083068a025c018859f04be1e1c3348085023e1ffc04393ab049a091c46e8bcf0126036441e86ff036603fc04c809d00fa02a42698b9c80fb01ec013825f011220dc3c38669010a237408f93ab049a091c3ff808701c61dcc07992bb179e1e640d986191d0237f40d3856100f902769d381010c95026604988dd068a025c07f80e30ee603cc95d80e90f5e1d341ec8395072608040d382a70262158c82384d50855025e1d783d903be0e52049c30f0759021e2db85c50a1201f2042c12700f9020e1a0811f275602244208777106a476441b879904be02060d983b10eae491c402958f1e8a4d6c0768103223e1d243b986f71d02411418d407b810602040188341023e022441a8027010e1e1c3ff808500f619a4047cbcb175a1424823408796fe2d3c5bd80f10d1e09ea042c08516bd02061a0811f010600c48028080810b0d0403d8b4e810720dc04483408103009c0418be501023032041d58100c202061a0807b823e0ec403d401d803a02244208777004e38e403f856d183a03c483b8b5480ff2d4c5f290771819007600e83c9004e01fc157916e808314dc020407f805e2f8203ecbad183a216c6c7407b940e4f9c95f407986de03448904075883e0022039c67d15f23ad2036c61707ae4a543d287a90cba205437f839a80d73cfc2a88f7a80cb14d40048023104e1d4a030c56d01e1003e007814480bf003c95c405d801e52e202dcbc91786005c5e540418082006202ac0270be9011e02f88350f1e20dc3c3806b008e0acc02a806518d2400c078405580be21043bb88350f1e476452b887f1882299c72a92cd291e53cc1728116808f01ac1ab805f106e1e1c03081b310821ddc41a91d9008e295c43f8c41151e28b45338e5507ae477475481e506220c342618567020d011e02f88410eee20d43c788370f0e019402a8c692ab627a40bd92328083016c0208047029e0174035cc87156236746c2405d829e0174034cdab151d0176047814f00be20dc3c38061036620d43c791d90f32151c018859f00d231a41a1805c80d3053c032c05f106e1e1c7324061948607e49198ae880bf48fc459404780be011c018800f2b9a2e1497b8611207d017e0188ff9008f01040a78155049e090c9658ef6808300c402d8041029e002461485fd185a1b8c023839f042a4ca460b404780b6053ca26404180b6053c0208b5917ba016c6168155182e3bec958404180b6003c370814f073a18349438c048027017c0098ab480671d4c0044013804e50e400980a700c1004e0568012805317cc0044013805201a4032876b00c200c4019863b00a2011c4ea8d6b0262004c036403380620194019876b008235bc03e8c648083019418a8061005204c4034876b29ae042c3c2806b23b214ac00992c70c360102034c03100c200cc12480690a6a530c0044069900e1db49ab403380621dac019807516d223342cf802900d20182019c03300e601d61b4806080e7018429a884900c202bc004876b00e60ed463e8c5506ba31ea039c0090ed601cc03a8c7d18aa31ec63885f909b61a643e54075a3fa1dac0149431010634e2039c52b00c101b62958d948067018401980310db601b45fc86792bed01b603080310b3e00a4032876b119a2da4034cba10262004c2958bae805300a453f4065812a01863b5805f1d5a0064756806500c20e8405a406180c201440328069053e3ab408f805f198a009c4028c2080cb0194019806d074a3ab404488370f321e1c08f805f00e64d5c121800b01363312039c065004e030c0304065804e00cc03683a500d23ab404488370ffe047c0328c012c523042032cead011220dc08f87990f0e0194019406d80be2ddc756811f0eae) (q (ReplayFast.packedGroup 6 0x1e94426935b1c921b5418b869903ca01640828529096a12ec05787c8805f15b400ec0290016000c30b8069002e00bc033801d00f60e9401880a3015e14a40418699011900a60348017000600a40178067003a01ec1a283a50c1e01b418580f5052100a60018069002e15b402d807100c2011c2b0914f033a183c04e800d276a02a200bc069000602641d8834506420082001c08f006200ec001801d006e0202001c03b004e00bc001800b002e00a201dc027012e005c001800b0ada02042b080a100be0184014c2a90041005e0348027010200a40178037002e007201bc0670062158c050805e802f005c1598051001609240429234805300a404080370062017c2b080a0806f015401b80510016021c018803b011204c49f5878b0ec602941858dc8814b19540108613160d015620c82432932002c21280548077000c29b803a808f011c3b888552a2d028e2da80a30c8a1f2441084a12a1d028e2538870813b183c33f80a5111e389a04dc09b0176032c7b2409b81aa3da2006c0a9293e003204cc0270131024e85891d10aa2472a045cf850aa23e2203fd1771eca03248be406581ae4612027c04f000a220c040404f800a013c19c8327066e020404e8b85033a01941e7404f800a036c37185ae803300642b680168077012c00540378ada0182014c027012d005604d8250800b14ac29a8027000a08541cf8f2b006e220c5c2848d009e4dfa002c52b0a6a009c002814b001f40cc00790292a0240ac065902e801f02e481740058076009c0498005043201fc06280390052000c00a8f171486006c3fd800f011602da014c03b004e001410c807f018a00e443483bd0076009c002821900fe024c118802910d20d9434b80c50072086c36888510dfe191c185930304ea53f2002c03b004e028c29c80c500721b8c72d87fb000a21a2062c03b004e14e4431852b1c9a013c1b2811c800b001450d40a380760202049c027007614d429b807e8117012c062809b012604a45874073814601f201dc6e3042a16bc6588123042a0e7c0eb819d00760196371806f1ff23cac441819f098e16440278671026a2cbc96a80728077048c10a839f03ae0194371806f2ad63fe40e6803b01150196371806f1ff2073429a852b21c2499c962841100c9038e7c688391e85036e10a808081b341840bd90c081af46242a8909c81ab031c8c5400988c20022065c467001103262328008818f11a400440c388de0022060c473001102ee2358008817311b400440b588c60022059c471001102c62228008815f17e400440ad8a8e1672055c54724b1004e2ac80128153156c00940a58a02004a051c4f90025028635b8012813f563408c409d9ff205b200ac0270029012602483c48137170406a4099805e025e2b6805a80d3011c2b6806881271084004405584920182010c0210ada0152005c00b03b5023e00584508117002c063408980160822043c00b05b5021600586f08107002c06540818016173a03fc00b143d01ee005954a80e3002c4d24069801632ea033c00b1a4501860058b9a80b7002c6054059801634c202ac00b1aa9011e0058caa8083002c4cf402f8016306a010c00b1b1100760058baa8033002c6ae401780163642007c5ef001100362ab8012801700341d9800a801b003c0068069001a341c02a868f09e200740058055001a03c400b83a511e600840448018804320dc42082710eee0c6200bc01d001a009c0178c69002e022200ec031001600347fc8764801f002c1d98031004200740078089106e1e1c29b800900160e947fc8799023e0154006843722f2107c6a8809b1949007600e80188043003c0068de4803b0074005400f8016003c00ecc430061003e00583b3006233fc00c800d1b0232d46c288f3011220d48ec811f001a361434780551c920082005c031003a011c00780410016090c02a93570eda210435886b318ee17f40334047801e0104005824300aa000c6178c8c8083003c04488370f0e0fcc02a401d801e01540aa808a801f003400e8041001e00bc634400f803a00342e4808910821ddc41a91d9106e1e643c3811f003a00340208cb500aa003c6c24041801a00746c28ba500aa0d140188059023e022492388371afe1e641cc9157037a0ea45c28b26803b007402a800d00b6011c018801d0081016e00e805980b244c4018401d80b200c402a8089106e00741cf8b85042a0ea4138401d80b6015402c801d011220dc3c388410eee20d48ec8799023e003a02dc00d1ad90166006876480ab0a840138e850062009c02c83b300b62d5402a8e39182e185c1b591dd06160c4c1d4863301e1016e018805900aa009c71c8c17247e21043bb883523b21a3c1d9802706d6392418583a90c6615b403f4059804e00342fa4055801a00c40018054803b00346834017801a36140558c1500e22c9a007c08126ad00361a08059001e007400b80610ada016c08f8089106e1ffc823841d08523e4c347883523b22054642822d069200346548e49071e3e6a006c08910821ddc41a91d9023e3d14aac935b001a411426180ed03ca0ba44cc80fe80b715bc58c83a5004e016a030c05900c215b46ab4061823e022441b87ff00b21e1c82396290a1219a40138c0c802f016400b8089106e1ffc08f801d00f6022441b87ff023e00740308d57048604f200bc00f00b2) (ReplayFast.packedGroup 5 0x1c0598f65146a3a0c00f80150027000c02685d50d8230fa005c0430dda3d940d9802f0016257420280471fe238fc0e38012808f001474882b3086e20cc02881430529010e001800500621b6c29585af1cf645f402193f901360984aa2822f22d5010e00180310db616bc73d917d00aa45da01ec027277e462c01e80271cf6391c0218459019e05247b280b300e645dc031806480874efc22b403da2fa000c002802f004e462c04d80b500a652148bb95870296044405f86c327f221f4a81916a805f013c7b2802f008e00f438a800a807b00f48608043009e388402485ab1b46004e03280128093011c01781790a7d011e0028003009e010c7108027007a430429581792a464efc0178f6508ae002a021c00300ae05e40ba8003005e05e4134403d805e009c0278f6503023c9c8178043006614841b1402f800a000c0278f651dce05e429785352316001c02c80470442548c2cd81b300b6462402e90611c4207bc0e281cf213a3fc423a8109007a45dc01780490e0e46140b3899d034d017600280032a4605d4352811300b9011e001852f004e013c7b28179218206047938047205e57649fc810f02961b0ca5a4059804e013c7b2847d00b243040c08f27008640ba02cc005000645f48c585db231a177c00083070a6a001c0bc952302d20144a99805912e2418202dc005009e3d940bc80dd01be039c7f890c1013e073c7104059809e009c0bc81531c424efc7ac404f800600ac0028027009e016406c902f00a605e4a4280cd2bae53240a58111213a02fc1d283cb055645ac1c8913c80b3000c02b80030056000c0bc853f06d205d2027c00301f205e4027852b0a6a0244130802322ee015422c917c80ab02d48c5404f800a05e4aea4047800601dc0bc802703023c9c8178043021e28a463f852f00fd00960018539004a00ee29a8002804b010401d8047004a001402080f127520af2023c005004e03c45ec801b076a05740fb89e90f4e02c428a4041812a000a01dc5710062345c01bc52b0005001601880030a720012017c0df0b45006604d95010031008601080c10172032c7bc402180423dfc0048f82805300a40178037007602cc0458f40807746bc2a890a8806f030405c806a805f00bc06080b91ef900be7c480b3236500a607182d30186024a010c0c3018e46b200ec09b00333d8c005c09b0016460200bd50122ca030c8b5400b818245f2001c081000600c4371804f00de056a001c0810032009c0108069002e000c30b8029001616d400e802f00b601841a2856107620e943ce82a30062159c01b8a15104a0674091813117a2022201bc3b1008216d430b81f304e2))) (q (ReplayFast.packedGroup 4 0x21a41de8038800b001400c8037007600140038033007600f40694007800a001c2d58037007600f401580210cea1c5422c804d006a02ac01440058012001401d8003006e0564130800724c2459c065916e801300ec001803702b2499c013800504c21bb406680fb03ba0e940238053117e34d41554005800600ec1af8037002a001414489d9003e008c22c8013000e0024029804b22e50016001803b006e00f40138005290a575c90493bf019e044408a85af015a0032004d1650012459a002c007000600ec933804300ae28d40024043802a000c01d804922ca02e48b74005800600ec933835f00ae3a0c109801f00460014131936929f900160038015000600ec9338027000a45947f4902721da12a43f38b52800b010c2b6800480af005401b803d0b5e075485d826d169a001200cc0370076006202ad17304c23d8a027c0370061013638a8e7900f90016002804f18c1012e021804b00990016002807880a700141174051800a0872027c00501a1013600288da8093001443e4047800a235a021c00508a5000e29c8002807b1b6c001402f800a32fa015c6b5000500960d98024802b00141e44007800600ac003400b814e000a003c003014e0014001802f004e00f48178043000e0884613852b08b600b48be4007801645dc021802f2316) (q (ReplayFast.packedGroup 3 0xdc001803b0002056422d86cf002e3d7a000c003004e00140048869000e00dc01d859f00020034007801b005a3d8c8b3803f24c2014485e92db02660092007c027000600140a58abb076e4984028400d800200240038005006e000c01d802720ba416c016926100a22aea000c003004e0014004803910d2001c01b803b00220004007800d0bbe4192007c005000600ec2cf800f20b9004693380270dd20a14143801105aa1fea007d26700ee459c7f69261008a014402a90bd02f606fc0f08a1100ea0382006c02d0162178c0bd94f1005d00260138003000a052c01b803b001d001e01380050006052c01b803b001e) (ReplayFast.packedGroup 1 0x8200040028521017a000c00e4005801605d40004003809e2234000c031000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37843 : (runProg 6 (evenMask 217) (s37843,get4 s37843 0) p37843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h51 h64 h79 h84 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,Z7039,(R u1 Z3 1)⟩,⟨Z780,(R Z4728 u127 127),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5365 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6056,Z2735,Z2735⟩⟩,⟨⟨(R Z166 u20 20),Z4026,Z7298,(R Z166 u20 20)⟩,⟨(R Z969 u115 115),(R Z4853 u102 102),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1879,Z5488,Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6344 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4312 u127 127),Z7587,(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z4991 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5685,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6602,Z3337,Z3337⟩⟩,⟨⟨Z557,(R (R Z4514 u102 102) u106 106),(R (R (R Z7752 u28 28) u92 92) u116 116),Z557⟩,⟨Z1386,(R Z5247 u102 102),Z1386,Z1386⟩,⟨Z2418,(R Z5776 u106 106),Z2418,Z2418⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3827,Z7098,(R u65 Z22 65)⟩,⟨(R Z807 u79 79),(R Z4750 u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1724,Z5391,Z1724,Z1724⟩,⟨(R u51 Z2836 51),Z6128,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4081 u106 106),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u29 Z1034 29),(R Z4875 u127 127),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u46 Z1929 46),(R Z5600 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3034 57),Z6416,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z4344,(R Z7621 u116 116),Z436⟩,⟨(R Z1208 u20 20),(R Z5012 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2224 108),(R (R Z5714 u102 102) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3384,(R Z6680 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u29 Z609 29),(R Z4546 u102 102),(R Z7785 u116 116),(R u29 Z609 29)⟩,⟨(R u126 Z1544 126),(R Z5269 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2456 46),Z5821,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3613,Z6909,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7176,(R u1 Z38 1)⟩,⟨Z859,Z4791,Z859,Z859⟩,⟨(R (R Z1764 u102 102) u106 106),Z5437,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2888,Z6200,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z309 7),(R Z4210 u102 102),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u7 Z309 7)⟩,⟨Z1103,(R Z4926 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),Z6484,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z478,(R Z4431 u106 106),(R (R Z7651 u28 28) u92 92),Z478⟩,⟨Z1235,(R Z5041 u127 127),Z1235,Z1235⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5732 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3441,(R Z6774 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z665 46),(R Z4582 u106 106),(R (R Z7825 u104 104) u116 116),(R u46 Z665 46)⟩,⟨Z1571,(R Z5297 u127 127),Z1571,Z1571⟩,⟨Z2560,(R Z5858 u117 117),Z2560,Z2560⟩,⟨Z3651,Z6939,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R (R (R Z7252 u28 28) u92 92) u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4829,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R (R Z5463 u102 102) u127 127),Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4254,Z7505,(R u7 Z336 7)⟩,⟨Z1129,Z4954,Z1129,Z1129⟩,⟨Z2049,(R Z5655 u102 102),Z2049,Z2049⟩,⟨(R u126 Z3305 126),(R (R Z6546 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z514,(R Z4472 u102 102),Z7717,Z514⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5755 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3498,(R (R Z6840 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z4648 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,(R Z5326 u127 127),Z1634,Z1634⟩,⟨(R u51 Z2625 51),(R (R Z5990 u28 28) u92 92),(R u51 Z2625 51),(R u51 Z2625 51)⟩,⟨Z3708,Z6981,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R (R Z7058 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z784,Z4736,Z784,Z784⟩,⟨(R u65 Z1694 65),(R Z5370 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6068,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4046 u127 127),(R (R Z7322 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),(R (R Z4858 u102 102) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,(R Z5503 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6362 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4320,(R (R Z7591 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z4995,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2154 46),Z5696,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3352,(R Z6634 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4520 u102 102),(R (R (R Z7760 u28 28) u92 92) u104 104),Z574⟩,⟨(R Z1391 u92 92),Z5256,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2426,(R (R Z5784 u106 106) u117 117),Z2426,Z2426⟩,⟨Z3566,(R Z6875 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R (R Z7129 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4773 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,Z5405,Z1732,Z1732⟩,⟨(R u51 Z2842 51),Z6144,(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨Z268,Z4086,(R Z7372 u104 104),Z268⟩,⟨(R Z1070 u93 93),(R Z4888 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1937,(R Z5605 u102 102),Z1937,Z1937⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z6432 u104 104),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z452,Z4358,(R Z7626 u104 104),Z452⟩,⟨(R u84 Z1215 84),(R (R Z5017 u106 106) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2273 108),(R Z5718 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3390,(R Z6704 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4554 u106 106),(R Z7796 u116 116),Z632⟩,⟨Z1553,(R Z5274 u106 106),Z1553,Z1553⟩,⟨(R u108 Z2486 108),(R Z5827 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3617,(R Z6915 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7189,(R u1 Z42 1)⟩,⟨Z882,Z4797,Z882,Z882⟩,⟨(R u51 Z1782 51),(R Z5442 u127 127),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6224,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4216 u106 106),Z7454,(R u71 Z318 71)⟩,⟨Z1112,Z4939,Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5631 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),(R (R Z6496 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4440,Z7667,(R Z488 u106 106)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5054,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u46 Z2297 46),(R (R Z5737 u102 102) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3447,Z6786,Z3447,Z3447⟩⟩,⟨⟨Z681,(R (R Z4587 u106 106) u127 127),(R Z7832 u116 116),Z681⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5307 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5869 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3668,Z6945,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,Z7259,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z4834 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R Z5467 u106 106),Z1825,Z1825⟩,⟨(R u121 Z2950 121),(R Z6288 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4270 u102 102),Z7513,(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,(R Z5660 u102 102),Z2055,Z2055⟩,⟨Z3318,(R (R Z6560 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z522,Z4477,(R (R Z7735 u28 28) u92 92),Z522⟩,⟨(R Z1338 u92 92),Z5214,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5761 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5343,Z1646,Z1646⟩,⟨(R u51 Z2637 51),Z6002,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3719,(R (R Z6992 u28 28) u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7069,(R u1 Z14 1)⟩,⟨Z798,(R Z4741 u106 106),Z798,Z798⟩,⟨(R u65 Z1701 65),(R Z5374 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6092,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨Z189,Z4058,Z7342,Z189⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z4864 u106 106) u117 117),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5587 u102 102),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u57 (R u51 Z3020 51) 57),(R Z6384 u104 104),(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4327 u102 102),(R (R Z7596 u28 28) u92 92),(R u65 Z418 65)⟩,⟨Z1196,(R Z5003 u102 102),Z1196,Z1196⟩,⟨(R Z2210 u44 44),(R (R Z5704 u117 117) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,(R Z6648 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z581 108),(R Z4531 u102 102),(R (R Z7767 u28 28) u92 92),(R u108 Z581 108)⟩,⟨(R u29 Z1461 29),(R Z5260 u102 102),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2432,(R (R Z5788 u106 106) u127 127),Z2432,Z2432⟩,⟨Z3574,Z6888,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R (R Z7134 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),Z4782,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1738,(R (R Z5414 u117 117) u127 127),Z1738,Z1738⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6172,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z272,Z4098,(R (R Z7390 u104 104) u116 116),Z272⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4893 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5609 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6448,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4368 u127 127),Z7634,Z456⟩,⟨(R u84 Z1221 84),Z5021,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2277 108),(R Z5723 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3417,Z6722,Z3417,Z3417⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4562 u106 106),(R Z7806 u116 116),(R (R Z651 u79 79) u93 93)⟩,⟨(R u29 Z1557 29),Z5282,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2507,(R Z5839 u117 117),Z2507,Z2507⟩,⟨Z3633,Z6920,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7197 u104 104),(R u65 Z62 65)⟩,⟨(R Z886 u20 20),(R Z4802 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1796,(R (R Z5454 u102 102) u106 106),Z1796,Z1796⟩,⟨(R (R Z2925 u104 104) u116 116),Z6240,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4228,(R Z7472 u116 116),(R u71 Z325 71)⟩,⟨Z1119,Z4944,Z1119,Z1119⟩,⟨(R Z2024 u104 104),Z5640,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6516 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4453 u117 117),Z7677,(R Z492 u106 106)⟩,⟨(R u121 Z1276 121),Z5196,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R (R Z5742 u102 102) u127 127),Z2310,Z2310⟩,⟨Z3471,(R (R Z6808 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z690,Z4614,(R (R Z7846 u104 104) u116 116),Z690⟩,⟨Z1606,(R Z5312 u127 127),Z1606,Z1606⟩,⟨(R Z2607 u116 116),Z5956,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3690,(R (R Z6961 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u106 106),Z7266,(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z4839 u106 106),Z910,Z910⟩,⟨Z1834,Z5473,Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z6308,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u106 106),Z7532,(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z4980 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z5664 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z6572,Z3322,Z3322⟩⟩,⟨⟨(R Z541 u79 79),Z4488,(R (R Z7740 u28 28) u92 92),(R Z541 u79 79)⟩,⟨Z1358,(R Z5236 u102 102),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5766 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3522,Z6850,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z4686,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u92 92),(R Z5352 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u51 Z2671 51),(R Z6024 u116 116),(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3752,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7075,(R u1 Z18 1)⟩,⟨Z803,Z4745,Z803,Z803⟩,⟨Z1712,(R Z5379 u106 106),Z1712,Z1712⟩,⟨Z2828,Z6108,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4074,(R (R Z7355 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u29 Z1025 29),Z4868,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R Z1923 u117 117),Z5591,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3030 57),Z6404,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u106 106),Z7612,(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R (R Z5008 u102 102) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2219 108),(R (R Z5709 u102 102) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3376,Z6664,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z590 108),(R Z4541 u102 102),(R Z7774 u116 116),(R u108 Z590 108)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5265 u102 102),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5793,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3591,Z6894,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7143 u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z4787,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5432 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6188,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4116,(R Z7429 u104 104),(R Z296 u102 102)⟩,⟨Z1082,(R Z4903 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5614 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),Z6464,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z467,(R Z4425 u102 102),(R (R Z7643 u28 28) u92 92),Z467⟩,⟨(R u84 Z1226 84),(R Z5035 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2287 108),(R (R Z5728 u102 102) u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3427,Z6761,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z656 46),(R Z4568 u106 106),(R Z7817 u116 116),(R u46 Z656 46)⟩,⟨(R u29 Z1564 29),Z5292,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z5847 u117 117),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3644,Z6931,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3935 u106 106),Z7235,(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4810,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u115 115),(R Z5458 u102 102),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6254 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R (R Z7491 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1125,Z4949,Z1125,Z1125⟩,⟨Z2041,(R Z5651 u127 127),Z2041,Z2041⟩,⟨(R u126 Z3301 126),(R (R Z6536 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z499,(R Z4468 u127 127),(R (R Z7690 u28 28) u92 92),Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5202,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R Z5750 u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3489,Z6822,Z3489,Z3489⟩⟩,⟨⟨(R Z702 u110 110),(R Z4636 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5317 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z5976,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3696,Z6973,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4020,(R (R Z7285 u104 104) u116 116),(R Z162 u20 20)⟩,⟨(R u51 Z935 51),(R Z4848 u127 127),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨(R u108 Z1853 108),Z5482,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2958 121),Z6324,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4284,Z7572,(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5669 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3327,Z6592,Z3327,Z3327⟩⟩,⟨⟨Z546,Z4508,(R (R (R Z7746 u28 28) u92 92) u116 116),Z546⟩,⟨Z1378,Z5241,Z1378,Z1378⟩,⟨Z2404,(R Z5771 u106 106),Z2404,Z2404⟩,⟨Z3545,Z6856,Z3545,Z3545⟩⟩,⟨⟨Z774,(R Z4716 u117 117),Z774,Z774⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨Z2678,Z6040,Z2678,Z2678⟩,⟨Z3757,(R Z7004 u104 104),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R (R Z7043 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z781,(R Z4732 u127 127),Z781,Z781⟩,⟨(R u1 Z1677 1),(R Z5366 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6060,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z179 84),Z4038,Z7300,(R u84 Z179 84)⟩,⟨(R u84 Z997 84),(R (R Z4855 u102 102) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R Z5490 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6348,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4317,(R (R Z7588 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z4992 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2141 46),(R Z5686 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3339,(R Z6610 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4515 u102 102) u106 106),(R (R Z7753 u28 28) u92 92),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1388 u92 92),(R Z5248 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2420,(R Z5777 u106 106),Z2420,Z2420⟩,⟨Z3551,(R Z6867 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3828,(R (R Z7108 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R Z808 u79 79),Z4768,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1726,(R Z5393 u117 117),Z1726,Z1726⟩,⟨(R u51 Z2837 51),(R (R Z6130 u28 28) u92 92),(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4082 u106 106),Z7363,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u29 Z1038 29),Z4876,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1931,(R Z5601 u102 102),Z1931,Z1931⟩,⟨(R u121 Z3047 121),Z6422,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,Z4346,Z7622,Z440⟩,⟨(R u84 Z1209 84),(R Z5013 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2225 108),(R (R Z5715 u102 102) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3385,(R (R Z6682 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u29 Z615 29),(R Z4547 u102 102),Z7786,(R u29 Z615 29)⟩,⟨(R u126 Z1545 126),(R Z5270 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u46 Z2458 46),(R Z5822 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3614,Z6910,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R (R Z7178 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z864,Z4793,Z864,Z864⟩,⟨Z1765,(R Z5439 u117 117),Z1765,Z1765⟩,⟨Z2897,Z6208,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z314 7),(R Z4211 u102 102),(R (R Z7450 u28 28) u92 92),(R u7 Z314 7)⟩,⟨Z1105,(R Z4927 u106 106),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5624 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),(R Z6486 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z480,(R Z4432 u106 106),(R Z7658 u116 116),Z480⟩,⟨(R u57 Z1239 57),(R Z5046 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5734 u102 102) u117 117),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3443,(R Z6777 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z667 46),(R Z4583 u106 106),(R Z7826 u104 104),(R u46 Z667 46)⟩,⟨Z1572,(R Z5299 u117 117),Z1572,Z1572⟩,⟨Z2576,(R (R Z5859 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3661,Z6940,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R (R Z7254 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4830,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R Z5464 u106 106),Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4265,(R Z7510 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z4955 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5656 u102 102),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R (R Z6548 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z515,(R Z4474 u106 106),(R Z7732 u116 116),Z515⟩,⟨Z1331,Z5210,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5757 u106 106) u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,(R (R Z6841 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4652,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5340,Z1635,Z1635⟩,⟨(R u51 Z2632 51),(R (R Z5992 u28 28) u92 92),(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3713,(R (R Z6982 u28 28) u92 92),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,Z7059,(R u1 Z10 1)⟩,⟨Z795,Z4738,Z795,Z795⟩,⟨(R u65 Z1695 65),(R Z5371 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),Z6076,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z185,(R Z4048 u127 127),Z7323,Z185⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4859 u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1895,(R (R Z5505 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6364 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4322,(R (R (R Z7592 u28 28) u92 92) u104 104),(R u1 Z402 1)⟩,⟨Z1182,Z4999,Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5697 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3353,(R Z6636 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),(R Z4524 u102 102),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),(R u108 Z576 108)⟩,⟨(R Z1392 u92 92),(R Z5257 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2427,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2427,Z2427⟩,⟨Z3568,(R (R Z6876 u104 104) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R (R Z7130 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4774 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z5406,Z1734,Z1734⟩,⟨(R u51 Z2843 51),Z6148,(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨Z269,Z4088,(R Z7375 u116 116),Z269⟩,⟨(R Z1072 u117 117),(R Z4890 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1939 46),(R Z5606 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨Z453,Z4362,Z7631,Z453⟩,⟨Z1217,(R Z5018 u106 106),Z1217,Z1217⟩,⟨(R u108 Z2274 108),(R Z5719 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,Z6708,Z3412,Z3412⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4555 u106 106),(R Z7798 u104 104),(R (R Z646 u79 79) u93 93)⟩,⟨(R u29 Z1554 29),(R Z5275 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2487 108),(R Z5832 u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3619,Z6916,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R (R Z7192 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z883,(R Z4798 u127 127),Z883,Z883⟩,⟨Z1787,(R Z5443 u102 102),Z1787,Z1787⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6228 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4218,Z7455,(R u71 Z319 71)⟩,⟨Z1114,Z4940,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5635,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6500,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4443,(R Z7668 u104 104),(R Z489 u106 106)⟩,⟨(R u121 Z1265 121),(R Z5055 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2299 46),(R (R Z5739 u102 102) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3449,Z6790,Z3449,Z3449⟩⟩,⟨⟨Z683,Z4592,(R (R Z7835 u104 104) u116 116),Z683⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5309 u117 117) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5870 u117 117) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3670,(R (R Z6949 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u102 102),(R Z7260 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4835,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,(R (R Z5469 u106 106) u117 117),Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z6292,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4271 u102 102),(R Z7520 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z4963,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5661 u102 102),Z2083,Z2083⟩,⟨Z3319,(R (R (R Z6562 u28 28) u92 92) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z529,Z4478,(R (R (R Z7736 u28 28) u92 92) u104 104),Z529⟩,⟨Z1339,(R Z5218 u117 117),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5762 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,(R (R Z6847 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4672 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,Z5344,Z1652,Z1652⟩,⟨(R u51 Z2667 51),Z6008,(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3722,(R (R Z6993 u28 28) u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7070,(R u1 Z15 1)⟩,⟨Z799,Z4742,Z799,Z799⟩,⟨(R u65 Z1703 65),(R Z5375 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z6094 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z194,Z4059,Z7344,Z194⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z4865 u106 106),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5588 u106 106),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3021 57),Z6392,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4328 u102 102),Z7597,(R u65 Z421 65)⟩,⟨Z1197,(R Z5004 u102 102),Z1197,Z1197⟩,⟨(R Z2212 u44 44),Z5705,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,Z6650,Z3372,Z3372⟩⟩,⟨⟨Z583,(R Z4532 u102 102),(R (R (R Z7768 u28 28) u92 92) u116 116),Z583⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5261 u102 102),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2438,Z5789,Z2438,Z2438⟩,⟨Z3575,Z6889,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R (R (R Z7135 u28 28) u92 92) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4783 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5415,Z1741,Z1741⟩,⟨(R (R Z2874 u115 115) u117 117),Z6176,(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨Z290,Z4100,Z7396,Z290⟩,⟨Z1076,(R Z4899 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5610 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6452,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4422,Z7636,Z459⟩,⟨Z1223,Z5026,Z1223,Z1223⟩,⟨(R u108 Z2278 108),(R (R Z5724 u102 102) u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3422,(R (R Z6738 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4564 u106 106),(R Z7809 u104 104),Z652⟩,⟨Z1559,(R Z5288 u117 117),Z1559,Z1559⟩,⟨(R u57 (R u51 Z2509 51) 57),Z5840,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3635,(R (R Z6922 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7199,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4803 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1802,(R Z5455 u102 102),Z1802,Z1802⟩,⟨(R Z2926 u116 116),Z6244,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4239 u117 117),Z7478,(R u71 Z326 71)⟩,⟨Z1121,Z4945,Z1121,Z1121⟩,⟨Z2033,(R Z5642 u127 127),Z2033,Z2033⟩,⟨(R (R Z3234 u61 61) u64 64),Z6524,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4456 u117 117),(R Z7681 u104 104),Z493⟩,⟨(R u121 Z1277 121),(R Z5197 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R (R Z5747 u102 102) u117 117),Z2336,Z2336⟩,⟨Z3472,Z6809,Z3472,Z3472⟩⟩,⟨⟨Z692,Z4624,(R (R Z7848 u104 104) u116 116),Z692⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z5960,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3691,Z6964,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4011 u106 106),(R Z7267 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,Z4841,Z915,Z915⟩,⟨Z1837,Z5475,Z1837,Z1837⟩,⟨(R u121 Z2955 121),(R (R Z6310 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4276 u106 106),(R (R Z7568 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z4981 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z5665 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6576,Z3323,Z3323⟩⟩,⟨⟨Z543,Z4490,(R (R Z7741 u28 28) u92 92),Z543⟩,⟨(R Z1363 u28 28),(R Z5237 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2370 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3524,(R Z6851 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨Z1656,(R Z5353 u106 106),Z1656,Z1656⟩,⟨(R u51 Z2672 51),Z6028,(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3753,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7080 u116 116),(R u65 Z19 65)⟩,⟨Z804,(R Z4747 u117 117),Z804,Z804⟩,⟨Z1715,(R Z5380 u106 106),Z1715,Z1715⟩,⟨(R u51 Z2830 51),Z6112,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4076,(R (R Z7356 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z4869,Z1027,Z1027⟩,⟨Z1925,(R Z5597 u127 127),Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R Z7613 u104 104),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R Z5009 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2220 108),(R (R Z5710 u102 102) u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3378,(R Z6666 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z593 u92 92),(R Z4543 u102 102),(R Z7777 u104 104),(R Z593 u92 92)⟩,⟨(R u126 Z1539 126),(R Z5266 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5795 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3593,Z6901,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7172 u116 116),Z35⟩,⟨(R u65 Z849 65),(R Z4788 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R Z5433 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2878,Z6192,Z2878,Z2878⟩⟩,⟨⟨(R Z297 u102 102),Z4194,(R (R Z7444 u28 28) u92 92),(R Z297 u102 102)⟩,⟨Z1088,Z4921,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5615 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),Z6468,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z469,(R Z4426 u102 102),(R (R Z7645 u28 28) u92 92),Z469⟩,⟨(R u84 Z1227 84),Z5036,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2288 108),(R Z5729 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3428,Z6766,Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R Z4575 u106 106) u117 117),(R Z7821 u116 116),Z657⟩,⟨(R u29 Z1565 29),(R Z5294 u117 117),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u121 Z2541 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z6934,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R (R Z7248 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R Z4812 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u115 115),(R (R Z5460 u102 102) u117 117),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z6256 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4248,Z7492,(R (R u71 Z333 71) u79 79)⟩,⟨Z1126,Z4950,Z1126,Z1126⟩,⟨Z2042,(R Z5652 u127 127),Z2042,Z2042⟩,⟨(R u126 Z3302 126),(R (R Z6538 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z500,(R Z4469 u102 102),(R (R (R Z7695 u28 28) u92 92) u116 116),Z500⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5205,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),(R (R Z5751 u102 102) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3491,Z6823,Z3491,Z3491⟩⟩,⟨⟨(R Z703 u110 110),Z4640,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5318,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u51 Z2619 51),Z5980,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3703,Z6975,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z163,Z4022,Z7294,Z163⟩,⟨(R Z938 u20 20),(R (R Z4849 u102 102) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1859 108),(R Z5484 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2959 121),Z6328,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4304,Z7577,(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z4987 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z5670 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,(R Z6596 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z547,(R Z4510 u127 127),(R (R Z7748 u28 28) u92 92),Z547⟩,⟨Z1379,(R Z5243 u117 117),Z1379,Z1379⟩,⟨Z2405,(R Z5772 u106 106),Z2405,Z2405⟩,⟨Z3546,Z6857,Z3546,Z3546⟩⟩,⟨⟨Z775,(R (R Z4720 u117 117) u127 127),Z775,Z775⟩,⟨(R u1 Z1663 1),(R Z5362 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6044,Z2680,Z2680⟩,⟨Z3763,(R Z7020 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,Z7055,(R u1 Z5 1)⟩,⟨Z782,Z4734,Z782,Z782⟩,⟨(R u65 Z1689 65),(R Z5367 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6062 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z181 84),Z4042,(R Z7302 u104 104),(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R Z4856 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,Z5491,Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6352,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4318,(R (R Z7589 u28 28) u92 92),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),Z4993,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2143 46),(R Z5694 u117 117),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3341,(R Z6622 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4516 u102 102) u106 106),(R (R (R Z7754 u28 28) u92 92) u104 104),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1389 u92 92),Z5250,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,(R (R Z5778 u106 106) u127 127),Z2423,Z2423⟩,⟨Z3563,(R Z6869 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3829,(R (R Z7118 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R Z809 u79 79),Z4769,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1729,Z5394,Z1729,Z1729⟩,⟨(R u51 Z2838 51),(R (R Z6132 u28 28) u92 92),(R u51 Z2838 51),(R u51 Z2838 51)⟩⟩,⟨⟨Z247,(R Z4083 u106 106),Z7367,Z247⟩,⟨(R u29 Z1041 29),Z4881,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u46 Z1933 46),(R Z5602 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3048 121),Z6424,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z443,Z4348,(R Z7624 u104 104),Z443⟩,⟨Z1212,(R Z5014 u106 106),Z1212,Z1212⟩,⟨Z2233,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2233,Z2233⟩,⟨Z3386,(R (R Z6684 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u29 Z618 29),(R Z4548 u102 102),(R (R Z7789 u104 104) u116 116),(R u29 Z618 29)⟩,⟨(R u126 Z1546 126),(R Z5271 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z5824 u117 117),Z2463,Z2463⟩,⟨Z3615,Z6911,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7179,(R u1 Z40 1)⟩,⟨Z871,(R Z4795 u117 117),Z871,Z871⟩,⟨(R u51 Z1773 51),Z5440,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6212,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4212 u102 102),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u7 Z315 7)⟩,⟨Z1106,Z4929,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),(R Z6488 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z483,Z4434,Z7659,Z483⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5051 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5735 u102 102),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3445,Z6780,Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z4584 u106 106),(R Z7830 u116 116),Z679⟩,⟨Z1584,Z5301,Z1584,Z1584⟩,⟨(R (R Z2581 u54 54) u58 58),Z5860,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,(R Z6941 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3990,(R (R (R Z7255 u28 28) u92 92) u116 116),Z88⟩,⟨(R u84 Z903 84),Z4831,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R Z5465 u106 106),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6276 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4266,Z7511,(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z4956 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z5657 u102 102),Z2053,Z2053⟩,⟨(R Z3315 u127 127),(R (R (R Z6550 u28 28) u92 92) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z517,(R Z4475 u106 106),(R (R Z7733 u28 28) u92 92),Z517⟩,⟨(R Z1336 u92 92),(R Z5211 u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5758 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3503,(R (R (R Z6843 u28 28) u92 92) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R Z4660 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5341 u102 102),Z1640,Z1640⟩,⟨(R u51 Z2634 51),Z5996,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3716,Z6983,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,Z7061,(R u1 Z11 1)⟩,⟨Z796,Z4739,Z796,Z796⟩,⟨(R u65 Z1698 65),(R (R Z5372 u102 102) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),Z6080,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u84 Z186 84),Z4056,Z7325,(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4860 u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1897,(R Z5507 u127 127),Z1897,Z1897⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),Z4324,(R (R Z7594 u28 28) u92 92),(R u1 Z405 1)⟩,⟨Z1184,(R Z5001 u127 127),Z1184,Z1184⟩,⟨Z2189,(R Z5702 u117 117),Z2189,Z2189⟩,⟨Z3355,Z6644,Z3355,Z3355⟩⟩,⟨⟨Z577,(R Z4526 u102 102),(R (R (R Z7762 u28 28) u92 92) u104 104),Z577⟩,⟨Z1393,(R (R Z5258 u102 102) u106 106),Z1393,Z1393⟩,⟨Z2428,(R Z5786 u106 106),Z2428,Z2428⟩,⟨Z3570,(R Z6881 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R (R Z7131 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u1 Z819 1),Z4778,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1735,(R Z5407 u127 127),Z1735,Z1735⟩,⟨Z2849,(R Z6152 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z270,Z4092,Z7382,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),Z4891,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1947 u54 54),(R (R Z5607 u102 102) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6444 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z454,Z4364,(R Z7632 u116 116),Z454⟩,⟨(R u84 Z1219 84),(R Z5019 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2275 108),(R (R Z5721 u102 102) u117 117),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3413,(R Z6710 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4556 u106 106),(R Z7801 u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R u29 Z1555 29),(R (R Z5276 u106 106) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2499 108),(R (R Z5834 u117 117) u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3620,Z6917,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7193,(R u1 Z44 1)⟩,⟨Z884,Z4800,Z884,Z884⟩,⟨Z1792,(R Z5444 u106 106),Z1792,Z1792⟩,⟨Z2908,Z6232,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z321 71),Z4221,(R Z7456 u104 104),(R u71 Z321 71)⟩,⟨Z1116,(R Z4941 u102 102),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5637 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z6508,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u106 106),Z4444,(R Z7671 u116 116),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R Z5056 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2302 46),(R Z5740 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3469,(R Z6791 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z684,Z4594,Z7841,Z684⟩,⟨(R (R Z1604 u79 79) u127 127),Z5310,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2592,(R (R Z5871 u117 117) u127 127),Z2592,Z2592⟩,⟨Z3672,Z6950,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4007 u102 102),Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R Z4837 u127 127),Z908,Z908⟩,⟨Z1830,(R Z5470 u106 106),Z1830,Z1830⟩,⟨(R u121 Z2952 121),Z6300,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4272 u102 102),(R (R Z7522 u28 28) u92 92),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4965 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z5662 u102 102) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R (R Z6566 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z535,Z4482,(R (R Z7738 u28 28) u92 92),Z535⟩,⟨(R Z1340 u92 92),(R Z5221 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5764 u106 106) u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3519,Z6848,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4682,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1653 u92 92),Z5345,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u51 Z2668 51),(R Z6010 u104 104),(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3742,(R (R Z6994 u28 28) u92 92),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R (R Z7072 u28 28) u92 92),(R u1 Z16 1)⟩,⟨Z800,Z4743,Z800,Z800⟩,⟨(R u65 Z1704 65),(R Z5376 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u51 Z2826 51),Z6100,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,Z7352,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z4866 u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5589,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6394 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u106 106),Z7602,(R u65 Z422 65)⟩,⟨Z1198,(R Z5005 u102 102),Z1198,Z1198⟩,⟨(R Z2213 u44 44),(R Z5706 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,Z6652,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4539 u102 102) u117 117),Z7769,(R u108 Z585 108)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5262 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2449 u79 79),Z5790,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3579,(R (R Z6891 u28 28) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R (R Z7136 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4784,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z5416 u127 127),Z1754,Z1754⟩,⟨(R (R Z2875 u117 117) u127 127),Z6180,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4108 u117 117),(R (R Z7413 u28 28) u92 92),Z294⟩,⟨Z1077,(R (R Z4900 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5611 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6456 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z461,Z4423,(R Z7641 u116 116),Z461⟩,⟨Z1224,Z5029,Z1224,Z1224⟩,⟨(R u108 Z2285 108),(R Z5725 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3424,(R (R Z6754 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z4566 u106 106),(R (R Z7810 u104 104) u116 116),Z653⟩,⟨Z1560,Z5289,Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z6923,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R (R Z7217 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z4804,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1813,(R Z5456 u102 102),Z1813,Z1813⟩,⟨(R (R Z2927 u104 104) u116 116),Z6248,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),(R Z7482 u104 104),(R u71 Z328 71)⟩,⟨Z1123,Z4946,Z1123,Z1123⟩,⟨Z2036,(R Z5647 u117 117),Z2036,Z2036⟩,⟨(R (R Z3235 u61 61) u64 64),Z6532,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z496,Z4460,(R Z7687 u116 116),Z496⟩,⟨(R Z1282 u93 93),(R Z5198 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2342 u110 110),(R (R Z5748 u102 102) u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3475,(R (R Z6819 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R Z700 u110 110),Z4625,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5315,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2610 u116 116),Z5964,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3692,Z6970,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4012 u106 106),(R Z7276 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4843,Z917,Z917⟩,⟨(R u108 Z1846 108),Z5479,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2956 121),(R (R Z6312 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4278,Z7570,(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z4982,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z5666 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R Z544 u79 79),Z4502,(R (R Z7742 u28 28) u92 92),(R Z544 u79 79)⟩,⟨(R Z1364 u28 28),Z5238,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z5768 u106 106),Z2401,Z2401⟩,⟨Z3527,(R Z6854 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z764,(R Z4692 u127 127),Z764,Z764⟩,⟨(R Z1657 u92 92),Z5356,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u51 Z2674 51),Z6032,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3754,(R (R Z7000 u28 28) u92 92),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R (R Z7085 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R Z805 u79 79),Z4748,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1720,(R (R Z5381 u106 106) u127 127),Z1720,Z1720⟩,⟨(R u51 Z2832 51),Z6120,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4079 u102 102),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1030,Z4870,Z1030,Z1030⟩,⟨(R u46 Z1926 46),(R (R Z5598 u102 102) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 (R u51 Z3032 51) 57),(R (R Z6410 u28 28) u92 92),(R u57 (R u51 Z3032 51) 57),(R u57 (R u51 Z3032 51) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R Z7616 u116 116),(R u65 Z430 65)⟩,⟨Z1206,(R Z5010 u102 102),Z1206,Z1206⟩,⟨(R u108 Z2221 108),(R (R Z5711 u102 102) u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3380,(R Z6668 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4544 u102 102),Z7779,Z599⟩,⟨(R u126 Z1541 126),(R (R Z5267 u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5815 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3594,Z6902,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7173,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4789 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5434,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2884,(R (R Z6194 u28 28) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R Z298 u102 102),Z4196,(R (R Z7446 u28 28) u92 92),(R Z298 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4922,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5616 u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3199 126),Z6472,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z472,(R Z4429 u106 106),(R (R (R Z7647 u28 28) u92 92) u104 104),Z472⟩,⟨Z1228,(R Z5038 u117 117),Z1228,Z1228⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5730 u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3430,Z6770,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z659 46),(R Z4578 u106 106),Z7822,(R u46 Z659 46)⟩,⟨(R u29 Z1566 29),Z5295,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2542 121),(R Z5851 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z6936 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R (R Z7250 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z897,(R Z4827 u102 102),Z897,Z897⟩,⟨(R Z1817 u115 115),(R Z5461 u102 102),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2939 57),Z6260,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4249 u127 127),(R (R Z7502 u28 28) u92 92),Z334⟩,⟨Z1127,(R Z4951 u127 127),Z1127,Z1127⟩,⟨Z2044,(R (R Z5653 u102 102) u106 106),Z2044,Z2044⟩,⟨(R u126 Z3303 126),(R (R Z6542 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z503,(R Z4470 u102 102),Z7702,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2347,(R (R Z5752 u102 102) u127 127),Z2347,Z2347⟩,⟨Z3493,Z6828,Z3493,Z3493⟩⟩,⟨⟨(R Z704 u110 110),Z4644,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5321,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u51 Z2620 51),Z5984,(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3706,Z6976,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4024,Z7295,(R Z164 u20 20)⟩,⟨(R u84 Z945 84),(R Z4850 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5485,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),(R Z6332 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4306,(R (R Z7578 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z4989,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R (R Z5671 u106 106) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,Z6598,Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z4512 u127 127),(R (R (R Z7749 u28 28) u92 92) u104 104),Z548⟩,⟨Z1384,Z5244,Z1384,Z1384⟩,⟨Z2407,(R (R Z5773 u106 106) u127 127),Z2407,Z2407⟩,⟨Z3547,Z6860,Z3547,Z3547⟩⟩,⟨⟨Z777,Z4722,Z777,Z777⟩,⟨(R u1 Z1666 1),(R (R Z5363 u102 102) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2683,Z6048,Z2683,Z2683⟩,⟨Z3775,Z7021,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,Z7056,(R u1 Z6 1)⟩,⟨Z783,Z4735,Z783,Z783⟩,⟨(R u65 Z1692 65),(R (R Z5369 u102 102) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6064 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z183 84),Z4044,(R Z7305 u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z4857 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R Z5498 u127 127),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4319,(R (R Z7590 u28 28) u92 92),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),Z4994,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z5695,Z2145,Z2145⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4518 u102 102),(R (R Z7758 u28 28) u92 92),Z573⟩,⟨(R Z1390 u92 92),Z5251,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2425,(R (R Z5783 u106 106) u117 117),Z2425,Z2425⟩,⟨Z3564,(R Z6872 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R (R Z7128 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z811,Z4771,Z811,Z811⟩,⟨Z1730,Z5395,Z1730,Z1730⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨Z267,(R Z4084 u106 106),Z7369,Z267⟩,⟨Z1046,(R Z4882 u127 127),Z1046,Z1046⟩,⟨(R u46 Z1935 46),(R (R Z5604 u102 102) u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3060 121),Z6428,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z450,(R Z4356 u117 117),(R (R Z7625 u104 104) u116 116),Z450⟩,⟨(R u84 Z1213 84),(R Z5015 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2241,(R Z5717 u102 102),Z2241,Z2241⟩,⟨Z3388,(R Z6688 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4553 u106 106),Z7795,Z621⟩,⟨(R Z1547 u93 93),(R (R Z5273 u106 106) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2469 46),Z5825,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3616,(R Z6912 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7185,(R u1 Z41 1)⟩,⟨Z873,Z4796,Z873,Z873⟩,⟨(R u51 Z1779 51),Z5441,(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6216 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4215 u106 106),(R (R Z7452 u28 28) u92 92),(R u7 Z317 7)⟩,⟨Z1108,Z4937,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5628 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),Z6492,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z487,Z4436,Z7660,Z487⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5053 u117 117) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2295,(R Z5736 u102 102),Z2295,Z2295⟩,⟨Z3446,(R (R Z6783 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z4586 u106 106) u127 127),Z7831,Z680⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5302 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5861 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R Z6944 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R (R Z7256 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4832,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1824,(R Z5466 u106 106),Z1824,Z1824⟩,⟨(R u121 Z2949 121),Z6284,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4268,(R (R Z7512 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z4958,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,(R (R Z5659 u102 102) u117 117),Z2054,Z2054⟩,⟨Z3317,(R (R (R Z6552 u28 28) u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z519,(R Z4476 u106 106),(R (R Z7734 u28 28) u92 92),Z519⟩,⟨(R Z1337 u92 92),(R Z5212 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5759 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3505,(R (R Z6845 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4664,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5342 u106 106),Z1642,Z1642⟩,⟨(R u51 Z2635 51),Z5998,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3718,(R Z6990 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z7067,(R u1 Z12 1)⟩,⟨Z797,(R Z4740 u102 102),Z797,Z797⟩,⟨(R u65 Z1700 65),(R Z5373 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),(R Z6084 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z187 84),Z4057,Z7331,(R u84 Z187 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4862 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,(R Z5508 u127 127),Z1908,Z1908⟩,⟨(R u57 Z3019 57),Z6380,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4326 u102 102),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u65 Z415 65)⟩,⟨Z1191,(R (R Z5002 u102 102) u106 106),Z1191,Z1191⟩,⟨Z2207,(R Z5703 u117 117),Z2207,Z2207⟩,⟨Z3357,(R Z6646 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z579 108),(R Z4528 u102 102),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u108 Z579 108)⟩,⟨(R u29 Z1458 29),(R Z5259 u102 102),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2429,(R (R Z5787 u106 106) u127 127),Z2429,Z2429⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R (R (R Z7132 u28 28) u92 92) u104 104),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4780 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,(R Z5412 u117 117),Z1736,Z1736⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),Z6168,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z271,Z4096,Z7387,Z271⟩,⟨(R (R Z1074 u93 93) u117 117),Z4892,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R Z5608 u106 106),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6446,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z455,(R Z4366 u127 127),(R (R Z7633 u28 28) u92 92),Z455⟩,⟨(R u84 Z1220 84),(R (R Z5020 u106 106) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2276 108),(R Z5722 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3415,(R Z6712 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z650 u93 93),(R Z4560 u106 106),(R Z7803 u104 104),(R Z650 u93 93)⟩,⟨(R u29 Z1556 29),Z5277,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5836 u127 127),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3632,Z6919,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7196,(R u1 Z45 1)⟩,⟨(R Z885 u20 20),Z4801,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1793,(R Z5453 u127 127),Z1793,Z1793⟩,⟨Z2913,Z6236,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R Z7459 u116 116),(R u71 Z322 71)⟩,⟨Z1118,(R Z4942 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5639 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6512,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),Z4448,Z7672,(R Z491 u106 106)⟩,⟨(R u121 Z1271 121),Z5195,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2304 46),(R Z5741 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3470,Z6806,Z3470,Z3470⟩⟩,⟨⟨Z689,Z4596,(R Z7842 u116 116),Z689⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5311 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2596,(R Z5872 u127 127),Z2596,Z2596⟩,⟨Z3689,(R Z6957 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4008 u102 102),(R Z7263 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4838 u102 102),Z909,Z909⟩,⟨Z1831,(R (R Z5472 u106 106) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2953 121),Z6304,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u106 106),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z4979,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5663 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R (R Z6568 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z540 u79 79),Z4486,(R (R (R Z7739 u28 28) u92 92) u116 116),(R Z540 u79 79)⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5765 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3521,Z6849,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z4684,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u92 92),Z5349,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u51 Z2669 51),(R Z6012 u104 104),(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3750,(R (R Z6995 u28 28) u92 92),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z7073,(R u1 Z17 1)⟩,⟨Z801,Z4744,Z801,Z801⟩,⟨Z1706,(R (R Z5378 u106 106) u117 117),Z1706,Z1706⟩,⟨Z2827,Z6104,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R (R Z7353 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z4867 u106 106) u127 127),Z1023,Z1023⟩,⟨(R (R Z1922 u102 102) u117 117),Z5590,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 (R u51 Z3029 51) 57),Z6400,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u106 106),(R Z7610 u116 116),(R u65 Z424 65)⟩,⟨Z1202,(R Z5006 u102 102),Z1202,Z1202⟩,⟨(R u108 Z2216 108),(R (R Z5708 u102 102) u106 106),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3375,(R Z6656 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4540 u102 102) u117 117),(R Z7771 u104 104),(R u108 Z587 108)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5264 u102 102) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5792 u117 117),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7138,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4786,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5431,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6184,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4114,(R Z7418 u104 104),(R Z295 u102 102)⟩,⟨Z1079,Z4901,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6460,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z462,Z4424,Z7642,Z462⟩,⟨(R u84 Z1225 84),Z5034,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2286 108),(R Z5726 u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3425,Z6755,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4567 u106 106),(R Z7815 u116 116),Z654⟩,⟨Z1563,(R Z5291 u127 127),Z1563,Z1563⟩,⟨(R u57 Z2515 57),(R Z5842 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,Z6925,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R (R Z7228 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z4807,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u115 115),(R Z5457 u102 102),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2928 u104 104),Z6252,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z329 71),Z4244,(R Z7488 u116 116),(R u71 Z329 71)⟩,⟨Z1124,(R Z4948 u117 117),Z1124,Z1124⟩,⟨Z2038,(R (R Z5649 u117 117) u127 127),Z2038,Z2038⟩,⟨(R Z3237 u61 61),(R (R Z6534 u28 28) u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z497,Z4464,(R (R Z7688 u28 28) u92 92),Z497⟩,⟨Z1288,Z5200,Z1288,Z1288⟩,⟨(R Z2344 u110 110),(R (R (R Z5749 u102 102) u117 117) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3488,Z6820,Z3488,Z3488⟩⟩,⟨⟨(R Z701 u110 110),Z4628,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5316 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z5968,Z2611,Z2611⟩,⟨Z3694,(R (R Z6972 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,Z4014,(R Z7278 u104 104),Z141⟩,⟨(R u51 Z932 51),Z4846,(R u51 Z932 51),(R u51 Z932 51)⟩,⟨Z1848,(R Z5480 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z6316,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4280,Z7571,(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z4983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2105,(R (R Z5668 u106 106) u117 117),Z2105,Z2105⟩,⟨Z3326,(R Z6584 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z545 u79 79),Z4506,(R (R (R Z7743 u28 28) u92 92) u104 104),(R Z545 u79 79)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R (R Z5770 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3534,Z6855,Z3534,Z3534⟩⟩,⟨⟨Z770,(R Z4712 u117 117),Z770,Z770⟩,⟨(R Z1658 u92 92),Z5357,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2677,Z6036,Z2677,Z2677⟩,⟨Z3756,Z7002,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R (R Z7097 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R Z806 u79 79),Z4749,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1723,Z5390,Z1723,Z1723⟩,⟨Z2834,Z6124,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4080 u102 102),(R (R Z7359 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u29 Z1032 29),Z4874,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1928,(R Z5599 u102 102),Z1928,Z1928⟩,⟨(R u57 (R u51 Z3033 51) 57),(R (R Z6412 u28 28) u92 92),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4342,Z7617,(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R (R Z5011 u102 102) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2222 108),(R (R (R Z5713 u102 102) u106 106) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3382,Z6672,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z602 29),(R Z4545 u102 102),(R Z7780 u116 116),(R u29 Z602 29)⟩,⟨(R u126 Z1542 126),(R Z5268 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z5819 u117 117),Z2454,Z2454⟩,⟨Z3596,Z6908,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7175,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4790,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5435,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2885,(R (R Z6196 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),Z4204,(R (R Z7447 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4925,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5619,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),(R Z6476 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z477,(R Z4430 u106 106),(R (R (R Z7650 u28 28) u92 92) u116 116),Z477⟩,⟨Z1232,Z5040,Z1232,Z1232⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z5731 u102 102) u127 127),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3437,Z6771,Z3437,Z3437⟩⟩,⟨⟨Z663,(R Z4579 u106 106),(R Z7824 u104 104),Z663⟩,⟨(R u29 Z1568 29),Z5296,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z5857 u117 117),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3649,Z6937,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R (R Z7251 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z899,(R Z4828 u106 106),Z899,Z899⟩,⟨Z1818,(R Z5462 u102 102),Z1818,Z1818⟩,⟨(R u57 Z2941 57),Z6264,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4252 u127 127),Z7503,(R u7 Z335 7)⟩,⟨Z1128,Z4953,Z1128,Z1128⟩,⟨Z2047,(R Z5654 u102 102),Z2047,Z2047⟩,⟨(R u126 Z3304 126),(R (R Z6544 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z512,(R Z4471 u102 102),(R Z7716 u116 116),Z512⟩,⟨Z1319,(R Z5207 u127 127),Z1319,Z1319⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5753 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3495,(R (R Z6839 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R Z4646 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u51 Z2623 51),Z5988,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3707,(R Z6980 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4025,(R (R Z7297 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R u84 Z948 84),(R Z4851 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5487 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6340,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4308,Z7581,Z387⟩,⟨(R u71 Z1167 71),(R Z4990 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5679 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z6600,Z3335,Z3335⟩⟩,⟨⟨Z551,(R (R Z4513 u102 102) u106 106),(R (R Z7751 u28 28) u92 92),Z551⟩,⟨Z1385,(R Z5246 u127 127),Z1385,Z1385⟩,⟨Z2413,(R (R Z5775 u106 106) u117 117),Z2413,Z2413⟩,⟨Z3548,(R Z6861 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z779,Z4724,Z779,Z779⟩,⟨(R u1 Z1668 1),(R Z5364 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2692 u20 20),Z6052,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3776,Z7037,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37843 ok37843)
