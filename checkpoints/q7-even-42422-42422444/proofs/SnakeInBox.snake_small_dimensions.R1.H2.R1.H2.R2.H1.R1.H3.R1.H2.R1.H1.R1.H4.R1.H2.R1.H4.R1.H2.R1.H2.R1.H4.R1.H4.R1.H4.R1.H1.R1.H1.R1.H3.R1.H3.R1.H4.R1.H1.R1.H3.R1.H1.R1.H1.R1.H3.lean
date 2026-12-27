import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20204 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9150666019036560490540) (lf 1138821) (lf 1138821)) (node (lf 846777897163571364) (lf 1008916276150272072) (lf 846777897163571364) (lf 846777897163571364)) (lf 1630363545429098570) (lf 131950724382826)) (node (node (lf 29139004497941) (lf 1116991672091082804) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356162593) (lf 117656200757334) (lf 35738356162593) (lf 35738356162593)) (lf 2040055) (lf 1008889885857890328)) (node (node (lf 53330676293657) (lf 1116992771602710582) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893198023) (lf 137999850618906) (lf 13893198023) (lf 13893198023)) (lf 3440961) (lf 7896071240443822080028)) (node (node (lf 26941055131661) (lf 900825485704495168) (lf 26941055131661) (lf 26941055131661)) (node (lf 1567305452923486236) (lf 101166210973708) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 85771235967004) (lf 819749694074175532))) (node (node (node (lf 11074117765) (lf 1008905279020417076) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322647) (lf 1035945568885194828) (lf 135802505322647) (lf 135802505322647)) (lf 131407076245678) (lf 8264916047727113371672)) (node (node (lf 100615985504407) (lf 864791191127326774) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624713411) (lf 126452293746778) (lf 13624713411) (lf 13624713411)) (lf 17249018049) (lf 6715389547731715719196)) (node (node (lf 11611185315) (lf 1026930672914726970) (lf 11611185315) (lf 11611185315)) (node (lf 1008921229322158224) (lf 1130514568956166192) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3408225) (lf 85767947386908)) (node (node (lf 12819243183) (lf 9150548936441364922432) (lf 12819243183) (lf 12819243183)) (node (lf 6510223393) (lf 101166211039252) (lf 6510223393) (lf 6510223393)) (lf 12080627764) (lf 7379562415175108132908))) (node (node (node (lf 95118293049477) (lf 8265042163909842763828) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953526453) (lf 1117015860944044108) (lf 12953526453) (lf 12953526453)) (lf 2056439) (lf 819738703521300504)) (node (node (lf 10268876937) (lf 1008906378532192310) (lf 10268876937) (lf 10268876937)) (node (lf 127008023044291) (lf 1117015861346893920) (lf 127008023044291) (lf 127008023044291)) (lf 3244315) (lf 810733700873879580)) (node (node (lf 12282290339) (lf 1026938369496236090) (lf 12282290339) (lf 12282290339)) (node (lf 188024407965783) (lf 101165405634586) (lf 188024407965783) (lf 188024407965783)) (lf 3408241) (lf 1035913683048022044)) (node (node (lf 132504104607919) (lf 9150611986836148224064) (lf 132504104607919) (lf 132504104607919)) (node (lf 195719848542276) (lf 7231979445490303877146) (lf 195719848542276) (lf 195719848542276)) (lf 105562445267008) (lf 900814490588217388))) (node (node (node (lf 9731940489) (lf 8486466143189543338036) (lf 9731940489) (lf 9731940489)) (node (lf 12685058205) (lf 1026938369496268886) (lf 12685058205) (lf 12685058205)) (lf 8523800679) (lf 8486403077401597247512)) (node (node (lf 18143888187405) (lf 100064014581814) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646729) (lf 137999045165082) (lf 1646729) (lf 1646729)) (lf 3424565) (lf 8855256896282189807644)) (node (node (lf 1515685) (lf 1117018059967332410) (lf 1515685) (lf 1515685)) (node (lf 2040009) (lf 122059079352414) (lf 2040009) (lf 2040009)) (lf 3416479) (lf 1035913683316555804)) (node (node (lf 12282388643) (lf 8486466154184659615816) (lf 12282388643) (lf 12282388643)) (node (lf 16040911015) (lf 1071957877793341482) (lf 16040911015) (lf 16040911015)) (lf 131950724382796) (lf 1026915279752085548)))) (node (node (node (node (lf 1204363) (lf 7379517383576880857140) (lf 1204363) (lf 1204363)) (node (lf 846777897163456660) (lf 1035937872572366920) (lf 846777897163456660) (lf 846777897163456660)) (lf 16175177901) (lf 7379400274593406222360)) (node (node (lf 10537312403) (lf 1008906378532044854) (lf 10537312403) (lf 10537312403)) (node (lf 106115691421881) (lf 1035951066443415642) (lf 106115691421881) (lf 106115691421881)) (lf 2056381) (lf 83571340165144)) (node (node (lf 11476967587) (lf 105559156588602) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 138002265882656) (lf 16040714439) (lf 16040714439)) (lf 3457353) (lf 8486367050803601473564)) (node (node (lf 97318390292621) (lf 963875879145537600) (lf 97318390292621) (lf 97318390292621)) (node (lf 69825498701911) (lf 936849886958714892) (lf 69825498701911) (lf 69825498701911)) (lf 98967589650476) (lf 8264961094718503436332))) (node (node (node (lf 13221798021) (lf 98964502691892) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 117656200593484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 202317723713584) (lf 810731500911099928)) (node (node (lf 819742003801809042) (lf 900819986133090358) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14161600707) (lf 1117024657037197402) (lf 14161600707) (lf 14161600707)) (lf 1157561459784024256) (lf 7895981168451274506268)) (node (node (lf 125906229436579) (lf 1117002666804314170) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107619411) (lf 138003608961118) (lf 6107619411) (lf 6107619411)) (lf 3424613) (lf 85769021128732)) (node (node (lf 16040452267) (lf 1035933474257322048) (lf 16040452267) (lf 16040452267)) (node (lf 1859683) (lf 792727002972291114) (lf 1859683) (lf 1859683)) (lf 125356540198966) (lf 8412580083304722071596))) (node (node (node (lf 774704907278172292) (lf 900818889976905780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711622837) (lf 1117018059967332428) (lf 16711622837) (lf 16711622837)) (lf 2056419) (lf 1008889885857628184)) (node (node (lf 50031738724379) (lf 1080963973643862070) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035945575865450695) (lf 125352782151780) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 3277089) (lf 8855247889082935050268)) (node (node (lf 12416508069) (lf 125351037190202) (lf 12416508069) (lf 12416508069)) (node (lf 14430036119) (lf 13288915080) (lf 14430036119) (lf 14430036119)) (lf 3359091) (lf 85770363420700)) (node (node (lf 12953460881) (lf 1080969471202246720) (lf 12953460881) (lf 12953460881)) (node (lf 15369789637) (lf 1071978764487606304) (lf 15369789637) (lf 15369789637)) (lf 117661166649416) (lf 94564040409132))) (node (node (node (lf 14026940553) (lf 98963160776756) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 8412724221582542372950) (lf 69823350956091) (lf 69823350956091)) (lf 7986798647) (lf 900803496814116888)) (node (node (lf 103364630364300) (lf 8855446061760190873654) (lf 103364630364300) (lf 103364630364300)) (node (lf 13826089098) (lf 138000521560112) (lf 13826089098) (lf 13826089098)) (lf 3408183) (lf 900805692213379100)) (node (node (lf 1515657) (lf 1117019159478976570) (lf 1515657) (lf 1515657)) (node (lf 1117015867253129368) (lf 891794099475218444) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3441023) (lf 85770363551772)) (node (node (lf 29140480991253) (lf 1008916274136957000) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 936853188446388286) (lf 1892581) (lf 1892581)) (lf 15033172058) (lf 8412724198492798189612)))) (node (node (node (node (lf 1597587) (lf 8412535051706494795828) (lf 1597587) (lf 1597587)) (node (lf 170432221601842) (lf 1117002666804592712) (lf 170432221601842) (lf 170432221601842)) (lf 62129856929895) (lf 8264843990133075312664)) (node (node (lf 99516071190661) (lf 1080963973643714614) (lf 99516071190661) (lf 99516071190661)) (node (lf 141300197744817) (lf 123153758814298) (lf 141300197744817) (lf 141300197744817)) (lf 140754267504828) (lf 8855446045267516456984)) (node (node (lf 12013854883) (lf 105560230330426) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 138000119152682) (lf 62127843418185) (lf 62127843418185)) (lf 3211601) (lf 900805692481929244)) (node (node (lf 6936768500368374268044) (lf 1035933474257207360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008928926440472734) (lf 6272586620770541846548) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 123156845821996) (lf 864785690750566444))) (node (node (node (lf 1269899) (lf 864790090541957172) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 7114276940) (lf 106115288719541) (lf 106115288719541)) (lf 16175177937) (lf 819738698957897752)) (node (node (lf 963870386419851410) (lf 8412616117599299239990) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (lf 3514795) (lf 8855211860285916020764)) (node (node (lf 12148056197) (lf 123151745384506) (lf 12148056197) (lf 12148056197)) (node (lf 14430134467) (lf 1130534361910591562) (lf 14430134467) (lf 14430134467)) (lf 3359079) (lf 963856088204754972)) (node (node (lf 1450033) (lf 105561572720704) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 114361558548560) (lf 15504023779) (lf 15504023779)) (lf 9328869434) (lf 9150449846254446313516))) (node (node (node (lf 1695889) (lf 1026919677798481972) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 1117019159478976588) (lf 34638576050203) (lf 34638576050203)) (lf 1859763) (lf 7379562404179991855128)) (node (node (lf 85772310036618) (lf 8486466144289054965814) (lf 85772310036618) (lf 85772310036618)) (node (lf 13490512069) (lf 9150666050922397696102) (lf 13490512069) (lf 13490512069)) (lf 3260715) (lf 7379517370382741323804)) (node (node (lf 11879637129) (lf 8456454202) (lf 11879637129) (lf 11879637129)) (node (lf 1761481) (lf 104465953783870) (lf 1761481) (lf 1761481)) (lf 3408249) (lf 8855446047466539712540)) (node (node (lf 8855301943827497320592) (lf 109957203198024) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1892455) (lf 104465954029630) (lf 1892455) (lf 1892455)) (lf 1117002668079775816) (lf 94565114150956))) (node (node (node (lf 12013707411) (lf 8412724202890844700724) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 8486529212276024311894) (lf 106115691372703) (lf 106115691372703)) (lf 16577781975) (lf 1035911484024651800)) (node (node (lf 12819095707) (lf 8855464076158700388406) (lf 12819095707) (lf 12819095707)) (node (lf 5436448843) (lf 138002266390602) (lf 5436448843) (lf 5436448843)) (lf 3359035) (lf 1008892084880883740)) (node (node (lf 163831125213227) (lf 8456585274) (lf 163831125213227) (lf 163831125213227)) (node (lf 6107521051) (lf 6272586616372495335436) (lf 6107521051) (lf 6107521051)) (lf 10201022488) (lf 7084360466799689891884)) (node (node (lf 169328347742228) (lf 1080973869248626760) (lf 169328347742228) (lf 169328347742228)) (node (lf 1974501) (lf 936856486981271620) (lf 1974501) (lf 1974501)) (lf 9329000538) (lf 1008900882987483180)))) (node (node (node (node (lf 10000343173) (lf 900818886352912436) (lf 10000343173) (lf 10000343173)) (node (lf 105015642841255) (lf 1117002667207360584) (lf 105015642841255) (lf 105015642841255)) (lf 131957436235982) (lf 6641602569237720039448)) (node (node (lf 12147990677) (lf 864791190053584950) (lf 12147990677) (lf 12147990677)) (node (lf 1153027620231151792) (lf 125352782102618) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1720444884563509310) (lf 1026904286380720152)) (node (node (lf 8338730055520019054755) (lf 109956263641146) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513271053890756684) (lf 138003608813662) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3490135) (lf 900805694495195164)) (node (node (lf 8707709974640019669132) (lf 105561572606016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843297) (lf 765693303332274196) (lf 1843297) (lf 1843297)) (lf 109963242962996) (lf 1008900880973905964))) (node (node (node (lf 42334217805837) (lf 8855301945472603127860) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115288719513) (lf 1026943867054456908) (lf 106115288719513) (lf 106115288719513)) (lf 811091) (lf 8412535036313332006936)) (node (node (lf 84122774184073) (lf 9150485880549023481910) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369543875) (lf 1035951068054077536) (lf 15369543875) (lf 15369543875)) (lf 3244301) (lf 810733698726395932)) (node (node (lf 125906229502117) (lf 131948912148538) (lf 125906229502117) (lf 125906229502117)) (node (lf 14094467220) (lf 101165002981396) (lf 14094467220) (lf 14094467220)) (lf 3441003) (lf 8855401011470265925660)) (node (node (lf 11879702701) (lf 1008911878103760960) (lf 11879702701) (lf 11879702701)) (node (lf 15504007331) (lf 855768595756744730) (lf 15504007331) (lf 15504007331)) (lf 136348770959418) (lf 900814489514475564))) (node (node (node (lf 1433759) (lf 98964502839348) (lf 1433759) (lf 1433759)) (node (lf 12953559221) (lf 8456585292) (lf 12953559221) (lf 12953559221)) (lf 8523817079) (lf 864774698452910104)) (node (node (lf 18143888236557) (lf 1008906378532306998) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455598217) (lf 136347898544234) (lf 114912455598217) (lf 114912455598217)) (lf 3260721) (lf 8264961085922410414108)) (node (node (lf 1368201) (lf 123153758814266) (lf 1368201) (lf 1368201)) (node (lf 15101255833) (lf 122058139828318) (lf 15101255833) (lf 15101255833)) (lf 3506553) (lf 1026906484061798428)) (node (node (lf 3959873587) (lf 109958276939848) (lf 3959873587) (lf 3959873587)) (node (lf 16040911075) (lf 114361558679632) (lf 16040911075) (lf 16040911075)) (lf 123154631229516) (lf 8412679162496524402732))) (node (node (node (lf 14161207443) (lf 1026919679543509044) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 1035945569153761366) (lf 105565935485086) (lf 105565935485086)) (lf 25233924214) (lf 83571340050456)) (node (node (lf 14966841503) (lf 1035927978309894198) (lf 14966841503) (lf 14966841503)) (node (lf 5436448781) (lf 1130514566540247052) (lf 5436448781) (lf 5436448781)) (lf 3522875) (lf 1080949679992553500)) (node (node (lf 94569476931722) (lf 900825484630753344) (lf 94569476931722) (lf 94569476931722)) (node (lf 745501) (lf 765688905285763084) (lf 745501) (lf 745501)) (lf 85771235721244) (lf 810742496966901804)) (node (node (lf 99517816152213) (lf 8486511190180933402696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1974473) (lf 1071978769453793374) (lf 1974473) (lf 1974473)) (lf 1032282) (lf 1035922479409578028))))) (node (node (node (node (node (lf 1204357) (lf 1080958477025542188) (lf 1204357) (lf 1204357)) (node (lf 846777897163571348) (lf 8855464086054305038408) (lf 846777897163571348) (lf 846777897163571348)) (lf 1630363545429098538) (lf 136348770959466)) (node (node (lf 151734483877909) (lf 900819985864540214) (lf 151734483877909) (lf 151734483877909)) (node (lf 175926223028272) (lf 1080981566769725526) (lf 175926223028272) (lf 175926223028272)) (lf 2039993) (lf 83569997987864)) (node (node (lf 1297089471455658008) (lf 900825483422728250) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14966972619) (lf 138001058578458) (lf 14966972619) (lf 14966972619)) (lf 3522881) (lf 864776896402423836)) (node (node (lf 24741897609229) (lf 8855337980866691924032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (lf 1080949681804935196) (lf 7084369473998944649260))) (node (node (node (lf 13221601413) (lf 1026919677798334516) (lf 13221601413) (lf 13221601413)) (node (lf 135801968320663) (lf 117654858416204) (lf 135801968320663) (lf 135801968320663)) (lf 1974385) (lf 8412490000317058220056)) (node (node (lf 118208171548823) (lf 8855301946572114755638) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161584323) (lf 131948912394330) (lf 14161584323) (lf 14161584323)) (lf 17248952545) (lf 774704901707366428)) (node (node (lf 12148056227) (lf 1035937872303685690) (lf 12148056227) (lf 12148056227)) (node (lf 1080978823360086160) (lf 1130534360165761072) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3514795) (lf 1008892084881031196)) (node (node (lf 16040468655) (lf 963875881829974080) (lf 16040468655) (lf 16040468655)) (node (lf 1585320401457250336) (lf 765702106673135652) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 864791193341919286) (lf 864785691555921964))) (node (node (node (lf 702640716170477700) (lf 8412616116499787612212) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106115288703129) (lf 123153758814284) (lf 106115288703129) (lf 106115288703129)) (lf 2023651) (lf 864774695634288664)) (node (node (lf 12416393365) (lf 1026920777310109750) (lf 12416393365) (lf 12416393365)) (node (lf 963883583378350274) (lf 9150621013826612281444) (lf 963883583378350274) (lf 963883583378350274)) (lf 3277083) (lf 8264952078723155656732)) (node (node (lf 15503646887) (lf 117654858416186) (lf 15503646887) (lf 15503646887)) (node (lf 14430134423) (lf 12349145120) (lf 14430134423) (lf 14430134423)) (lf 3441009) (lf 85769021243420)) (node (node (lf 12953460909) (lf 1026926276613275712) (lf 12953460909) (lf 12953460909)) (node (lf 195719848542244) (lf 12349390880) (lf 195719848542244) (lf 195719848542244)) (lf 12885934144) (lf 9150485875051465343020))) (node (node (node (lf 11879456909) (lf 963869284760207412) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 1080981565830021206) (lf 12684992669) (lf 12684992669)) (lf 8523800663) (lf 900803495471939608)) (node (node (lf 86322065875085) (lf 8412724203990356328502) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 16845439008) (lf 1663051) (lf 1663051)) (lf 3473717) (lf 9150404801462079504412)) (node (node (lf 1351817) (lf 125352782102586) (lf 1351817) (lf 1351817)) (node (lf 1646745) (lf 6272559594774731063308) (lf 1646745) (lf 1646745)) (lf 3359103) (lf 8855473069064303984668)) (node (node (lf 12282388627) (lf 963880278534307912) (lf 12282388627) (lf 12282388627)) (node (lf 16577781959) (lf 8781505956480817807402) (lf 16577781959) (lf 16577781959)) (lf 16643981388) (lf 94565114265644)))) (node (node (node (node (lf 1335435) (lf 819754093328646196) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8855473093253559795784) (lf 1499191) (lf 1499191)) (lf 15906676909) (lf 702645109854011416)) (node (node (lf 12147925139) (lf 1026920777309962294) (lf 12147925139) (lf 12147925139)) (node (lf 106115691421873) (lf 123152416637018) (lf 106115691421873) (lf 106115691421873)) (lf 2105581) (lf 8412724187497681911832)) (node (node (lf 12013838499) (lf 1008911876090232890) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 138003608223776) (lf 16040845519) (lf 16040845519)) (lf 3490121) (lf 864776897476165660)) (node (node (lf 95119232770189) (lf 105559156686912) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825364451415) (lf 1071957875780075532) (lf 69825364451415) (lf 69825364451415)) (lf 11543199788) (lf 819749697295401004))) (node (node (node (lf 9731907717) (lf 7379562419573154644020) (lf 9731907717) (lf 9731907717)) (node (lf 9076626847213796245654) (lf 123151745499212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 202317723467824) (lf 810731501850624024)) (node (node (lf 963857191877664914) (lf 7896107283534492270646) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15235342531) (lf 131949851967578) (lf 15235342531) (lf 15235342531)) (lf 3318163) (lf 774704903854850076)) (node (node (lf 12148121765) (lf 109959619084346) (lf 12148121765) (lf 12148121765)) (node (lf 1761491) (lf 138004682702958) (lf 1761491) (lf 1761491)) (lf 3457381) (lf 1080949679992700956)) (node (node (lf 12819226791) (lf 105560230543424) (lf 12819226791) (lf 12819226791)) (node (lf 6913040483) (lf 101166882144304) (lf 6913040483) (lf 6913040483)) (lf 100064887128118) (lf 8486367059599694495788))) (node (node (node (lf 1187979) (lf 963869282075770932) (lf 1187979) (lf 1187979)) (node (lf 12953526425) (lf 125352782102604) (lf 12953526425) (lf 12953526425)) (lf 2056403) (lf 1026904284635545624)) (node (node (lf 155037179543579) (lf 1116992771199696950) (lf 155037179543579) (lf 155037179543579)) (node (lf 1035945575865442498) (lf 1080989263351119972) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 3227941) (lf 810733703289798684)) (node (node (lf 11208532105) (lf 7114276922) (lf 11208532105) (lf 11208532105)) (node (lf 122609976533143) (lf 111061815590986) (lf 122609976533143) (lf 122609976533143)) (lf 3391859) (lf 8412724189696705167388)) (node (node (lf 16174817457) (lf 1116998268758081600) (lf 16174817457) (lf 16174817457)) (node (lf 125909316706469) (lf 101166211170340) (lf 125909316706469) (lf 125909316706469)) (lf 109960491647048) (lf 1008900880974053420))) (node (node (node (lf 936845489248239752) (lf 1080962874132348980) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823350956087) (lf 8486511197877514797142) (lf 69823350956087) (lf 69823350956087)) (lf 7986667575) (lf 83568924131352)) (node (node (lf 846763051944411276) (lf 1008906380545622070) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624688778) (lf 16845832328) (lf 13624688778) (lf 13624688778)) (lf 3424567) (lf 85767007715356)) (node (node (lf 828759099600830600) (lf 126452293746746) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376087635) (lf 738672811656380428) (lf 6376087635) (lf 6376087635)) (lf 3473791) (lf 9150666010240467468316)) (node (node (lf 169328347856932) (lf 1026930672914874440) (lf 169328347856932) (lf 169328347856932)) (node (lf 1974503) (lf 999903583229689918) (lf 1974503) (lf 1974503)) (lf 123154631229530) (lf 1008900881645305900)))) (node (node (node (node (lf 1597603) (lf 8855256909476329340980) (lf 1597603) (lf 1597603)) (node (lf 105015777091751) (lf 109959619362888) (lf 105015777091751) (lf 105015777091751)) (lf 69826572574827) (lf 8486204919017992585240)) (node (node (lf 12147957909) (lf 1116992771199549494) (lf 12147957909) (lf 12147957909)) (node (lf 869299194305118384) (lf 125351439925338) (lf 869299194305118384) (lf 869299194305118384)) (lf 69826438225983) (lf 1008889887871205400)) (node (node (lf 15235080355) (lf 1080969471201902650) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192781) (lf 138000521805872) (lf 62128917192781) (lf 62128917192781)) (lf 3342673) (lf 900805693421453340)) (node (node (lf 8707709976289488486564) (lf 105560230428736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123160269340830) (lf 7010456383720266088468) (lf 123160269340830) (lf 123160269340830)) (lf 1080958477897957420) (lf 900814488306401324))) (node (node (node (lf 1400971) (lf 8265006135112823734324) (lf 1400971) (lf 1400971)) (node (lf 12416639157) (lf 131948912263244) (lf 12416639157) (lf 12416639157)) (lf 16175177905) (lf 7084369463003828371480)) (node (node (lf 1253401) (lf 8486403093894271664182) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 1026943868799320160) (lf 55530505183301) (lf 55530505183301)) (lf 3547567) (lf 9150359765465805717532)) (node (node (lf 15369412773) (lf 125351037075514) (lf 15369412773) (lf 15369412773)) (node (lf 1728709) (lf 1130534363252768862) (lf 1728709) (lf 1728709)) (lf 3424615) (lf 8265105201110486532124)) (node (node (lf 62126769446957) (lf 8412724209487914467392) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369789635) (lf 122058139943006) (lf 15369789635) (lf 15369789635)) (lf 123154631229498) (lf 864785694911365164))) (node (node (node (lf 1302667) (lf 1035926877187440692) (lf 1302667) (lf 1302667)) (node (lf 1414164371814629418) (lf 126452293746764) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1728691) (lf 864774696439644184)) (node (node (lf 86871821664394) (lf 963870382929657910) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490512069) (lf 1117019159881777254) (lf 13490512069) (lf 13490512069)) (lf 3309867) (lf 819740899189112860)) (node (node (lf 1450151) (lf 1026943867054456890) (lf 1450151) (lf 1450151)) (node (lf 2040023) (lf 13289062536) (lf 2040023) (lf 2040023)) (lf 3424633) (lf 9150593952646429409308)) (node (node (lf 1466419) (lf 1008916274136842312) (lf 1466419) (lf 1466419)) (node (lf 1612353545167495266) (lf 107764488912964) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 737356) (lf 1116987273641558060))) (node (node (node (lf 14161191059) (lf 8486511179185817124916) (lf 14161191059) (lf 14161191059)) (node (lf 864796144030826654) (lf 1026938369899003990) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577781943) (lf 83569997873176)) (node (node (lf 14966579355) (lf 1026920779055136822) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 138002669043792) (lf 44535388921869) (lf 44535388921869)) (lf 3391803) (lf 1026906483658801180)) (node (node (lf 163834346438699) (lf 131949851967546) (lf 163834346438699) (lf 163834346438699)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (lf 136349643374616) (lf 7379508371979579588652)) (node (node (lf 101716973740181) (lf 1117002666804461640) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040037) (lf 936859785516154954) (lf 2040037) (lf 2040037)) (lf 16107044954) (lf 1026915280154820652)))) (node (node (node (node (lf 11074084997) (lf 98961147248692) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841239) (lf 117653784674380) (lf 105015642841239) (lf 105015642841239)) (lf 131957436235950) (lf 6715389545532692463640)) (node (node (lf 12147925125) (lf 8265006136212335362102) (lf 12147925125) (lf 12147925125)) (node (lf 1153027620231119024) (lf 126450951569498) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1720444884026638398) (lf 1035911484293300248)) (node (node (lf 1351717) (lf 963880277192015930) (lf 1351717) (lf 1351717)) (node (lf 132506252353743) (lf 138004682555502) (lf 132506252353743) (lf 132506252353743)) (lf 3178845) (lf 9150485866255372320796)) (node (node (lf 8707709976289488437388) (lf 963875879414054976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510338129) (lf 855765297221861396) (lf 6510338129) (lf 6510338129)) (lf 12080218164) (lf 94565114003500))) (node (node (node (lf 147337511141389) (lf 864790092957876276) (lf 147337511141389) (lf 147337511141389)) (node (lf 136902151184567) (lf 1035951066443415628) (lf 136902151184567) (lf 136902151184567)) (lf 811059) (lf 8486322012608304431128)) (node (node (lf 101715094462613) (lf 900819989488533558) (lf 101715094462613) (lf 101715094462613)) (node (lf 13490495621) (lf 1080987063388291168) (lf 13490495621) (lf 13490495621)) (lf 3326221) (lf 7084360458003596869660)) (node (node (lf 125905692565637) (lf 136347495530554) (lf 125905692565637) (lf 125905692565637)) (node (lf 1540295950055694418) (lf 12349259912) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3457387) (lf 963856090620674076)) (node (node (lf 132503030849709) (lf 8486529200181396406336) (lf 132503030849709) (lf 132503030849709)) (node (lf 1035953273856082082) (lf 108861986177050) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9329164346) (lf 8265042159511796252716))) (node (node (node (lf 1695903) (lf 963869282344288308) (lf 1695903) (lf 1695903)) (node (lf 12953559213) (lf 1117024657037197388) (lf 12953559213) (lf 12953559213)) (lf 8121147495) (lf 864774699795087384)) (node (node (lf 2214830107) (lf 100062672404534) (lf 2214830107) (lf 2214830107)) (node (lf 1646789) (lf 1117024657439916144) (lf 1646789) (lf 1646789)) (lf 3309873) (lf 8412535038512355262492)) (node (node (lf 11879620745) (lf 1035953265466703930) (lf 11879620745) (lf 11879620745)) (node (lf 1843401) (lf 130854232850542) (lf 1843401) (lf 1843401)) (lf 3539321) (lf 8855464061865049227292)) (node (node (lf 12282405043) (lf 1080973869248512072) (lf 12282405043) (lf 12282405043)) (node (lf 15504007367) (lf 122058140074078) (lf 15504007367) (lf 15504007367)) (lf 125353654517836) (lf 963864885371519020))) (node (node (node (lf 12013756563) (lf 8855473082258443518004) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 1035945570495938646) (lf 864796144030826654) (lf 864796144030826654)) (lf 25233924214) (lf 963853889181499416)) (node (node (lf 35736342732825) (lf 1080963973644107830) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027448523) (lf 16845684886) (lf 14027448523) (lf 14027448523)) (lf 3350935) (lf 1116978477548388380)) (node (node (lf 95668988559498) (lf 8265042170506912530496) (lf 95668988559498) (lf 95668988559498)) (node (lf 794701) (lf 855760899175350284) (lf 794701) (lf 794701)) (lf 85771235835932) (lf 8264952087519248678956)) (node (node (lf 103916265447573) (lf 1008916274808094792) (lf 103916265447573) (lf 103916265447573)) (lf 2040009) (lf 136354475212896) (lf 1035922480751755308))))) (node (node (node (node (node (lf 1335429) (lf 819754092120686644) (lf 1335429) (lf 1335429)) (node (lf 828761849185206420) (lf 9150611991234194735176) (lf 828761849185206420) (lf 828761849185206420)) (lf 1630361895557480490) (lf 1117024658312331376)) (node (node (lf 99516071190675) (lf 100060658876470) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028256) (lf 1117010363788755030) (lf 175926223028256) (lf 175926223028256)) (lf 2105595) (lf 1080947480969560088)) (node (node (lf 1297089473536073756) (lf 105558217064506) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (lf 3547567) (lf 8265006121918684200988)) (node (node (lf 26941055082509) (lf 9150485886046581620800) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332690034775) (lf 882806691430170636) (lf 53332690034775) (lf 53332690034775)) (lf 136349911810076) (lf 7379517379178834346028))) (node (node (node (lf 11074183301) (lf 1035926877187293236) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 1080981565829988428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62129856716849) (lf 774702705905336344)) (node (node (lf 118209782145171) (lf 9150449851752004452406) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 136347495776346) (lf 15235326147) (lf 15235326147)) (lf 17248952513) (lf 7379472334386467536924)) (node (node (lf 15369281699) (lf 109958276907066) (lf 15369281699) (lf 15369281699)) (node (lf 1080987069898621072) (lf 138001461477438) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3375461) (lf 1026906483658948636)) (node (node (lf 11745452199) (lf 1008911876090445888) (lf 11745452199) (lf 11745452199)) (node (lf 17248821457) (lf 792723704437407780) (lf 17248821457) (lf 17248821457)) (lf 123157516910646) (lf 864785692495446060))) (node (node (node (lf 774698310208405636) (lf 8486403092794760036404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136902151184565) (lf 125351439925324) (lf 136902151184565) (lf 136902151184565)) (lf 2023635) (lf 900803493190123544)) (node (node (lf 828746454143238280) (lf 1035927976699068470) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1035941177416278210) (lf 1080989262411546724) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 3293467) (lf 8412526031313100505116)) (node (node (lf 1035927981531652258) (lf 1080981565829988410) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14967038151) (lf 882795696045457444) (lf 14967038151) (lf 14967038151)) (lf 3457393) (lf 1080949679992815644)) (node (node (lf 16174686381) (lf 1035933474525855808) (lf 16174686381) (lf 16174686381)) (node (lf 1603336999258325028) (lf 130854232637472) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 105562445430848) (lf 900814491930394668))) (node (node (node (lf 14026940557) (lf 1008905279020679220) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 1117010363385856086) (lf 1564735) (lf 1564735)) (lf 8523800631) (lf 8855337958876459368472)) (node (node (lf 86321998758028) (lf 8486511180285328752694) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979623499) (lf 16845684872) (lf 58829979623499) (lf 58829979623499)) (lf 3522869) (lf 819740902544556060)) (node (node (lf 1515697) (lf 126450951569466) (lf 1515697) (lf 1515697)) (node (lf 2039961) (lf 828743704692031500) (lf 2039961) (lf 2039961)) (lf 3383707) (lf 1080949679992946716)) (node (node (lf 819754100241744018) (lf 9150548940839411433544) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15503777959) (lf 855785096081817648) (lf 15503777959) (lf 15503777959)) (lf 136348770959436) (lf 1080958476085837868)))) (node (node (node (node (lf 1597579) (lf 7896026217641687826484) (lf 1597579) (lf 1597579)) (node (lf 1396180759832092722) (lf 1035937873914544200) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 131957302001836) (lf 7895909108658213191704)) (node (node (lf 99516339658901) (lf 1035927976698921014) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115691389105) (lf 1080987063388209242) (lf 106115691389105) (lf 106115691389105)) (lf 2105533) (lf 8486511163792654336024)) (node (node (lf 15235063971) (lf 1026926274868150330) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 138001058660388) (lf 1712209) (lf 1712209)) (lf 3162443) (lf 8855301932278463594524)) (node (node (lf 97318390243469) (lf 1008911876090331200) (lf 97318390243469) (lf 97318390243469)) (node (lf 1576329145255452762) (lf 7231979437793722482700) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 900814492802809900) (lf 8855256905078282829868))) (node (node (node (lf 900803498022609028) (lf 864790089602433076) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9076653869361651826838) (lf 125351037190220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175194289) (lf 8486313005409049673752)) (node (node (lf 963870386017198226) (lf 900819987072614454) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15235375299) (lf 136347898544218) (lf 15235375299) (lf 15235375299)) (lf 3449251) (lf 8412490002516081475612)) (node (node (lf 11611185285) (lf 117653516156986) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 1130534361105285182) (lf 1728707) (lf 1728707)) (lf 3506533) (lf 1116978477548535836)) (node (node (lf 16040452263) (lf 1080969471202115648) (lf 16040452263) (lf 16040452263)) (node (lf 7181475939) (lf 104465953898558) (lf 7181475939) (lf 7181475939)) (lf 100064887291958) (lf 864785693569187884))) (node (node (node (lf 1302673) (lf 98962086920244) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 126450951569484) (lf 16711688377) (lf 16711688377)) (lf 2056371) (lf 1035911484024504344)) (node (node (lf 87421711769747) (lf 100064014467126) (lf 87421711769747) (lf 87421711769747)) (node (lf 1646665) (lf 1117018060370149476) (lf 1646665) (lf 1646665)) (lf 3195179) (lf 819740897981153308)) (node (node (lf 1368229) (lf 131948912263226) (lf 1368229) (lf 1368229)) (node (lf 9076798001593970114710) (lf 882798994580340778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619) (lf 8486511165991677591580)) (node (node (lf 16174686353) (lf 105561572851776) (lf 16174686353) (lf 16174686353)) (node (lf 15369543845) (lf 1071957877390688292) (lf 15369543845) (lf 15369543845)) (lf 1008916277022687304) (lf 1026915279751970860))) (node (node (node (lf 10134659219) (lf 1116991671688183860) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 8855446079352376918102) (lf 69823216705591) (lf 69823216705591)) (lf 16712130791) (lf 1008889885857775640)) (node (node (lf 103364630315148) (lf 8486529194683838267446) (lf 103364630315148) (lf 103364630315148)) (node (lf 113263322349706) (lf 138001461084222) (lf 113263322349706) (lf 113263322349706)) (lf 3506487) (lf 963856087936090140)) (node (node (lf 1400875) (lf 131948912394298) (lf 1400875) (lf 1400875)) (node (lf 6376087627) (lf 765694409420652556) (lf 6376087627) (lf 6376087627)) (lf 3539327) (lf 1080949680932519964)) (node (node (lf 169328347856916) (lf 1035937872303833160) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040039) (lf 1071961177267748926) (lf 2040039) (lf 2040039)) (lf 125353654517850) (lf 8855446056262632734764)))) (node (node (node (node (lf 873787397950750852) (lf 819754096684089396) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 105015777091735) (lf 9150666034429723279432) (lf 105015777091735) (lf 105015777091735)) (lf 69826572574823) (lf 702645111867277336)) (node (node (lf 99516339626117) (lf 7379562420672666271798) (lf 99516339626117) (lf 99516339626117)) (node (lf 9445602264933595545776) (lf 1080989262411497562) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1720444884563640414) (lf 1026904285038542872)) (node (node (lf 12013887651) (lf 1116998268757737530) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192777) (lf 16845947046) (lf 62128917192777) (lf 62128917192777)) (lf 3359063) (lf 8265042150715703230492)) (node (node (lf 8707655931444491223180) (lf 1080969471202000960) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123160269275294) (lf 891797398547021844) (lf 123160269275294) (lf 123160269275294)) (lf 1116987274916986924) (lf 94563100737580))) (node (node (node (lf 1663115) (lf 8412580087702768582708) (lf 1663115) (lf 1663115)) (node (lf 101717107974297) (lf 136347495645260) (lf 101717107974297) (lf 101717107974297)) (lf 9445818464107209818288) (lf 7379517368183718068248)) (node (node (lf 153933775577108) (lf 900819988146356278) (lf 153933775577108) (lf 153933775577108)) (node (lf 178125984563269) (lf 8855473106447699329120) (lf 178125984563269) (lf 178125984563269)) (lf 3383707) (lf 774704906270769180)) (node (node (lf 15369281669) (lf 126450682921018) (lf 15369281669) (lf 15369281669)) (node (lf 1728661) (lf 666609719791747084) (lf 1728661) (lf 1728661)) (lf 3457383) (lf 8412679153700431380508)) (node (node (lf 167130062790700) (lf 1008911876761583680) (lf 167130062790700) (lf 167130062790700)) (node (lf 15369789603) (lf 130854232965230) (lf 15369789603) (lf 15369789603)) (lf 9329000506) (lf 900814488574951468))) (node (node (node (lf 1433739) (lf 98963160662068) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629402) (lf 131948912394316) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1126035161941164210) (lf 7896071238244798824472)) (node (node (lf 1286173) (lf 8855401025763917086774) (lf 1286173) (lf 1286173)) (node (lf 1646791) (lf 1117024657037197418) (lf 1646791) (lf 1646791)) (lf 3391789) (lf 7896026204447548293148)) (node (node (lf 12416508041) (lf 123152416636986) (lf 12416508041) (lf 12416508041)) (node (lf 1761433) (lf 111063023550538) (lf 1761433) (lf 1761433)) (lf 3449251) (lf 1008892086894460956)) (node (node (lf 3691421747) (lf 1026930672914759752) (lf 3691421747) (lf 3691421747)) (node (lf 1612353545167495266) (lf 13289062566) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 9328869452) (lf 94566456328236))) (node (node (node (lf 10403111059) (lf 1008905281033994292) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550638) (lf 8855464093750886432854) (lf 105565935550638) (lf 105565935550638)) (lf 16577650871) (lf 1080947480969445400)) (node (node (lf 12819095703) (lf 1035927976967716918) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 138003608567902) (lf 42336231399437) (lf 42336231399437)) (lf 3440955) (lf 1035913683047759900)) (node (node (lf 783720904639398026) (lf 136347898544186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794715) (lf 891797398010150924) (lf 794715) (lf 794715)) (lf 819740903416971292) (lf 810742496027377708)) (node (node (lf 103915996995749) (lf 109959619231816) (lf 103915996995749) (lf 103915996995749)) (node (lf 1876169) (lf 999913478834339920) (lf 1876169) (lf 1876169)) (lf 131950724382810) (lf 8855464070661142249516)))) (node (node (node (node (lf 13221568645) (lf 963869282075623476) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 1008923970718318668) (lf 100617327796375) (lf 100617327796375)) (lf 1080995317645164718) (lf 7379472332187444281368)) (node (node (lf 6641530511650192507012) (lf 8412580088802280210486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1153027620096901296) (lf 1080990361923141722) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17249018097) (lf 1080947480969691160)) (node (node (lf 55528894341157) (lf 109957203165242) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353681) (lf 1130514568553513002) (lf 132506252353681) (lf 132506252353681)) (lf 3162463) (lf 900805695837372444)) (node (node (lf 11879702699) (lf 8412679173491640680512) (lf 11879702699) (lf 11879702699)) (node (lf 6510338081) (lf 108861583523860) (lf 6510338081) (lf 6510338081)) (lf 123157382692916) (lf 1080958476085575724))) (node (node (node (lf 147339658625037) (lf 900818886621462580) (lf 147339658625037) (lf 147339658625037)) (node (lf 12416639129) (lf 123152416637004) (lf 12416639129) (lf 12416639129)) (lf 679987) (lf 819738702179123224)) (node (node (lf 10268893333) (lf 963870381587398710) (lf 10268893333) (lf 10268893333)) (node (lf 15369543813) (lf 9150666047623862812768) (lf 15369543813) (lf 15369543813)) (lf 3227925) (lf 810733699934355484)) (node (node (lf 125906229436549) (lf 8456339514) (lf 125906229436549) (lf 125906229436549)) (node (lf 1540295950055694418) (lf 13288784008) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3285391) (lf 1008892084881145884)) (node (node (lf 12953460911) (lf 1026926275271098432) (lf 12953460911) (lf 12953460911)) (node (lf 1876069) (lf 936833390257373210) (lf 1876069) (lf 1876069)) (lf 12885639232) (lf 8412616112101741101100))) (node (node (node (lf 1695919) (lf 8265105214304626065460) (lf 1695919) (lf 1695919)) (node (lf 12953559197) (lf 131949851967564) (lf 12953559197) (lf 12953559197)) (lf 8121147479) (lf 900803493458673688)) (node (node (lf 15944730714125) (lf 1080963973643976758) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495625) (lf 137998105640972) (lf 13490495625) (lf 13490495625)) (lf 3375413) (lf 8486322014807327686684)) (node (node (lf 1450149) (lf 125351439925306) (lf 1450149) (lf 1450149)) (node (lf 2040033) (lf 108864402948158) (lf 2040033) (lf 2040033)) (lf 3187075) (lf 9150611967044938924060)) (node (node (lf 12148170915) (lf 1117002666804346952) (lf 12148170915) (lf 12148170915)) (node (lf 16577847527) (lf 130854233096302) (lf 16577847527) (lf 16577847527)) (lf 868428) (lf 963864886713696300))) (node (node (node (lf 14161240211) (lf 1035926878798266420) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 1080981565830152278) (lf 105015575691422) (lf 105015575691422)) (lf 25233924214) (lf 8265105198911463276568)) (node (node (lf 53328528777241) (lf 100064014712886) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027448519) (lf 16845832342) (lf 14027448519) (lf 14027448519)) (lf 3375425) (lf 85770363158556)) (node (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 794653) (lf 108861046652940) (lf 794653) (lf 794653)) (lf 123155772080156) (lf 8486313016404165951532)) (node (node (lf 101716973625493) (lf 8855446071655795523656) (lf 101716973625493) (lf 101716973625493)) (lf 1117024664420122824) (lf 1080989264223535204) (lf 1080958476085968940))))) (node (node (node (node (node (lf 1597573) (lf 7084369478396991160372) (lf 1597573) (lf 1597573)) (node (lf 846776247694688404) (lf 1026930674659786824) (lf 846776247694688404) (lf 846776247694688404)) (lf 16175177957) (lf 136348771008632)) (node (node (lf 99516339626131) (lf 100061598400566) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926222913568) (lf 1026943867054456922) (lf 175926222913568) (lf 175926222913568)) (lf 2056429) (lf 1116976278525394968)) (node (node (lf 11208532131) (lf 963875879145439290) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 16845684768) (lf 14966972615) (lf 14966972615)) (lf 3227973) (lf 8412580074508629049372)) (node (node (lf 1351106279510458380) (lf 900825487046672448) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 69825498701915) (lf 909828289194442764) (lf 69825498701915) (lf 69825498701915)) (lf 1116978478823964700) (lf 819749695282135084))) (node (node (node (lf 13221666949) (lf 1080962874132086836) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 1117010363385823308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 202317723713616) (lf 810731499703140376)) (node (node (lf 118209782210711) (lf 864791192469504054) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624729795) (lf 8456585306) (lf 13624729795) (lf 13624729795)) (lf 17248821441) (lf 774704902915325980)) (node (node (lf 99517413499043) (lf 1080973869248479290) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728595) (lf 138002669437008) (lf 1728595) (lf 1728595)) (lf 3391845) (lf 1035913683047907356)) (node (node (lf 12819226795) (lf 1026926274868363328) (lf 12819226795) (lf 12819226795)) (node (lf 140752589668560) (lf 12349390998) (lf 140752589668560) (lf 140752589668560)) (lf 1008906381418037302) (lf 8265006130714777223212))) (node (node (node (lf 774704907479523466) (lf 9150485879449511854132) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622745) (lf 1080989262411497548) (lf 12416622745) (lf 12416622745)) (lf 2023603) (lf 83567984459800)) (node (node (lf 1269787) (lf 100062672289846) (lf 1269787) (lf 1269787)) (node (lf 1035945575462789314) (lf 1117018059967381604) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 3211553) (lf 8486313007608072929308)) (node (node (lf 11879637157) (lf 123151745499194) (lf 11879637157) (lf 11879637157)) (node (lf 14967038103) (lf 12349390984) (lf 14967038103) (lf 14967038103)) (lf 3482023) (lf 1116978477548650524)) (node (node (lf 132504104607917) (lf 1035933475868033088) (lf 132504104607917) (lf 132504104607917)) (node (lf 195719848296484) (lf 882809985133166624) (lf 195719848296484) (lf 195719848296484)) (lf 109960491532360) (lf 963864884029259820))) (node (node (node (lf 11879456905) (lf 1026919677798596660) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 117656200626262) (lf 35738356244535) (lf 35738356244535)) (lf 7986798679) (lf 9150485864056349065240)) (node (node (lf 103364630364308) (lf 1008906379203444790) (lf 103364630364308) (lf 103364630364308)) (node (lf 181425459003467) (lf 138000118906922) (lf 181425459003467) (lf 181425459003467)) (lf 3359031) (lf 864776894657544220)) (node (node (lf 1450121) (lf 1080990361923141690) (lf 1450121) (lf 1450121)) (node (lf 16711950489) (lf 7010429357724455305228) (lf 16711950489) (lf 16711950489)) (lf 3408255) (lf 1116978477548781596)) (node (node (lf 1482805) (lf 963880279876485192) (lf 1482805) (lf 1482805)) (node (lf 9076870067985174806694) (lf 108864403341374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026938372113596502) (lf 1116987273641672748)))) (node (node (node (node (lf 1335443) (lf 8264961099116549947444) (lf 1335443) (lf 1335443)) (node (lf 1396180759832092722) (lf 1080973869248757832) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1957999) (lf 702645110793535512)) (node (node (lf 10537345173) (lf 100062672142390) (lf 10537345173) (lf 10537345173)) (node (lf 141300197744825) (lf 1117015860944044122) (lf 141300197744825) (lf 141300197744825)) (lf 1941693) (lf 1008889886529028120)) (node (node (lf 11476983971) (lf 1035933474257109050) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395977) (lf 1130534359360454692) (lf 53331750395977) (lf 53331750395977)) (lf 3244363) (lf 864776898818342940)) (node (node (lf 130304007577741) (lf 1026926274868248640) (lf 130304007577741) (lf 130304007577741)) (node (lf 123160269340878) (lf 7453340366678639755276) (lf 123160269340878) (lf 123160269340878)) (lf 11543461932) (lf 819749698637578284))) (node (node (node (lf 1155211) (lf 7896071253637961613364) (lf 1155211) (lf 1155211)) (node (lf 9076653868811560468630) (lf 126450683035724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132507191877809) (lf 8855247886883911794712)) (node (node (lf 963870386419859607) (lf 8265042165009354391606) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8338874188302428700867) (lf 1026943867457142880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3482023) (lf 8486276978811053899804)) (node (node (lf 15369347237) (lf 6040420410) (lf 15369347237) (lf 15369347237)) (node (lf 1728659) (lf 1130525565817438282) (lf 1728659) (lf 1728659)) (lf 3539301) (lf 85770363306012)) (node (node (lf 16040583343) (lf 1116998268757950528) (lf 16040583343) (lf 16040583343)) (node (lf 7181492323) (lf 13289062550) (lf 7181492323) (lf 7181492323)) (lf 109960491499578) (lf 8855301941074556616748))) (node (node (node (lf 1433745) (lf 1008905279020564532) (lf 1433745) (lf 1433745)) (node (lf 9150449853405433594008) (lf 1080990361923141708) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1859795) (lf 83571339903000)) (node (node (lf 711654513434574986) (lf 8412679167994082541622) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 180325276262468) (lf 1117019159479009382) (lf 180325276262468) (lf 180325276262468)) (lf 3244331) (lf 7084369465202851627036)) (node (node (lf 12416589991) (lf 136347495645242) (lf 12416589991) (lf 12416589991)) (node (lf 1843415) (lf 101166882029616) (lf 1843415) (lf 1843415)) (lf 3375481) (lf 1008892085552283676)) (node (node (lf 132504104607889) (lf 1116998269160849472) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062975421309026468) (lf 101166882275376) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 109960491778120) (lf 1035922479140929580))) (node (node (node (lf 10403094675) (lf 98964502954036) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 9150593984532266614870) (lf 106115691372719) (lf 106115691372719)) (lf 16712130743) (lf 1026904284635693080)) (node (node (lf 10671579287) (lf 1026920777712959542) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 16845947016) (lf 44535388921925) (lf 44535388921925)) (lf 3522871) (lf 85767947239452)) (node (node (lf 58827831877675) (lf 136347495776314) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376087579) (lf 792716007184924684) (lf 6376087579) (lf 6376087579)) (lf 1138764) (lf 810742494819418156)) (node (node (lf 1387137825643986964) (lf 109958277054536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1892553) (lf 909834889216999492) (lf 1892553) (lf 1892553)) (lf 868442) (lf 9150593961442522431532)))) (node (node (node (node (lf 9463472261) (lf 864790088797077556) (lf 9463472261) (lf 9463472261)) (node (lf 101717107859607) (lf 1080973870188331080) (lf 101717107859607) (lf 101717107859607)) (lf 69826438324327) (lf 702645113209454616)) (node (node (lf 10537312389) (lf 864791189114060854) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231151800) (lf 1117018059967332442) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1720444884563640382) (lf 8855464059666025971736)) (node (node (lf 15235113123) (lf 105561572507706) (lf 15235113123) (lf 15235113123)) (node (lf 1513262256791060552) (lf 138002266636362) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3424599) (lf 8486403079600620503068)) (node (node (lf 8707709976289488486540) (lf 1116998268757835840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609909481630) (lf 7674539170375017906196) (lf 122609909481630) (lf 122609909481630)) (lf 11543756844) (lf 94564040261676))) (node (node (node (lf 1155085) (lf 8486367063997741006900) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 8456454220) (lf 12953526455) (lf 12953526455)) (lf 974947) (lf 819738700165857304)) (node (node (lf 18790744089) (lf 8855337975369133785142) (lf 18790744089) (lf 18790744089)) (node (lf 13490495683) (lf 9150621011627589025888) (lf 13490495683) (lf 13490495683)) (lf 3195149) (lf 6715425576528734748700)) (node (node (lf 99517413499013) (lf 7114162234) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613973) (lf 882782501905924108) (lf 1613973) (lf 1613973)) (lf 3391851) (lf 963856089278496796)) (node (node (lf 167133284016172) (lf 8855446067257749012544) (lf 167133284016172) (lf 167133284016172)) (node (lf 15504007363) (lf 765696601867157530) (lf 15504007363) (lf 15504007363)) (lf 131950724382778) (lf 7896107278036934131756))) (node (node (node (lf 1695883) (lf 1080962874132234292) (lf 1695883) (lf 1695883)) (node (lf 1414162721943142426) (lf 136347495776332) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2023543) (lf 8412580072309605793816)) (node (node (lf 18143888236565) (lf 963870384271835190) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512009) (lf 131949851967594) (lf 13490512009) (lf 13490512009)) (lf 3211569) (lf 819740900128636956)) (node (node (lf 1515687) (lf 1080987063388209210) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 114361558433872) (lf 15101255881) (lf 15101255881)) (lf 3473785) (lf 8486529180390187106332)) (node (node (lf 3959857203) (lf 1035937872303718472) (lf 3959857203) (lf 3959857203)) (node (lf 196820501061730) (lf 111063023796298) (lf 196820501061730) (lf 196820501061730)) (lf 15033172044) (lf 963864884297777196))) (node (node (node (lf 12013723795) (lf 8486529193584326639668) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 1026938371241181270) (lf 105565935550622) (lf 105565935550622)) (lf 2039929) (lf 1116976278525280280)) (node (node (lf 14966579351) (lf 8855473083357955145782) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 138004682309742) (lf 44535388872717) (lf 44535388872717)) (lf 3473723) (lf 85769020981276)) (node (node (lf 95669055742090) (lf 900825483691229248) (lf 95669055742090) (lf 95669055742090)) (node (lf 745549) (lf 7674539165976971395084) (lf 745549) (lf 745549)) (lf 900805696709787676) (lf 7896017206044386557996)) (node (node (lf 103915996995733) (lf 8412724213885960978504) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040049) (lf 1071971072872398928) (lf 2040049) (lf 2040049)) (lf 136348770959450) (lf 1026915281496997932)))) (node (node (node (node (lf 10000375941) (lf 98962086772788) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 1026938369496236108) (lf 105015642742935) (lf 105015642742935)) (lf 131957436039342) (lf 774702704831594520)) (node (node (lf 100615582834835) (lf 8486367065097252634678) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 1117019159478976602) (lf 13356277955) (lf 13356277955)) (lf 17249018081) (lf 1080947481909264408)) (node (node (lf 160535408902181) (lf 1008916274136809530) (lf 160535408902181) (lf 160535408902181)) (node (lf 1080987069898670280) (lf 1130534359763107882) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3318163) (lf 963856087936237596)) (node (node (lf 11879702695) (lf 963875880487796800) (lf 11879702695) (lf 11879702695)) (node (lf 53332689952801) (lf 936830091722489876) (lf 53332689952801) (lf 53332689952801)) (lf 125356405981236) (lf 94566456180780))) (node (node (node (lf 147339658756109) (lf 900818887560986676) (lf 147339658756109) (lf 147339658756109)) (node (lf 16711622839) (lf 1080987063388209228) (lf 16711622839) (lf 16711622839)) (lf 1666396739890462770) (lf 8855256894083166552088)) (node (node (lf 10268893321) (lf 100061598548022) (lf 10268893321) (lf 10268893321)) (node (lf 1026930679425286276) (lf 1080987064327864416) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3490073) (lf 7896017197248293535772)) (node (node (lf 8412526040113556504708) (lf 117653784674362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 188024407908434) (lf 114359276732496) (lf 188024407908434) (lf 188024407908434)) (lf 3375473) (lf 1026906483659063324)) (node (node (lf 16174686383) (lf 8855464081656258527296) (lf 16174686383) (lf 16174686383)) (node (lf 55531981545509) (lf 101166211088410) (lf 55531981545509) (lf 55531981545509)) (lf 12885770304) (lf 8486403088396713525292))) (node (node (node (lf 927837191354318986) (lf 8412679166894570913844) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12685058221) (lf 136347898544204) (lf 12685058221) (lf 12685058221)) (lf 8121147447) (lf 8265042148516679974936)) (node (node (lf 1946378253) (lf 1116992771199811638) (lf 1946378253) (lf 1946378253)) (node (lf 14027399305) (lf 16845553800) (lf 14027399305) (lf 14027399305)) (lf 3391797) (lf 819740901202378780)) (node (node (lf 12416491657) (lf 1080989262411497530) (lf 12416491657) (lf 12416491657)) (node (lf 1843353) (lf 1071961174046523454) (lf 1843353) (lf 1843353)) (lf 3219847) (lf 1026906485403975708)) (node (node (lf 12148170899) (lf 109959619117128) (lf 12148170899) (lf 12148170899)) (node (lf 16040911047) (lf 936849888971980842) (lf 16040911047) (lf 16040911047)) (lf 9329000524) (lf 1008900880974168108))) (node (node (node (lf 1220629) (lf 1080962875072053300) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1117010363385987158) (lf 1581121) (lf 1581121)) (lf 3080313) (lf 963853891597418520)) (node (node (lf 53330676293661) (lf 1080963974583681078) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040730831) (lf 138004682424430) (lf 16040730831) (lf 16040730831)) (lf 3408193) (lf 864776895462899740)) (node (node (lf 26941055131685) (lf 8486403099391829803072) (lf 26941055131685) (lf 26941055131685)) (node (lf 630813) (lf 936825693675978764) (lf 630813) (lf 630813)) (lf 10469851164) (lf 810742499382820908)) (node (node (lf 103915996881045) (lf 9150593976835685220424) (lf 103915996881045) (lf 103915996881045)) (lf 61030076604459) (lf 1117018061242564708) (lf 94566456573996))))))
set_option maxRecDepth 524288 in
private def p20204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6260c48c7302110626242848903120a6408481a5033e2bc45908b09163a2be41408251002e018448b8911120e06745988413082e244c1f5890e833f04240c4848509120a640ac81a515ce2ba42178ae2831304241a58109034606240848151034a2bdc57383ff04a231fa0c4c109033e0624185842c831304240c4834b82a22bb20c4c1090312068e0a88af0831304240d181510311068e08481a503460544573825115e504260848b0302d22b8216cc01d05b104260848c7116490bfe18383e682132c5c17f8887021203dc2268441045e1214244829906950426443810916250bfe58b888716260bfc084434b86e2147a17fcb1506962bea084c4850912221c14c810905fe0d5c1408b1906e616f21abc35916150bfe57b8ae307262bd41408493136104264438357035231642438489006606a40bb817b0212066c572806105fe017a1abc35700b601646294357910e2b7458e825115e22c84244848505322c241408af900c2005c483830b072a0d5c1cb49079212245c5788b2f07160e1c483835712152be658e8b210912121c57c4add910e1224242829916222c4c583842f84a20a04488890905ca24121acc37302d212242268441090a089c14a851e86af0d641ab802c87c3005c03080448313122457b839315ea2b8c2178ae7031203a41f08adc95e712141d3839315ea2bcc571839f128d1b9e366826b0dcd31f60de805e910f059c57242ff86122c520d1c2ff0345147e28f888692a308f4113442f84a2124c4a841a3834610ba1f0c0d919010bb610f827c85d300d4176419d861606720d6c03506060ba20cec1ad07c106260ce8188965b057c5964af995f2065c0c08c7c990700cc0d4817b00260c141764c8189260dcc3a44c7f86e2252a63ec28104a21e4244cc0990671152e2b0854b087d147e28f826704d62542443c899136209b448440c38186039a1f0c3e10841147e4708269110d06860d08c6489a7147c26945078a9a141a63dc109032d31e60368b22831300bc0c48176885b10b420f41a58066069263bc1a104f1144e134828289f71224243819b033206740bd44f38ac213ca268c53d09a112ee28984fb097530de2a98500834b043c0d2817a885f10bc20f44f1986e13c22a9c5550aa531d60eb81ec98e7055c5924c7182d22bb227ec28309fa13c20a3c147044d31be62281ea98db03d4115449988c60e2424c4c6b89de062a634c1d703d5319e6308c6581e209f2631c4590abd034e07780d298c306bc0d0818a98bb076413682548ac715942b18c48896b075c12a84b509e12bfe0268afe87270e4c5704c5980b6314e21083eb083d2c8e07a8b2298a306c40c54b23842a02a2577cc2915dd2c3e13c823704f92c0602d827c8abf311423d418b8426062c57d44b78abe12da26bc4d7086917be60485248317084c2f78b110066069c0bb818b01ea1224243848502c605a40c981a718a117be07a8b0f0696034c1098b011632057c1098b0f16460ffc1b985ee964730a458b434b860e0d2a58dc03505d12c3e1098b14960b0cdc073418b8066069c0bb818b1609136e01a82fb05d1135e17d84d6831700bc07a81a702ee09f40c5821502d5135e01782e886970d2c1cb403b807606d425b84ab8abe135a13bc4ab09b501160178044842706ac244848504ee09e413e821305390a3620b877c84ef03d40ab8afc82bf12242438277161e00bc0af8b1b03560a340c9810f02f50a3658d8b2b051a2c7e1098274808700bc021415f95ee057c5954b0f84ee2c140d08b0f18ba09e2587c27718b22c162448487032e066c01981a7021205ea13bc27716552bfe244848518a509de13b8b23051a09d410a8afe84ef2c1458f827702fe2c3c0af8af698bf03c46054c5d81ea2bfa13bc2770b1d31661468b2a960b00cc62c427795fe2c1413b81ab163509de13b827c98b7159c29bc5610a6d31660d3817681a700c403a80d298af057414e4c55809a1516027827c895f12bc2a24c53809e019c628c29d04f130d60998c26981700c40694b3388b2302a13bc215165509d613b805904e92c1607c80f116660dbc58244ef835e108402d8278896712cc2774113986a13c2088c11102261152627cc3b189b12d42b14c4b88b611e2624c459093130ce61984f0988f11f40f68c458aa2137e2b084de895b154c2568501050512d625a854f08f90cee233833a9887076c1014c4180fe07b261fc45908f930f660e801489fb12d427e4c3b88ca126261cc101050930de25a84fd0509139e2b284e689c3138414284ad0a0130d62b284dc8f9b07540f646ad8fd20dec3e644bf86fa1ab2258c4b1097d30ce2b2854e986312b4275820e8a2b159428a4c2f985a11520e7c55509c107060e781c100bd30b60078011077530ae0d28174864b125421385630aca14fa18fc31f00a20c92614c03506020a9c1764c278482309612c82009847096c2484c2187b60f8c22a4c1f80ae005260ec10b021a115260dc2df00593066185805e8a3b157428e439395e20dcc57a438f8726016c1c742d980d20b640164c17827a04a400a4c1584c61242609c25d0921304623d83c3181f1544293c5610a4d303622c83e7081e302e23d84970a9e30262b28562980f117423e4c0588be11f2601c32d065e0052600c1b308552ffe0ec826704a52ff608781a502892fee18883151481) (ReplayFast.packedGroup 6 0x116466f4d058a82109a505c413082e282a55ac413082e2ad2681c413082e21ea5becb7d0aa1340620b8b3299ff0e2c2b14cfd89460e9a2b2c565022631a267dc41318992586134896099f3070c0cd4cf7999e283a67ac413166533ce264856b092d04ee09d83ce99e3154c61f4cef882a3192676c12f079d33ae2098b9899d321ec20b887e9633119458c44dd80da137265fc461197d32be2528cae85db03d4176450f80ea143a585c2591615339e1358c3a95e709045794c8b84be322a672c01305d1338e183834505a133860d8829899bf158423e4cdd88a608aa66dc065008d33661858cd781f20e5266ac46708ba118c5694cd3962e0f0c1d68a4c99a3333c50684111425333e20a8413141132ee05f82df002d329e1dc8014989b11646264c1b894a10d2591c3df194d0d5e0348c1a821f043c1ab407d80fa302a58ac07516452be612f8af88837098c2518cba8833106402e841a85bb0eac58b84151629007600e82dd0059327e22d83ab193e11ea626cc4d0929333609f816a99970dbc0654cc983660a1a1d2c3a50921130625e84c0820703840814cc7889e0ce2662c32b067100fe0c2803e9987155c23f4cc182de2ffa65fc41507a532f620a826b18c931e663c83c68ac7158c61f4cbb8812124265cc45f0abf157c3e64cb7869e0e5a5ddc4790702153a5bec4df03e12dd65ba8bbb01ba2df25bac0e101ae2dd265ac459092931261348c489967137c0f54cb187560f02640cc8108fd32be12d81c7053932b6205849089cb139458b4cab850613b6281856c89a313442764af9881604e457c82008a1f03bc283c349017e02aa00bc01700c200b215ac2ef05ce0ad4283850e9953307c1624ca786120b12176c1ab05d93296028804f0841328e15082e899430404443c88708fd327e2a8852707813276195847508a9308e2538c2299370eb41e04c9985660f020afc15f035e106a295c48f01d214ac0734c9783be022c1034c9588220ebc2004c9384d60a12648c0230091323e14a81b10851323628485428a5f0eb41e184e589ca14ba645c02f0066102c09c8198991304ac0c84c8782560822642c311084d15ee5cd8c7f0af60ddc2bc4c818aa2137c63a4c7f86fe0de42ea4c79887e138a639c1d5010207b2618c02f006203aa5ccc26d16652de62a884df18d12d8e0b785ad806616b45b180d901ba2e625b1c5ad005e00cc5b180d716f12ede0b7840288d711ac1074b9b84ba2dda1ecc3d908a92e4625784268b8b05bc12b840309ef132427b45ad805e00cc0188b71176e03845c845a38b8a16b413485a28b8b099c13685c496cf0eb41e145b18b622d9a058c053001202c41aa80a896f7117c63945b18b622e6c06e8b7a977330c42b44b6796ce2ee25e3cbc7041d31ce107847d178f12cc2ad4b9384ba03a2265c45f03b207b4265820e96ef00bc01880e896e7038406b8b769623096c5884b67972603845b945b181ae03645b34117870e16c208ac115022e11525e0cbc701b22f025c7c2ef05ee2e3a632c461092d316618482c898a7006c01645638ac6153a627c3ad182130ae1e38c0f981e11ea60cc3ad07892f8e21484af0aad2d2e4438c0480f701ec6054b3180520052128c3b708e611520dac051009e107a0b8c1b504a205c2597c17f02e52c86077807501612c0e1a2830705910c061808b0284e7076c130820281e303c40d38272831f063c031c0630089073e0e78500963b05bc2098be2963309b46274b1787560f0a58ac3d5162710bc2924b1183860a72587c12b04012c2e049824304052c262508490819f01bc0674b078826125a581c2a705892bf624e849089cb13940f54af988a20f3a57bc24304112bd623a834c95e70964099820895e3128c2484ae783aa09ac1074ae384b21242570c1db04092b7612c8202922f12940e5829c9227154423e490b812e0ce2483c3b507660052443cc37050916f604c82068acb075c12b45618aa614e22aec1c3052915560d38c6485a30a7c16882c28a9b008c021454980f6033a2a3c023008914f61dd84548a770b84016453585560aa422a453384c20802298c1db04010b5e16b802c8a57007c02244c780c600840c68044845b03e4295411f82e608b408f4103820600f425b84c68a5706bc60c452983ae094a291c2f70079146e027804d04f10a3e14784908a33004c15f419581ea01b40544191832a123c0c84517835e09e226ec00f00ee080c09f42a5854a2d2a267c01f00910a960b48bd685470a9415184548997139c26e422d8996133a01dc185007508961128447045912d622f84b48a1b1554299450b8aaa145a275c55509d514262aa852889ab158426a44cb8a9a132a25ec54d097914162ae850c8a07141428144f98a0a13e2272c50509c913462918518899b148c28544c98a8e14ea261c5470a6912ae2a38508887f151c29543818aca0e02217c5650a6110b629e84c88703152421f43718a360e021accc61161d0d5e0198c2a809300bc02442eb806a0baa0bdc03302f505d6019817482ef00cc0bb4179806605e2023c02f008d033e01880ce81a300c406840bb817631e21a5c01f00850a6e12d819285270a040da4251895613320d1c01700c2010a0cfc4d10985067614d848d0525062620a8a9a821304240698afd021205a40698ade82ab059c57541098212062457081551605)) (q (ReplayFast.packedGroup 6 0xcb419c49319c4e251c1bb89309c4f0dd41bd892e9c4b05fc29447a78f460dec3d34e23891a03b23c0c26b04d21e02710c26710290c86026832081df03bc0554e1f81de01d40544e1d85d60ecc15083ce834f069c0bd410786720d3c2228453065e300c1af81071c3708ac11380f50155138627081ea9b9301346e4408784c2021a210c1af0841033606680e695cf1194573490192ea099c4804e1984d20a1217dc2fb163537de22c8bc7187d305e0b78df6810f305c70580869c0b11cc70484549127224c7024087810e080a70bc2691105385613389709c270a7c7054e118456383e03c84549c1b021c00a4e0b83ba077c00a4e0784c20ae47034e0983c2078c00a44ef89de0422703c09912dd381648a826d114926c61c48a649347268c1c289b092df325c10381dd002925a64b7841712d12ade04c820886770ca41c5833a8937126c6328a9f070e2ada701c08d0411380618882ce9bff099c327467b8cf61a041c5867c8d131a2433fc3850cfd224e135826911252bd60538af49bfb285c1878a5c9bf713ac2b4407388de37e2038c07100e611526fcc1e3044d37de634826902252de65bc8c3e9beb09a46774a7b88b629ea6f9c4131be309ac5994c7998f207aa6f7c9d906ee27ba6f6c3ad193137ae52e8de986ee2aaa6f3c45908ba2a0a6f2c45908be23fa6f1c38b196937861bb885690d30ddc434406580ca151a343c4110ff519de34383770ced09ee027804d04f5377e0a0822a9bbb0a7c1634ddb875a100219ec38b067937666c884789baf090448b4dd5894e10345714ce199ea35d41328ce09ba7117c6074dd1823a341e683843b1955373e1358282867b0ca419e4dcd809e011225dc41107a50c6625d83189a0b149c6824dcb848a0a5a6e4c051072d36c61ba8db09a2706b46894dc7894a070414e4dc586f622fa6e1c04501d137062388455194f0edc6534d5d9aba0052655ccab078534d62528d3499e333c424c4d279a4e0ce21d0c1b318020e841434dbf824604c400a4dbd8496245a6ddc331076e354a6dcc33104a1330e25d8316995710fc66145098a1236b25ddc45f17752ae613584131955236646c826b15212ad655a8ab9157d36a608e8da89b6f031c0734db58bde2d9a6d9c099040536c61bd87c89b5f0e1c1c48a628cf70e1c1c4867a99e733cc6d6c3ad080514be08e852e9b570dec4ea4da983aa13926d3c5350595369620684909b2711746c9432180b60c826d1c1010c3d35d62098d7899bf35d466f40eb804603aa6d0c4131a15367e23089e09b3b06cc2144d9b885e14fa55cc41115713666245829c9b2f104c2134d9583aa117c1064d93875e104469d4d9188b2117c22d88f89b1f02ac1124d8d876a04941e743038606328a6c5c3af0822100a6c3c45f08ba20326afcd5f067121be6c3886f070a218a6c3c389070e216a6adcd871ab5362602280ec9b0f0dec1ba884c872301441c84d1398522c6c689834c9b0b0c546004d8386f60dd445f4d8183660a0a6bfc377151932d62098cb49afb0dec50d4c41864e10f46204407880e2bf25c8c55706222e421d8c3b5076232a26bdc38b196935e65f18c3e9aef10542134d75987e153c604836d1a8135ce1c584949883310419c4d718fbe1f2e1bb87ca9adf23641bb88c09adb29641bf8768864b0c54230841507120c92608c11d08b230426b5c24d176532ce22c845f11f9311662281f0982330fc6088551087632ca545ca8b06f60dd45184a8b95160ddc51e4d439a861d3a6b2cd671ac935a61bd89d89acf0df46a14d65947a0dfc3a741bf837e05aa6b1c37b06ea28b26b0c37d0f7529066b0837706ea29026b0ca8f06f628d26afc08f06d1357623983b908a929be1c5838714dd356e427837710c93566521837506f628da521ca4306ee2a424c6cd59131a0ddc4d24d5986ea0dec4c54a3994720ddc5434d5785620ce2693c2b1181d337e66f8d268cf30d7c33c4d55875e34ea6a9c47108a935461588d4f80fe0ce26a5cd4b1a9b1cb41bd87529a970dfc1be8a409a9309ac6028d150a9e0e746048c3a8e971d2c1bd837d0e491c166a4898d06fe1c126a4c37b06fa1bfa3a5ca3906fe1d2a6a3cd4714860dfc3aa4d4786f60df43974d4595660dec52546c39a8a213c1bf86c29a8b0dec1be86bc8d8b21441bf86c498b7105c6938c5b18c912b6256847a981f303c64d4d4386ea1d0a156c2ad05d5350620b846109292eee0ea8bba9a7f0e2424a4d3b9a7611f269ec42f0a9d34ee2ab84c307a534e60ea8469070134de1d7841707a534d60e58294995732ac6854d3388e608aa698c11d18df31bc6024d2f87f22122146c28d0efd34b6186840f0869012601080489a570474694c1d503d5349e1d78417080133b60e28192860b06c40c9404380ca010a17dc2fb060a10d2156c2ad19d93496097819299db0a846764c6f83aa31ba67cc25b19f1348e23f855109be31d40f681d5111d2df65be847c9a07340c5994c45988a11fa690c479187e117422f88d69a3f03fc30a4d1d81f6345268dc237044914e612d8b088a1314e42848c9a9a33099c5a54d1781fe34561358b4a9a27016c0544ce580b2016c6724d11801e302a687c49f092134360e2819a9a17119413584968227044c2944d0984d230fc619852898c7318c63a4ce599ca05ea678ccf10ad1341e637847e99bf) (ReplayFast.packedGroup 6 0x1a9275dc35d0f75221e1f080c48a9707642a5439d8ac60e744434eb9823a1a2629384df0d120f0a75bc269187e158c2ad839d0a06386275ac2690931372e0e4829c98f30d1c7424ba990020eec616800501392e8e0eb8c78830b128412c8dca806f00dc0c08ba3030a2ea2759c53505853ac62098dac9d5f099c13689869c5703a400f80e689ef05bc6c54403880613dc1294d5d83b638ac6ae4139920e04e45b24ead84be04e44b74043803e010a755c535058d395e72b83e69137226c1bd8896958326c45604ea9848e380a753c313084d3436204812d1a19399e13380fb16952bde12c8af6846b096472580251ccd02460ed823501220812752c0fb110d3a8e13180e6952311645484ea188fe02d4258855895232a44533c45908ba0d3c5334e9f84be04ac2984e3d862228aa0a3c25903b6392c11881470529385e39e837f14552006008800701391fbe40087ef06261f4a541c38515052aae5468daf1555383e1bc857c9bff03cc6054df7894e097414b4d9f82a60a5269ec7bb06ea1ee2646c3ab191931862088426974b318413c4b6588160f3a2dec2610b79067e2098c8482e72e5462e8173033e032a59ac26d03b237da598c16f1729196e1588e3c8c8704dc04d82068c6718cc32d826b04da190a591c25d05310b5e00c82d6953309647334a2d87be31620e0c4a5038110761ef841c85a70a7c169429385262cd203bc0771c1d27061518b3081ef03dc05541b782fe06da1eec0bf05b10a4e0b48b64820b0a4c140810487b30f741ec42d385a62c8a4b5c3791459126e24b8459093525863af83791531240620481c51d2d18866258d3d0c41227e4b089c0911b2234449889f193e240244fc89f12d6099c47c489391e6270c1338962911b224c4468c9f16df2dbc44e826d12192dbe13582691115223644f826b04d222323c1c7810f061e4413687b28f031e043c782670f3d196e3198dff0cb518ce319864096d7224c480462187560f5a30fc61f06ea18820c0c181030605fc5b7418196d606045d24a8f85520ce2319ca8f0c65354e4078789023a238a673c0691c8130ce1358e16970722f41bf86d496e328041bd89de8bd7118c6cf45db8cba0dec32f45b591520dfc36845ad8656354a2c9c23515c1160e017803101ca160c2c985ac85cb30146198bfe807305bc01a802f006600c401c8b8316e20b9406485b48bb3176c1bb85ec8bab17ac2ec83750ba917ae1bb837b0bd52dd613080991861136626c8ce689fb05bc27e442d96ea10b2300c05500a609e22dbc00d00020afa2aec25b0ab9164e2c9860102de16da74ec0130022079274dc12b1c052bf62048afc9d33117460749479d32251c1be86ee9d330de41ba86f08277102c15e813a9d2f097c095819289db118c135828309da140274ac14307f93a4e1f383fc8d1310ec0f5467b8cf61a243494e9183ae05bc12b4db59b6a2c1a69ac2411a693a3e126855c860b099c5ff828302da0c12746c3ad1d1a11ea038c07100293a362a8854f1a9f303c649c2b11ca11466002851883df353c0f7403b850200ea5cec3770e3d2e5613681d904a52da62098402938f05c46d64531846614c2487c2030912115244fc9c7121e09b444f41a9835205ea285c2fd059113f65ff826709f913b6275850b087b083c21e833e89b313b4649442d96d22e7406c8b9483fb09640fe829c820b041421684d88d570ddc3554175822a05d2745c04d00b60c8a380c0030e013a260ec82549d0f074c12a4e8581ee02ba73ec21f042e06721e5c3cb1cf905c60bf81708e03004415f46d78dae0ddc36946138e9a184c080870881df1c7438a83870e2501d603a80ee8cab02bc056804d000600b2306c3890caa040407f860c8cab195407e87008c2f185c4dc865b01fa1c3a30bc6170eaa03ec3494617820203fc30b4e83802e05aa14dc40905353a0603680ac9cff024c1044dbd84ba36f273ec029027d39ee04c8272892b116c20b84949cf310545cc4c8f882634145b345ef882a2c5c2f7852704ca15046474c8d884e32341e04e779666391c6bc4e759c8e2c1a739c413181e376c17784269c8f09947234e7184e206726bbc3111aed392e12c8e4a9cdf0c443914e6d846e06722f7ccef0bde2c5a735c4a1053939a611c819c9ccf08c46214e4b846214c2264c3ad087e132472583c29877096c0e384a505312ee62328bb9187539962318bb90931398e0638e5a9cc313b470c4e5f84ce396a72ec1d51c71396e0eb82549cb30e6c2134e57881e313272ac451088608aa729c1d70701394626f81d718820e0271fc551056238fa727c2db067139360ec820d84ce0832725cdad023605b40c94e4988aa0cd41034e4783620a52663c40b198e0f3a722c11502f50b7623082dc9c0709847014dd784b2375a721c4a7074d390600c802c9c7f149c1e34b0f84be2c3a6e3c25f092107060e08dc7091e10d271ec11b078d38ee0eb8e398102311a71bc6df1c6b0dfc4634e33870e30ea718c05900b6107a04fc09f045513860eb826909c1245e12e89169c5f09a440c414f829e08ba703c451088608a266ac25d01d92a3e134863094df0af470349b194de26c454749019202273a58dcb1b02110cc619882ae94f7335453d4e2d994a10d20ddc199033606ec0bd4087827a021a715c1db04a1316e1728c5a9c5305fc1414e278572))) (q (q (ReplayFast.packedGroup 6 0x2192256c713186612b4757854f09ce246c67f845f041f07641074cff9d5e154427988bb101230446318e5b0f0a01fc62ec0c71d45246e757854f09ce30cc4418d9510311c4e67f8c5d12361c4c13689d18e3a0dfc4ef47139dd2117c23c85630aa213cc744836f13a21c4a774c71d1d5e0df42a78a0109ce3494743c34f13cd33fe2da8c5d99fe246c743845f0132098423c85510a9e13cc2738ee91b6e3172774cf0504ca3ba45b84f059a4a279c1a78b709d0f33fc48d809904c230cc22f84790aa213cc6db8e8899ff246c45b8e8719fe09947748ef299ff3bcc1a78cfe9d0f30cc45d8c3f0ab6140c2a884f3112a026413085130366039c3c280c71d0e2e7a48dcb89110624ac782891b04ca3ba44324f059256220c619891b92362472781c1c31d0633e2780c4a716453bfe61f854f1812117c58389249db709043a8491b987e153c60485631c660e2c48f834f12353abe23d8c3f08be22ea67fc8bb117222b467f88aa986730cc44a8c331d5e240a5b7c8bb1172225444188ad11560e2c5b74c339db6099c61988ba9dfb04540bc4efb8e02312a388c9d10e212b561d58ad48c1318241bf865c93c705bc6d647b79d862ffc3db816f13c5090e049824297e30cac6e047118e260ddc3884bef8da20df445747158dd20df448f4137826e0dfc1be89d2826f1c541bd8710824f097c19c8e93065e0cb409b812700292e263748b8786fe246238dc71b06f227ca5c2c1d70a5d0bbe5c48b8705e60bbc5c24b8797de0bdc5c34b8997122fcc17a8bf09df3317c5914ef798162e4a4f8c9dd06ee27ca4edc9f106ee276a77ac2b113d731045dd49d593d62752779c8af06f622a2432c865123d3bc64bb837b12f53bbe07582be93fb276c1bd89fc93af275c4fc4a0393ba0dec4ff483d90820dec41e44ad92422814501897d116212b44214eed80ea039a767ce1f01cd36ae04c8ece899b113c22984cc93ef36ac4fb4c7d839231f2775ce8b074d398e0ec826716f51ef62798e6301cd12b6133845f03ae311c25a84ad00fe031c0d98ea30f793ba61208df693d70ddc4f549d186fe0de44e84ee788e20da2772c5411b39275e1bd89d69c1b02547064b91972211e2771c06d015501de03b80aa89770ebc25d418f831e03b2770c4a705393b7e2538edd84ba0a72749cbe3040d371e04c8dc68a1305bc2844e3f818e3b32714c4111b39371e2de8be388a60ce25cfc12b0b792e0e1338e2917fd2dfe22d841117c52c4e04c826116170ce4229820295ef0eac1e08b13197d1d562048dc681d7009c075424384961d44121836506be352c125875104860d5412c8c430eaa117422f8b828eab2bdc098824b0ea2090c1af811b0af61d543a584791c7e312a443c14d1d2521be1bf86f290cb0dec48c424384b2024c1218c4306aa039c0768b21110d1d560ee8b0a88031044149c401084d037614980dd01b22e7a149c29301ae2dfa39ec73d0e660e2c3aa485d90de21744324c87817e195246bc45d11ad312e60183388afb0dec1bf857c886b0c7421a475184be321a373c7510e560df451f46cf8dce1b3c37e485d90ea0e2c42e440185de10022b0cc4b0ac2362a038c01900e13b4e07a80a895a7058c1044ad195a22b4a767c23304e53ace12089169a5b114c196832f1b7e16f2296c3770e8d133675983e6859f119c246848f0a4a14b421784cd15b634b416746118c220d3c76744f184ce13c47664ecb84ce30e2308ced30c2232047654ed786fa3b5a76dcc3312553b6608a81909da70d3c131825f0d8518461a7825f04c61b0c1aa86111da6098c76bc37506f61c8276ac37b0e4d3b4e1be8611869e098c769868106f21842769c263069e020439e83770e453b4637480810c893b2e131834f128d1c0e01781908dff3b2c38183770dfd3b2e1bc837f13151b9e36786e68243048409680148d9f3b2c387826d0d9d388671088288c43116c3104ecf86a6098c6a5475186f60dfc3a84ecd84ce3a22765c26904ce1b92764c0ff1c312f965f48be5084a2fb2378c10101f61bc2763c153034a06423a7c701067103f607e89b50e9e03ec3474e9b81ae38625b7c2690ac5224e5b788929d1f09a472d4e71888e11342298e44893309b424c4d4f875a353a46bc45f08b2235a556c9b1155938f618a8e3c9c232a1c1598a2a986f040461b4d3f88c634fa68fc25b1d1d0b5e06082d68c87097c32143cb848e3a6a086c10d07950a6e0e3829a8197035c0654239847239c253dc47714f530f60f18e10837710240dd4a8f88ba34ea19ec4630679137600184dc94f7116453d43b187660ec2111c29f151d08760128c3c80b30044009821d015202b402c82c10289087610e82230a690a8601182a1057d0a461458291092133762228cdc8cb3025c0448ca681fb196407e81010e15196668f8658986f386461b8c3e861b0c342154ec588123052761c2671a493b0612e8dca9ccb09b40ec8e649d7f08ec6fb4d2583b211aa5f1cbe308f5346e03f8db690d3050c68d485590d22152682c3ab1931301e07d8c07186e386256dc3ab07a52b66205825b0386349256ac45b193e0ac462585511ca2153a272c11d09c92b4656c8ad1082e2b5256cc413082a2b3a569cad315b6104456c4c8d8826341464d4b6d894e2b8a0c0c415191900de01b818116d93af61ae8d3c835706ac0a24d619ac2) (ReplayFast.packedGroup 6 0x11e42a88537189e0eb467a8d7516d209b40b84e75882615042b38e75085133ae36c8d47128e33ac6b24dd38f7a326c6b3c5810e860ddc394458186f20dfc51845758bb231fc2c08dd30ae9169e2ba837d0b4d350e1728ecd04ce346406d8d250d511a3e158847f0aa2149c36c874b0e0a326c6b38d430d1e399c4aa4b23809e013413e8b229cbf33540378b929c67023c7514e2b93663b0c4a94d6391ca0dec4624a399ac628e2686c4131a7d33a6379837d12a5237646e837711912d2e245848d032504f65a588e8825302646e38339027a04a23c6c8fb0f1a05bc448418d99d22152031c18d00c525ae37087650d621c3466086f88f7b1ef41bf896a92df0dd439144d184b6070c26848d588ba117c46a481d91d226dc7318956856f026409382bb056e04ac4b7480d84c60104686477790aa20bc40e877719822032468c45b11a138961208df093eb27d44794e0d819e080a6f8c09904c22c4c1018d6985760adc7054d5d86f6221269ac7d506f61fc2698c95906f624f2695ca291d8624f2486c0950262048c486453390aa04746378c69111d0256130853304120254705490d84c2383470582028db3243436c4d27920a2cc44c946d98da60dec36c4d1d882e37c2468c45d08be2342544c37706f62a2268bc6dd06fe2312077c3f101dd04a60948c0299ff2e546ac4ced88ee03ba641cd1901ae397a519ca2514ba0cf45194c3d987a1cac1bb8744987b0dfc1bc8a32986f0dfc33a8d1d14b92fbe4ca837f0e191fd656288f10fea257c17289be978f37241d34bb991920dfc3704b8790ae0dfc3644b6f857207743e14b4b86f62322480c1331cfd1d563aa890119060422564c6bd06ee1b0254cc37f06f222fa486c37d06fe2302471c8cd06fe1b923d4c7a9138522765648a988f531ea44de8b311219222e44e88e311e618e461b888a95932d2c59a81010c952a6659a895294331b6c1be88e2923b24744a94a1191c60dec4614a078db60dfc4614a059c6209f24fbcabb136e23a43f682e512ad27d64e18ac90fee258c172c16f05c927ce59a895c906720cc1bd882c93df11dc1b441d180a207424f4c021004a03b2439c87306f6214a4f3c35f1abd246e0998530851f070c76f428985120a3a346c26115e1184e1bc837f145d03fe30980fb01fe1a323a6c91b0e992796363837f10a5274661f855b0a061544279826916f23894289498586ee2a8248ec37b12651d3648e874c924304540c9491f86f6288248ec37f1475246e1be8ed49217000c02248b186560d32456ce2b008a2e4a455c21504550e46026839090eb21641bd8874908f006419c473d81021cf210ac1db042a02ac03682028f87026c3e147138e2626ca421c38b18911a161bc8684846308c473d48418576242a3e1c08b00291ef639f83770e4908f62398143047a027c0488d5c8f731c1c38ec379134d027e0f1809e839f31a40e785128e370ddc525471581120052389c37b131d1a960ed8a990d4a01b411546e9987a386a048c13101211a966df8e4a861b116476f8df70362099423c85630aae0e0c257830d1c8519164ec837f0e3117466b489fa8b6b104c75344d184963b82265c2651e0112b6352837f0f69044e077871b01de280c107825d095a129407788b9125228641368a050ba23acc42389f306be28440e58f0109961f0c695816f0225132e2048c1518ce31540c58e2b005a08b417d8392841f1344077c20f099603bc59a8b87166a1ba2077c4cb095a03bc107871d0e261914132871d08be0d7c334891309be31cc2da88488c8b24ac38e81d9069e279c23584e909e63a2406489f48b6b096469a44cb841e16d2077c20f186616d44e884cb187e158c32285510ab613cc2818e8901de03244bc8ec913d1132e2da8c330e2a0d7c265471386fa2802322c9030dd2345c48f44cb92061ba468e8644841f1c4c256820f16e230fc2a78c091de6219413689f70f7a38cc265826d187e1544279883f16f234c4294811b12421ee2265c26d187e153c6048e330aa211644f783ad0996152a3decc3f08b215444fd83ad0a96132c421884089970c9c04c8d26841f1c4c25688ab0996247461f854f09ce117c10788b0899724ac48d826504ba3acc4248e8703b211ac26584e900fe1ef2455c713095a22ec48d82650ac60d3c455838b115924860b6829a923b099448dc1cb1e0122565ba8d2c8e271c4c4588c33166a2252458c91906ee247244ac7151255210e26f84f31a5631a45ca87bb023605b4204826319d91c560ec8b7a8e2730cc45d8883112a1c4c4578c3719e218d41aa88aa8e270d3c5b744ad895a22e450c89f312520764136837513fe0d3c4f286d187162ee2268c929143227cc268837506be27fa268c9851172199c26889e5069e27fc080838709b11346136833d09a23492256c4ad0e261c5436881d91242117c38e8849188e0df40408a0106be19a2368c715117620243688c6317de02041af86348e2b220c40c845f03aa311c38a84b586be3b42256c713095a246c25a88431162248613681d908be2f1c75748b1908621247578dd10a9e1f1427381c313be0dec5008f01069e099469289e6908722ec45b884304ca2024608878503863c04779484391762ccc20988b4896b097450388b1108609b425a8d1b18c5246e4908927110620644958c110f263bfc0e182651e02)) (q (ReplayFast.packedGroup 6 0x8d423f8dc70aa20ac4293898d1516326c0c343c18b021ca212bc09f1d3e0fa41f5847704be055c1f7811304ae2e7c26e809f0256097c1f48e9f07d60fbc0ab8c9704ae081c23b8113173e190c0568169194e0f042ba804f069613ec20243c1823205b461e828311ae11ec2a784e70aa214dc2938dd30f7a0acc2bc8eb1078115d604f825f0256325c1f48e9f07d60fbc0ab82570c86329c056816502d205ec74b8487080b39241f18b3c878334ac4cc425788ee0da4089844708a207cc1e082b10aea101420783e704460b44777805b00f508ae46b84790506156c281822b04ae2fbc6ba8b35122112661a78234880b11fc2a88527080a126464d889316662b2a202c8d7172215e464d8a4b080a230a2bcca59126e2cd4463457585620d3c46b847b0aa2149c6e944dd8aea176463f82b30af10f0622981f30671027e1f4809e8753114c197832d1b7e0812141ca0711c60ea41bf8283112d0ea636a86df0da60acc74c428386fe18dc45e8c07110908ae143822b05050b8e69387a284af1c3c1bf8998846b351c36c87051a2a2cd46a486f10c91027e1f5809e830f35140c3888a8457193c319421593ea061e449889c813f061c1218215030e027c0ed8473048e050c115822701ea2e9404985831da108560c38243030e027c10a835f11aa091c3fa84790aa2149c279823512d63aa432d8b12846b0df440e421586aa061e04f818708e6076c0a182330456095c12c8e4b09ba076c23982330286089c11580f504b208541a781db08e608cc0a18227045603d412c82151b56392c08d82651a8e359422c8b33189e103c2fe823484af061c0ed84730466050c113822b01ea099404f8ba504ae085405586e904c2002403c8de708f2154429383c1054b26fc34b8ea50eb5095e1f782e2830f164c1d4809f1bca11dc23c855109e60a940c3807f0132145c1bf893917721a1459a880312e62b5c75081d902de036e06d8256830f09040c38adc854b15ec152837d0a2e38941b445938752090404f8de5069e11e42a884f3054a0dec1be8517162602e4158811b1856291a28bc6f90eca1b843588b310ed90ea604f8de508f6154429387f507522dd404c8d2d06720ac464d8499893223ea1d4cde508f61544279896b0752228c31f889111fe13561348ea489332b5c59a896c875330dc5f742a58fda2aec4748abf1662255a06fcb751be20da205cc261156d027e06f82a50486076c23982330286089c11580f5013e164c63b80b902d5027e11984730286076c11386010466076c2398143044e08ac07a8ba5013e024411e8dbf194e0aa428b83e6854b037c0ed84730466050c113822b01ea09941f7849907520964725821509ba2ccc67a8563081e08d401a85f106da0a9211ac2350466050c23986a5194e0f0e16083e6875312640ed84730466050c113822b01ea09945d282e300ee02ac1d483b700da09e4570805d023630fc67a85630aa2149c17483c3054a0db454942e383b611cc1198143044e08ac07a8ba518ee146c13c82e300aa0c3224cc1db08e608cc0a18227045603d424c8259042a36ac1a78d468933076c23982330286089c11580f5174a099463b851b04f20154171811b061a01dc10a83a904c232ac235c69913863a943af430d83b611cc1198143045602946dc8dbe85c708cc5708e4102d5037e1f7847702260b8c06f8243061a17141af88d708f2156c281854f1812126444788e711423ad4469430d8486235c1af84790aae12bc18680931d5d0c36475878f1b0a229a06fc2e307de1a8423b811301be11ac12c8241094e0c3426a85a7166a38da2d3c6f706fe24da26accf51c8e35d2235c8d708f2156c28185c50b4e235c23c855b0a062cd44888dcf0f35037e46b85c301be23f44798c0f0566233206fc24108f2153c27380df12e22a040ec846b04ca37dc6b640df8482096423c855109e6135406f8c4f0236309c0c3c44d1ba9037e25387f712c607640b78b7b04ae09946fb82950ebe06c406f81868b87235c23c855b0a0627d42e188fd0c821e3c4538c0f189e06cc158811b050633246e3864f81f61b3a2e1c4790ab6140c2a784e70f661a3c6078c4f0562046c6e385c305ca332437e80fb0c9d1a8617183ef13dd126635089b5133e126448846a1966a35246e787988d1f27342ad85030a9e139c6e787b28b8b30fc2a8853708b233d42098d7511261e0c6d68c4f036605bc0b842e3869e0b8a2d3c88f1c2a1e2a202c89319ea27ca181ce131b810b8e1aa83ef08ee0cac23882e319d609845ba809916262434101820905620edc16081d30236039c0638e1f069a0e0c443814d081e395c6a28d351a6230ac21b85c519650b8e12082e316ea1c1472685a685c711dc12084a904ea0cac23882e304c2026419c8ecf080a04246148303069910161308da485c711fc2a885370a4e09d4195868f14320f042d681091aca1c144a382e3075a3934350840487830ea41db83b907821f0c6ab4a19943233a459a89f49da308cc0498ae102460244601823c9d9304c401382089d670dec4d94e3f9c7e2472757c98d08be11e42a884f31c9a09840738ea79c7e24c2726c45f08f2153c2738e4d128d3a263e18dbf04111a860b786a106fa1e22347c1f30d1e0ce270ac8a10366144a3d9c7b30f3e3b0c3ee4dcf83660a0c6e78e149d0f09a467a4b6988be) (q (ReplayFast.packedGroup 6 0x98c0f488d108f2153c273855109e6137c293847706d6093c42a8d290f9a01fc141811f019b153c28a855109be0cfc6208ddd175e02b406680ae823f05f45118d05023e2ffc4a1436b8a9e139c2ab84ab03d2225404c812b0672027c1588283193e29147008ac485070a0c53c426b905e20dc04a8838816f154426f854f188234e205ac1e9016e02d413588d108f2155c2618e3506fe22f4462809507e22ee2135c0b503d21b5436e86df075e2a3c20b86e4816b09ac05b80b503d2234423c836b071a07a446883f108f2155c261837f17de264404a8988871b0fc42a8837f0a9e139c2ab84c309e6350c1c68939012a24b21c6c67101f6156c2818a4f19921f3a1b5c26b03d223441b58709075e0e321b5c0b5016e09ac0f488d108f20dac1f88479086a155a1b5c55109e61abc66086f484d707a446884790a9e1454273836b04d6267c1a0c43d06820cfc21c8d3b09262732135c1e911a211e42a7826b06fe398c49b436b94f22714141cec312c909ae28a84e70e161cdc21e826b0ed102de23b80b706d1044e4b78720816f02dc1418cec81b7341446340b7816a07a40898ced016e0dac38e88d108f215442938ded0ca611e42a8852719360ac46f683ad09e624142a58327067201fc0ec87a302de036c75040b791a211e42a8854f09ce1564258836b06fe13cc6a1864701f602da1c6cd3b082e1c3a1b5c8d108f215442c08ced08f2153c28a84e70aa2149c1b58d050be10dae1d783990e3e2a3c1a0833f082e0dac1c6851d06e1160629387170eae37b43934435886a12bc2618411012a3674354443588f21544279896a822707a446884790aa2149c0898981138a169c4de411391a211e408985510a4e10d446884790a9e145473380fb12ca25744a18c9f1d420ac419f807f064e0ce221ac69b0cc610d434a41138aa2149c38c87610eb2341439440b5816a0fc42fe81e911a211e42a8852708ee044c2c085c30b8a11ac1bf86190c6218e456a863a8c33234471d88848b8b1adc36e86db15aa1b322e1c8550dbe18f471d888e8b0311dc08985fd03d2234423c854f09ce16042e184790aa213cc2e28cb908ce0a943258c830cad171623c8557098617141d783d68c2b10240cd8af1002e2baa2e2c8370b8a18b22e1c5c3054a17c639a87071d861bca2e1c6bf0d763b0c35c458188f2153c273855109be149c42a85f11972170c2c084348bfb02d423b85d982720da226bc9bb1bda264209cc4090256071412f819b09462bc413a81090eaa135a05ac1390bb204bc0f488d108f215642588557098617f430a8d170976228c40986e10c7e03ec04080b48c2b11e42a784e70aa2137c30a86190c4e31cc34246278e721c3476186f88c3320e4364862f1cce209a30ac4790a9e155c26184bb070220dc31685c50d8d17f646884790aae130c42a85fd0dbe23d447d863d1c7223f421d8cbe8bfb32e403f8cc7056217f430a869d08ce1d9230ac5570956380432245fd8ce6119c39441398bb204bc09c859385720af419b85928273097c64b813901363a4a2f8c7590d2a31cc42a45d988ee07a41fe45c59cce20922e1c76101021a6a1dfcc6f05620efc4f545bf937626fc04a899c8b53104456d45a79a0a264a21acd050ce5090e251843482530964121409f813e2dd4094441d8942347a184c3090839164e6458eac88cf117c72e4139991604e204ac4670975021e043809483d30fbc0f4449988fe153c2738dd10b4e1eb211ace811d9d083e30c8cc10c4d07a61f583e908ee044c1078235093207a42c988f1119e11744618b91082623ca2c9c23508be11fc2bac54f0703139c10841e988fe154426f85270a9e0eb464d8b671bda0a9415881e918820e0422e88bc893308d423b8113041e32e42d4847f0aa2320465c85271bda221211ac043041e126441c8835046a201a24cc47702261264021847f0a9e139c408885f1d86208a24cc47f0aa2149c1078ded00861264107c3e90086215423f854f09ce083c53988ef08ba08460ea8210841f010c1078477022615d442a847f0a9e139c1278dd10b7e164c2d3c78b0fb63b0c3cd459384c601fc2bc458386ee2a9a2bcc0ed01ce005c70f8b3a8aeb215423f855109be149c65c81ed11de10ec64c88c6841f0fbc10744fb86223002235c8111bda202a152c47f0aa2137c29383ad1dea326a11acb691075083e1f584fb046a13ec1f48477041e15d4449846b19ea0a9211ac043046a15e22c0c0810e6e1c2c76186f6846b11fc2a78515046913ee02183e908ee083c27d88548af3348c42a4575875a11fc2a8852709be37b464d82b118822eec54c86d289f7361c23c85510a4e1b146f684dd0d7908d611a808106f21a0a26ec3791099126642b882d101637cc42c42438482240412143c39d0202b40ef8adc813f2dd45374043813e010c12bc24704be04ac73f42358ed21cdc19e8742845719cc1bf86148087027c02183ef0373070c76d824104be026c11a81a51b323a5a0c3c47108a20f0c705417b833606640dc817a8087027c0c38e9f025602e424c809f1d3e061c3a8809b025602e41f483ef08ee0fac0898043046a06c41154235961e04ac0b58017005a32240278e708087027c74f81870ea204ac05c8ec7034a054c1a580431d2e122c5e38234830f027c1f48e9f0256061c12b44059516326c51c4187869e) (ReplayFast.packedGroup 6 0xa9622f80b5054a0d3c38942a588f2154429380b519360ac41eb82b68507062c084420f850602d4178845f08f2156c281855109e6083c1a782a50c46330432542a5854a254c4498c38854b0b941338c390fd1083e22f84790aa213cc152820f069e0ca43bd8cc110410ca66508d491c410bc622f84790aa213cc3d4845f08f215442938c9b05620cac27984df067201fc3e68771102e05bc5ca883a85b70d3c3a54283816a0a0c16d82f1065219bc1a7837b0d150ca605a828305b60bc423b824f06520fac1a7838102020dec68c893287032ac46f98ab2865311dc1fe8611019a046c637885106f60d3c43842f188be11e42a884df0a4e326c1df834f19da37b4314884f0202346440d42db86a202d215bc34f0e090a0e05a83510506117c23c83eb19da0adc41682a5131d0ade2ab84af0aa2149c6f689bf190a104c4e1428388be11e42a885270506135c4bf42838c22117c23c8557098615442938477049e0a0c4c78b67023612ec06689948507184422f84790aae130c2a8852708ee093c141811b08be313c1a78eb2850712ec0668ced1a0a26fa066c1c508120daa05bce290f8d02d605b83f5016902de05b80cd016a0d6c473826b86f6231a066c0cd016e02d41ad86d883d32a6436b40cd819a02dc05a81e911a211e42a8852706b60f5c158821199362842066c0b506b60332077c411192a0bc421340cd816e284405b81e91ac607a446884790aa2149c64d83ad016e033456a8d5d0b49033605b80b503d2234423c8557095e154429b880b07f2100440940b7816a0fd407781e911a211e42a88527019a02dc108826b05060f5a135c0b704220334135871285070ac464d871284d70a944194211816e033407780b503d2234423c854f09ce154426f89bd138a267c10887ad071a0f5c29942118b82139c15b821110a902de06680ef016a07a446884790aa213cc293832904d60a0c1c0851d05b60ebc2a784e7016e3b0c21ac82106ea207a1c0c09904c20f5c1588c9b1c7e039a141c28319360e0415883d684d70ca406680ef016a07a4468826316ee0adc16d847904d60ebc05b8d5a84d711e42a7826b054a21ca1ebc89511310e361588c9f148a0dec715434184ce3282194c0cd15150ade13182b681df02d4077835b0e0903be05a81e901de234423c854f09ce0d6c194433f867e0dfc1bc866a867f183c1bb860a81df0d6c077873306f61c7a194cec3128d03be1bf837d143903361ad80b583d2234423c85570986033405a88b3116a33b41f884bb116d02d6077838d0169036e293846a816b03bc06680b503d2234423c8557095e12ac45080db06521e2c19f83f111f50cfe6ce841511f90ca62d5811f07e20ac447d8e01118d036e46880db08f103be06681e911a211e42a8852701de23d446884790aae12bc1f888f7118a321420988f8823f102c0978b65198e36341d980970e2903be47a88ed1bda231206dc5510a4e036c47740cd816a07a446884790aa214dc07780cd023e0ca441589810f4225fc152897d07e2260c27b8902865307a405a80ef019a047c468847906520cfc67683d707e2155c257834087af153c273855109e61eda1a0c7931c52249a19fc8d108f2153c273855109e61edc492411f813e33b2066c0b503d2234423c854f019a0cfc08f84b10681047e23c85510a4e225404c809f06720ac464d89bb075e34ec20b89c2819b033408f838d875e07a446883d687030a943bb42838fb233044a0411f819a03bc05a81e911a211e408f851d07e211e42a783810aae12bc43d877d18020c44429426b870221da08fc54f09ce154429388950132027c19c82b119360e32066c0ef016a07a446884790a9e139c2a884f308ee047c12788551972126403f80cd07e2153c2738a731d862572066c557095e0ff471382c704d60da45d780cd015e3a142468eea84d71f6c53e84fb1445047e44a809904c20ce41588283013e039c64f80c71d9a257204fc133013d03be05a81e911a211e42a784e7023e03bc1358211105509ae095809f19d903be08f80b503d2234423c854f08ee09ac07782630ab6140c2ab84c30aa213cc4688ced025e102c04f8305065212ec49343298aea2112135c4e7181207a423b8a0904d6176442a8ae7142509ae5078cbd1425047e0f488d108f21544293854f023e0cfc13583f1065226746f6898886830e0441b426b83d2234423c8557098602d408f833f08ee0d042ba826a8683155c26185510a4e2dd404c812b0bb2049c04f82b1193616fa19fc8d108f2153c28a84e7133e0d044e2411f816a098c0f488d108f2153c28a84e70aae12bc26185510a4e11dc08f8435049e10e40e283f10b021564194c51509ce0cfc21e83290a3d16062a884df1a52046c30a83688ab3217c6f6884a8a3b11e42a784e70a3a3b0c2ba88248a3b21841528a70887310e40f4811f11a212c61d783d788f2155c26183d6887307a423b88d108f215442938557098612bc2a784e70a2a02d408f8435049e15d443d885311a211e42a885271bda098c2a784e70aae12bc188842b03620e34097840b06d510d644a80990256176419c809f0562326c1c68435012a257c133843c886b29d450f841119090e365388ec312b5047e05a826303d2234423c855109be11dc08f8409038a176412788551a52046c1b5c19303362ff4741411f816a))))) (q (q (q (ReplayFast.packedGroup 6 0x9641018129033a382c0ef8ed3031d06ae6eb8241096207740fc816b0a0a06ac0ce45059bae12c4120809b0af6382c0a384db85822d4a258c08b013615ec0a38c3517e20ff221cc471194e0f9a1dfcec91c250bae7808ae909763142122cd1300220baa116c4b1166d06861168c1a831f111c0c382c119b222c20bbc0f91dd5051e0a38177094209641228099040611345718b131d92063c2824177828e096412083bf1dbe37dc04c8e7b0342039a08cc177023110ce50a89dd062627fa0a3c241028d0f2e332865d0626197a0a3c12904b2051c24c81c907fe14141b441b98a3e1a44188866c828f151421c816b028e30942268b6d086606e420683e91ace0f2c53d84db08f115160a38259094e054c14e453385de295a21cc14704b2129c62b41b9825206e20a3c129028e0da21a0c439068111ae705846a8a3f0c3c18a86748a3b28344f0838b13d9141612c82451cd513762e785c70b5e16342bb80390b95136e2ab84c304d5135e2a28322874b10341d244bf88e6254225dc1af140910e6668843889632d340c18b448797051c12083ca8933314c016809b04110ffe2538dca87970efc25382590796059c14e42af89b60aba1e5c3bf094e2bac571812903722d4c20683e918b22b445ad43c397ee2fcc1ff8bde877f04a41b44185877e0f2a0a3c18502520fb4122814702520f0c1c682c9175d0ede22883b7077211ae3e18202887b118c69b44399416285a200c30f14b50f2e5368abf07162aaa1dfcdaf15062aaa1c6c05d16010e061e68b6f18490dc63b383791549051e23781db1c9612841228259028e09c40a688aa86d72c0c157434b8b262be21a0ccf714250ca65da8bb1084a2eaa152c9071c123272135c26b05e20b9c1528d3706f21cba193ca1b06f21c7a182ca89145e0dd451d42f186ee0dfc3a48d370e810b9e309872685cb15f408982e386fa0de451542b78652025450e42a5946e34dc5174287850e0dfc35542878d4e0de43e440c3850e0dfc0614287925e0de4375426b88ba299c1bc8b9c84af21bc499421586e21414173420f84a2329c702420d88ba35520c6ce8f1d3631d2043c18d010d027e08d8d06810f055404f835f010e2a2a0ccc033005e066209ec5491c1903fe028834a810f027c1af808681870ddc3774087813e04f410680ff010e083409e80430609021e22f847b0aa213cc04382611d4e030a07fc13d041a027c04980ff041e095c67482e5097e1fa2107c45f08f615441d68c0f05620ce44a383270a9503fe22f813d041a03fc107809f0796083207fcc0f01fe313a108c211159108360c68d5b013e0d7c09e893108be11ec0ea854f09ce0832108c37f09b9083e48e82e50d5906361af809e827b027c1af898c81ff046c1588dc681fb0ddc31440db84ea2c92043cb1316ea0ae404340b5812e0224483409f816a03f404f826b069e239a04fc13d01fa1b6405a834f01fa036c1eb82b1013e11fc2a885270421036e09e80db01fe03f405a889b06a211fc2ad85030aae12bc0c68815101e3adc402418d831a083c3c4888913a223aa107c20f0c6a361430d420f820232846648780831b1e344488d0911fd05566c18d6e81b702d41a783f101b503fe07f813d869e02d207fc0b50c2203f407f847f0aae12bc23b824f01b604bc20583e907ea0dac0d8813d16fe10ac45988e5061e231206dc0b501fa2844195847f0aa2137c2938c9b05620ce41a8807f19da37b406d88c118ea357207fc34f07d611dc1f8847f0aa2149c308821502362d9c44540fd816a0d3c07f82a502aa03f468c828682ab0a9407f845f08f215442798527016a0554021820e82ab055415280ff08be11e42ad85030aa213cc26f80b510aa06346944155854a03fc22f84790aa213cc15b8043013e02640aa8c5d1d990ade05a861101fe117c23c855109be11dc12788550f9a01fc1a88578854b03fc05a834f136a0dec4c942878dee0df44aa420f813e0d3c1078695155e0d044ae420f87ae026413082b101ce32c40638ecd12c906361a7818d170625541bd8936831b1fac3128ecb0f3505561eb82b112ba327c4b240ff81fe010c0aa80b5054a0d3c18240ff82aa083c05a82a501fe0b8c1f4845f08f2156c281854f1812154423b824f083206346f9834f0c2e33243438bc481ff083c0aa82a501fe02d20c6c4df031a0bc41bf82b681ff117c23c85570986184423b812f07d20854205855b0a06093c1a7838106a20dac25d81b101fe0a1a1c0c34f0dcd0ade3e6872b010219d2152c155056e02d20aac20f013e0a9417180b502aa0d3c22f84790aa213cc1c08df31a6a3304698438193ee35241bd8a5c831b0634685887e854b083c04f82a486530c5463042a5816a0d3c171815508be11e42a884f3041e02d41a883e908be0a941bd89b7156a2e444bd415588ee093c05a8611041e102c09783f507d20dac0aa82e3182a0d3c25442e387e2083a152c2e31331085612783f90199083e05a834f041e010c1528215060b351c68e874c842b0a9460285510a4e0c1405a83d7069e0ac464d8214860b02d418282db08be11e42a88527016a0f5c1a782b108090c1622f84790aae130c2a88527016a010c64d82b107ae0d3c18286e70b521d32182c0b5054a117c23c85510a4e326c158834f07ae156c28184f30256097c2048305128d0bc63b68d1d0ec5) (ReplayFast.packedGroup 6 0xdec4cc8267119901266a58d470db22cd44a3402b809200ac13080c106be0d94120404980aa0ac408b8049018200ac13a848d07ee0fc444681ad069e2d4416c8bc7003906f64e0820480ab01241fb8055018200ac13a8261037a021c018802f16d616c42c34055835a045c015835d0182123c024835b013609d4246808716d607441a7805516b9074667381671c5a00b20d6c0c1005601241fb82ae822f0fac024c04906c2030413a81fd07de012202acb030a160e9a024c04906ba0154060827503f90156060802b00920fb412f8055022e07fc091813302620d7c625834f0e0200ac0ff81310246312c15881330236098406081ac80ab021c02a80570401045e02483ed0182045c0438b6b04ea0cdc1a7820506be077c0568bac822f00ac02483ed091a03041a781d10136024c08b8259005907465f18204837b0ea419c4049818200ac130825f03a204cc0ff8123026207d40fb848900920afc151848107f90126024833918960cb4197832b01a2015c1658163037907de060808704c20fb46a541d1818200ac12f826105820fb40fb820508a6077c20c831f04ea0ce41a983651922377405680d1071e2cec0b381d1085a1b3a0fbc1f905c6030416083ed08320c7c13a81f700260b1c17741f7805607e404d82e30182022c0fb82c107da106418f82750912120415382ef96ba059c1c781d083f300ac060826103f10b8e1a982c1818200ac157c26104810a9e29a8c1f1b4d09ee67e8dc91bfe14aa12ccce7178d080e0ef8258805700ac6d9802b04062dd44864201883e0802101c02b04061d440ef800704b3039c0768045009a302a101c0990055080601982750c0616542dc86070c0a2dac58e414792d225d2046c9591372099c475402b80560d7c046414597f610ca046c02b011a0d946a5408d8056024c73f813302360d5446b8b0b056230ac3a5402b80560fe4015836106b60232029ca5b144e232c3e98a5f132e06cc276402b828a00ac0b182008057051424c8053069e01a4015813d9b9233f2015c14515a6051424c80690182005c025802b1c16013409e805300ce014419b827b06ba013c10182a7083e021c5b58be917ca051c3b5420384f62f9c06186ff04ce07a20fec419010e2dac5688bec835b02b413a81ad16d62eb20d6c8d718561ef20a2c05306ba030408bc08704ea03fe5b58b50816302c41d381ad06d502c628582ae80a7030407f804b0c021264058805700a60e545a88bb30b4616cc08b85ba81ff05143a88b0f03ba1f0c226812b08a6111c0fe820305c61d441a5833704b20d4c0608b5305820fb407f82c885c7080c18f42c184ea2d443678b53054e0bbc171425986d2136c1fe418386a6352a0a2c1830289051e0a38b8f17822e320c1c3f7018209020a2c18302c60512120c0871a95060e0a28123026204cc0608183167508262368ee683f31b3c1bc837d11b21c120c1c46b002209d405680a906a6016c2548b1b1b4905161008c970412026c0608087028a126402680a903060fcc6a54183802e113422984471dfa03040da806700d2060c13a81b507fa0d4c1c881d1006e1e0a0c1c183048107465f2818517d5060e0ac8186828b082419b820108a6111c0ee8c971d1211440608087028a0fa41f9841906d22b445da834903f1051610081dd03a205ac0c183fd028a0d4c02e82c916a5060e0c18b5283a303045a9825907fa0d4c164805d03a109665a982c104830fb41b4420382560fac06641fd8932005c033804f00e106f613a842d0d9e2d720cac3f706d105d65688bf882b71cb40a3c37914690306060835b0041030612080c100420964101857b08a635a419c40c180420fe404c80c0825305740ce40c180420d8412080c104ca352c3738d4719ea2a2a060c19d0362018a05cc195071a335c1a640a393622b045568385150902361f786e71a9605546a389471cf20c12031cd650dce352c6ba8d468043018c2268485004209641208c270406056c0fe40638482018a038ce450321018e010806302c6392a031cdd700c6008412c857b186a04cc579844708a2077403880c1003200b415c81c91b320f3a031c063025200840ad801b005a31540ce4063828e0d4c2bd8c25004209641048019028e05640b383fd030e06740d7827d009a03040164021804208c40ba4021804205d4120812b017100860ba8259048236cc03181750482051c12c81bd011a380c062819d053a388c05180211b9a09f20dec1df088e15ec0ba8241028e096404c8b13077e039c70f81ab9bfe22c20c7c3150745018e0c781750482096404c8b131d92018c076418f848202e40bac175069e051a0bac24115d605d20c1c3e502d505d60a3835302ea096448d8dd707fa3a7c12c891b1c96046c0a3830d09ba010c30286030c0e17fc5fd8c8e82eb05d41a9814682eb063c0ae8147065606ac1988301031e070c0e48047037a15ec0d88dd7063e090412c8c25088e0efc1848175030627f41a084290a86154c6ec843317ed060e1c0853315a20f0c5e68be11716060c3f743819bb2155c25786e708560c547078e3c866309040c781ab1bae051c19581290af609640ae83fd041230941c0809b088e114470581f9848a0cc20d5c57b0482051c12c81ab05820edc2d681df03ba3a220d5c24116a5063e6eb8241028e06ac57983fd04b20824098857b029a)) (q (ReplayFast.packedGroup 6 0xc9c042872f1bc61c82042c37906be0212049cd210aae12bc1bb871106fe1d0c0cf8748811b0d6c04640918822362c106842910961f1c45e817f18dd02366c8834f01171c4404583c105ce364c193408b86fe0ddc5c8874108221d0a042c8bf109a119c33540658df20dfc49c40558faa26645298e2914b101264c58d7b1311010e3ca837f0d4500e61518037983a14f2015c03906a600ac01c8471018200dc11981db0286089c02186010056076c06084710466050c1138d33014e2e94052809b17e1010e060802b007211c401b81db0466050c1138d33014e2e9474f804304e62b8418685870b2a16e45b18602807300ac1f680490056030401c803703b611cc0a18d33097e02843008ba504f208f402e81af00c900e601c804901be061c01cc35f006e0304015847303b601240a182271a6603d45d283e90dd2386c77183b90012000c05e402b809200e46d5802a80a7052c08c802c8097012c01640398072010c1a7818280730124015803908de01540ed808b0126386c0a68049005600e423780550126076c0458e1b0282026c2988489054e05645a940398086014c0608043010a04cc02a8093009200ac74f809b0072048c601808b1b7e046c0ed810f1a96023425183370122053470d4091888602c2046c12b0272149c2a08ad10119021604283f900aa024c1b480c1008601240158e9f0072015404d808507e2043c04880930a62123c2678113005a03ec064410f82561c44159815a81f7043c11682868193015419a8093013601240158531091e044c016848d0116076c74f8e1b0886045c05887c281230cdc02a408580920154021808501f62902042c02b0a62123c04d808b00863a7c01c890702f10156024802b03b603046218ae10912048c099813100aa11bc0a682270c02032202ac04900562b84621805500863a7c01c81330262048c24481db18960324158845707f21ef4388811b02721494217809102ba021416782f114a104ae0da812a80ab0304021804900562b8409986ff15a210641fe835b06c6028c1c7867700aa2f220dac89f159906b618a8e6e8073180c2c385b90b2a179401c85f6830f010c6a54179866e0f3a0abc15b06fe14b209cc3c518320eac56740bd86b63bea048ca2706ee2992042cacf14fe0b3c658404380863a7c01b406383720f2a021c043006e246c247813303b608cc57080c102720f3c6c684430766018c0488085002a180405e822880c7010c09980370466246c24781391b1a0f3c1fa8ae10766026c04580628273010c099803704660cdc57040638f860ec4025802d16a5010e02183eb00c5046628d8226822f06fc08c4113839a045a031c0370092018c1a783551cf603041a88d470e963594382813708b2303c1598947067e135408940638182012401b8a7b0272018c23c8557098615442938e7b00860fe43de826b045619140bc8157132505e61bf8d050ec1055e52c8a230e52301c49b40639cf6351c6b28063082e0c1209cc0370092024c570811b1cf60d7c3a58c4f1ac9018e53d847708f2153c60489471ab21bfc134849a8087010c01b80491cf6030423b8139187a1bfc14381b3069e018a09cc47714f611e42ab8c3d0dfe0a1c26184af03663004031835b0e2209ac18883c081f70d6c1fe40c98752312c4878c2d037902361438c3d1b3a1bfa032c3ef099901261198037806e0fc40244055820203ec3a94049818201240158249010e2daa024c157018200dc09c80370056030413a81570092015401b826102ae0d6c1a7809907ae03b4380806504f50156638868c809300ac1248187011a05e402a802b0492061c0ab80490b0a03ec14284f10a0203242758d25069e29920bcc1870056091c124857280ab055c01b80c1027203040158249030e229448a89cf02ae015427a84eb1a4a0d3c4d04157818200ac12480870bf603040158249010e0dec1ba8a3482572b1c5248ac3159a316c54b4117994a090a01bc0c104ea00ac124808716d6045c1f48036822f2b4408b4037806e0304043802b04922b4413a8b6b022f10640b48b5e80f705c4214407188c2105467783ab0ad214341ea403787de00da02ac087139622943d88b311229014e1ad8d4a80931bec1bf893a806f00ac12483fd005605a40248053006e04ac1308055040e111c01584511862055c07680411c260f9c718807b01cd015604c803680a7012401b82610056058404c8055040d01261eb8037809200ac1238249018205940b08157022e09d40c38b6b15da06b41588333006e103c1ec8e31036a07742a481a90a9a32242d883710df61d7428486b2806f06b413a8b6b15da0d3c19987010a3216dc05680d100a6097c6488179006e0a1a029cb6b04ea081c223845107ce0b44709805d004601c42d8852d00a506b613a8b6b15da0d3c19c8e93091a06b41ef8b5c835b113c22284cd07ce0c1c17e83a6830f0304043411780560584060824903e607ec13a808716d62bb45ae83db07c63922046c6e306fe232a024c02b049201241fe405584c2023410140498056092406082af005605840ab80c10492091c024889506d2015464b80991b8e2dd42de844d03a6111c2288a4108fe154427980e7018e09546988c0d011a0c0a02ac09906d23b3c5b580990b7a111c6e38b7500aa061c046c02301d9015620782d311620e0c626808d1a62) (ReplayFast.packedGroup 6 0x10c460941339ba21ffa08ccdd10f1d03de0158211013f027c046c02b011a01544b0808d00aa03dc021898f10a21c9461f813304ad03de046805512c203dc02a808d02320dfc39a845d08f6153c60487350de6210c39f41338aa2156c26f84f30a06063208cc08d00aa0b6a07bc04300aa02343dc40a782860eea046c02b008602340538d47187e15442ad86c30e0a251c26f84f30a0609a40c6839d0e45029e04680a710b21cbc49e81d701ee11741a78a2881ef311c0408678814f02340218c3f0ab6140c2a884f309be153c22c811906f203dc053818d125d029e1af80a682331ca435e8d4f0dd503de416890518c602041af8652814f206c26a8628811b0dfc046857f181e117422c8d47069e1cea046c2b30afa0d6c388404385ca0d7c02180550f79021611b814310d237e407b40438086021402a8477014e0d6c04640a78232029c6e887d506fe1ad2053c0851c96029a098c415151d04660428e4b0421023611b84a704b6070c2ae83ff011a3a540b5408d8386068c0168191000a069a021c0550f7a04c40428e4b069e0fac046835b14f6010c08c89128087304425681330f9e2b540214133987e15442938c1106fe34143574131810a392c1a7808d06b6029c431845d017b11e41f581190aa1023611b8cae810b0d7c02a87bd011a015405e834f06b600ac04240cd8056084205ec0cd1bca11e42a8852709be04c464d813306b602f2099c675119231cc39541318d3a1d9463988fa819b00ac5c340bd856633b2053cc3f0aa20a1c75c8210811b0fac02a80bd0536096c1fc84d1019a04c42078d9109a2096c0e58479011a099461d408d8aa213cc26f85270aae05b4204802b1666023405384c90a5225c2098c25b0812072c253829903160a2207dc35501f504ae1098151163e2baa07dc36513cd03be2458176817b015407783f901f600ac05e41198a4e04aa07dc74b1b2211e42a88527023203ea077c05506b600ac3de8d9108f2154429380ef025704ac75c80fa8257216443e8d05109104666c884790aa200ac08c40fb8ff603ec3e241199d721b0a07dcd050fa9029e01580a710f903be14387bd1822084205ec74b050e304436140a7805621646828d2e811b1a643af887918e623ca023ccdb0122011a031c119022d01561f48049811a0124498808b131a09a46ac404986b6018c1f8808d00aa102c1318199014e0ac41a78a7b08f615442ab854f0a6e12ac26184af1812145405e804901f603bc09940fb9426380452c4049811a29ec23d85570986153c6048515017a29ec23d854f1812155c257806304c6102c04680fb196a35d420981b1032605b42b0851d190a01240988a2081f711ec2a785150aae12bc09540bd94f6052c6f4813901f60ddc05e40fb94fa2a8c42189c880ab0fc4046802b069e29ec23d85510aae14dc26184af029a015453d847b0a9e14542ab84af098604ac67d841302b603ec0cf851c82b70ebc1e940df86da085202ac0df00aa03be0778984825737bc0958c8506ee06220a6cdeb02960ddc54e8d371545052e52e8a551a6e293a09cc94512ce0cec4a6406387ea018a099ca29012a294a098c935108628ba095ca4d14620cec511411390fe1a7c71d897281f71f3c49a885313a2264205ac44f016a0ce2047c8550efe13dc414408d87ea023c0e1808d07d211fc2a885371ab22a2c1828931082e0ebc5db80fa8127025c076408d82260fc4047808d012608dc0e48df70247045c138811998be031648580c4822f0974456411387d2018a048c4a7074e0d3c6e4408f87d20234031825d0122102c0c9819b034a08dc0b580170472023c73480e71a22069a048c06308ee02340898117091612142ea8091079e113c1d983391abe025c04482a48123024424282bd057238241e48c9d06d1024612e808f01da0f840484117822e018c046811304ba0a54132808b95163564680830480c70464015808b07e211fc2ab84af0d861b9c6b281371a8e251c2098459084e018c71d81ac81170d3c53d83f1011630f208cc3f106be0d5453d84790aae153c26184af18121b9c6b281371a8e15f420982b7144234fc51d4117846e0232089c2371dbd031672f8ef6812308dc0b58e7d018902360488155012202341f88087094e097446e811706ee044a08bc8c719c22332089c8db19c22382087c80b06f6203a048c091021e021c56c816d08be11ec2a884f319fe24c2087c091011a021c12e802b08be356c23d855f0aa22a2c498807f09e603ec6db8e9081f736c46b840c990b213ec424409187e2024420580871c3a308c08484bb0183070c0c540918192117c06084790aae12bc2a8853700560d3c06f80fb01220fa452940fb8aae12bc2a8853706ee03bc1f48aa081bf160c52c40c9811a0304043825d094e338422f84790a9e14541a7835b1bde0324518833d144503261bb8b91082a0fa454d40c187e237ac1f8845f08f2153c28a855709860d3c519837715460fa405ecd37153902c61f4887c814f2d9405a8cc68143019c0cd409b90920c4442c408d8136021c04683f101261b9a04dc087011a0fa456c83f1012605b46b285610e99024e0e183e90816308c70e8419050502361f8808d0dce33ac046c02b011a024c42b88c90e56119c1af8674812702346f284790aa213cc1bf8516811b0fa404640859a42153c60480930782))) (q (q (ReplayFast.packedGroup 6 0x2f4c29184b9097a020a04ecc2917a901a6015809c80cf0b545ea403f807a2f5416b8b4680772f0c5d3803b168e143c5ea403b968e02cc01e803f0076000c29d403b85c22e8401e8bbf01ae314c00b8bcb1702059c5e7803b17a203d42838bd4807f02cc5a380190a7600f6033817d17b62f0c0348bd9073e00fc0bc83170a2212dc01e80d917422f0c02680ce81b301a45ec817d17b62f0c1cf803f01c205fc5e980d9198600f20bfc2f71986148a0becdc9068e2e9a0bcc06905f22f62033cb8100c22d1a01fcbd5059a00fc0338a2c807f2f540288bdd007e2f4c168806786922e9a01fc17917b601a45ec8b4700ce01845e78b811786109417b803f073e0c620bccbd5059a01440268345058600445a38507174d03660348bd900a20bcc6518bd6807f00fc0b18bca80d301a45a340cf81aa03640678bbe82ef05bc2098253080613e421b856d160d05d62098e5919690576234841104da125c2b4850d0b5103061f683f7083a106406041538232159a0a8c19b02ce0594575412b889a1104060818b174a09d4095816518d9053e6728c0a824f0264093407b960e15ac2578cf300f636d20a6c2371621050654f837714a104f623184131ae504a60158854824700547048dde8227099420e410786a61722082ce611d6903960478c6e815704bc02a40a3823a31a4271843f162d024675c8ee4811f046c02a404b8002012a045c47b187e116c50640759c5e20aa039c44308a2053c703406f8cb20ce2036c04f010d01ae5aa8b5906e62d0202cc24b162101261b483ed00920da40a8804700b20da40d6804d0a3601ca02cc04700920da45a982c900ba016c13c8072809306540248141008e050c1b4815902a601ac0368089012e005406a817d08de0e3c20c8b5316862d3c29a805904322d445da8bb30502041424989a280db098c7768b3a80d705640a1806b10020b1c5a9406b871e2d0c59c861716b2217433d860d0e7901260a183fd08de056402484531d562d4a024c14307fa11bc02382e5009205040a9815900d6025c00a8b53169e14d402c8b4304322eb4140898c80d70ce40358547009a05fa035c0e500ea2cea024c1e3185d011e02183f500860fc411b80470086063403583e9009229ec11b811b026a05741e68edf020e01fc094847904ca154426f853703e221546818113011e21f2023c047008501ae11b8043008e063409181870085011e1f98368808700941ad8046804b011c1f7806b008e022c11b80851c9e0094138806f05c9009611b81c90386089403a806d004a097404b8dc2804b0fec6a5809d004a010a045c15300d50216222814c80d739b4132804707f608dc1fc806a80f3374443a406b811610641c780a302e9017e0468d4a808f017c0428237008e06140a1827100d633740d68069012101ae25380ab000600b40348bc680bf021411b804708e606142538b1107d6050c138805f051631f40358e5500f20e941d3407986160bfa035c08504e202ac03c8ee30e9d017e11b84a7162211cc09c814302d604fc0018178808f02140c28177008e059c023823704e209bc03e83fd00be01a409e404784e209bc11b81a3094e2c4403e8edf07fa017c18e804700d506be0468156810b0614253823702ee06740e581af08e6050c04288691bf20e9c74580aa835f08dc0ce81a383960ff20c2c36902ef0d7411b846f07ee0fb4250817704e2068c1728c1300ee06bc0e1831f08320e3c5ed8329030906be1fb840c835b00b400e8846834708dc25081531dba0b920bbc23702ee0b9206ec0dd177a03745b98b9683431284062418d881604bc56c81a51e05062620c818a8227044c3b6405f80be0c6c0d08cfc830f0fcc0ab41839002088a03bc077185a02aa0bfc70102f302ac59d41778942056c12e8d9f00e501f6245848f053901be12e81c3039205dc03e8c5f00de21046c440eb812e03ac19c417783860724295829080e701cc6c7415b84ba09c414b4123894e37dc760812282a311bc0a6c44f08a61ba2049c1e300da024a0a5c7c5023a21220a2c145157a100450a4093828634ca020c041012500ce01987028273003c0f081411c3504ce0c981a502d5046626f84f30179013e015804e822f1294762410f856a376a079c07d067103160e1825d04960a7205ecc751a36396a027c04f1ab2031405e837b06ea22fc079892e818b02f41bd880b1036031458c40f3987e153c2738118817b013c2eb80bd009e043c08b80f3187e153c27388e712aa04661368d94822f35fc51f410f809e1672079cc3f0aae12bc2a8853708b239ca062c38706f62132027c35b009e070c05e80f71e020e3408780f9196d02ee05d8b1501cd013e1ad80f7094e02f402781c9022e018c0798eea80c7045c0628c0a809f03dc05e8f01021e03e413e804f00c5043e1c684a71c863bac26b40bd81ee12940e580bd08123b1417d8139021102f605e810f0232117c43a81331ba23a343cf411982322052087c3f9077a02f4676814d021e0fac5cc8c3f0aa213cc22c814b18223a3456a87f882972154598828c821f30fc2a884df021e052c634414d987e1544293843518221e6c6f6879482970ef40878d5306f630443c340bd81ee072c2528f01017a3b1409cc18b071a0fac21040bd82720d6c1a788d7017904e607b81cb1e0209942528b330ac6103c1c1818b1c86) (ReplayFast.packedGroup 6 0x56308801f005e038c01380150052021c13a805d16d62c9202ec031005e025c0448ca708e20264071801f065616b40f2810b1db100a60ce807d017d005600a803106a200a401cc11f07f900a619b802e804f0d5400f8187005e038c0e1819106aa007c0c3802f01c6070c30885550532122c0b08cf8802b0714017840901c618440cd8089004e065c02f801f01e200e41aa849d030e121408d80f1012e022401880150132031c043816d1d3a06a45b58dbb00522fb201ccc15029e0422017c02f0072004402e805f894a071c77c405d86560ce401c829f057200441a88353069e007c1fe83551c3e08240d5403986a20cac19c8353069e0d5400f8041057e0fc4097831f0816387c30880550142051459f402f803e0d44308835306aa061c70f80ed002e2cea013cc7b0335007e1a8802f06a6017401c801f00d2045c1fe401f803e05841958475004e00bc00f805d06aa006c64e80370556058c5a9403980ba0d5400f802f004e11d4195805f00e6327401c802b17520ce2039c47502c2006e00d8aea80bf0174010805f00d312140a6405f86aa007c017802708ea0cac64e80391752331202ec01f025a0cac013805d04a211d400f8355005e184415f8339039208745bb806880bb007c0b1816115d5007e1aa8351003d008e0d38b4a803f017400f802f0c220cac01184870672054402f82a102122e9409583eb1c61017e24381c30326066c0d2801715c9008e00f832b0672009c02e8251005e0afc0118611069e0d4c076805e80bb1844013801f005e0d4c19583fd081207140c9819b002e01745758339046e0a8408484ef0255017623a832b193a04541dd82a30671007e0178353003e10241fe814300ba007c1958027090e0d3c1a98073193a0f64052801902d2012c0498438814b06e4019865900bd0176017801f06a60172039c32b004e00bc00f848706a6308402ec40907f9007e308805d000a007a02ec02f004e11d419580cf193a034402e8111014d0176068805d0c22066400a808903a1017606e80a508ea009c11780cf193a0344308832b07720454162819300ba016c039827881bb029423a8027045e033c64e8e5501a218441a7802f06a60cac45880f909220a242548133022a0372099c3eb0775034601380cf193a0294308847500260aac458849101a23954117828901f2069c06ecc77169503460678027014a32741a783530c2212440d280d11695033e052861101422b7a052c1bf012e0d2430880a1014a085c5a440a5814a18440cc802f06a6009c1958aeb041e0ff40e28132805f00bc1a78611019e0d4c656823707e212a2067c3f5004e00bc64e83b508161844195812f019e0af419c801f803e05ea067c027005e32741d98611081604bc0cc82a5069e02941aa80a106a632b406780d180e606f2067c40b025e04ca017c40b0c22112409d835106aa00bc575812f014100be1f4802f02120fc40b28188805f102c156402786a6009c195833900fe076c1a781d3039900a60a081470aca033a013c34f05ca009c0f081e3005200bc00a829f0c220cac0688af51bfe2c12068c1e318160cdc7514029869e184419b80ed05c9009e0f181e10c220d3c01380290576008c0dd8353063e03b404680d1028a03746a641d1869e0d4c02f419182c206420e6ca4108fe154426f81ed1ab5028600b80a10059072604481bf869e0b92039c29100e506f60e284a8832b06546ad418383060b0a0dcc16516a506d622e87dc834700ac041419598d224c20c6cb6710a9049e5ba812683173ae427f85410741061e015824e82f308fc015835306c201220bac0c10a71059e1fb89da81c30fcc4ea40538cc6014c1ae85da80a7038402989db07e2182433389d50cd230fc6e885570c3a098c20481c507d6132420b866080a7199c02989d50cd230fc1d68459082615442ab8c0f0a6e12bc149865c80a7182433383bd0cd230fc2098d750aae153c59981b1095e302413281750cbe3c043288da101f9010613180408037006c02940fd93aa059c1f9817d13e203f41f880ab02f103f64f88c3f0aa2137c07e805502362de425a81f081fb0fc4055818707d20fc44ed80fd0115061e05589db04ba129c11b817907d20d0473b40fd8aa2137c0c2892b12061e4c0d980fd07d2248a0c2c08f18d105f60be8a0282ff023c5bc417d87e202ac0bc83e9187e155c25785510a6e276c1a08c4d084e0e6c49889f913f613dc3dd417993b624ac3e28a1307d205bc2b08a0c82cf275445d81671172015408d8b791105059e454837b06ba22ba09fc25d1611046611b855c820709b40bb40fd882a35e207dc36106b62902079c11b0119038601580d681b3005c5c940d781fa18aa067c855082e2202065c7d1082e1f3a03dc41300f502fe2aa8196813b303c42a40839bc221aa033c1190aa100fe22d8d3a800f004c003813e807b09a4599403b86c603ea00ecbc300ce00ec00e8b81168e02fc00b403b80760b7c5a3403b807e2e8401e809d17ae00ec0678bbf01ae0dcc0658082819f00ec01f8ba1013a2f5c0678bd301b20e640708b81174e32ec5a340e185ea040a06cc321019e00fc07940cb8982032a067cba707ba2d1a01ecbdb007a2f5200ec03f1742038400e403d85aa0d1418382c3055200fc6718338803b2d1c067803d003a02fe05f8ba6819f2f6401f8ba10076)) (q (ReplayFast.packedGroup 6 0x1f9c1f88aa9129e17e4552802b10da075c0bb810304ca09a446f89af046e37dc520401f803e0184039835f0c1d01ce1bf8061003e0d7c335406986b60062030c06102ae01a40668081003e0e6454880f316f901a603480610e8e00ac36083e9013e1cfa034c06100d21cc43a38741003e0e64548847d0aae130c03986210e7d01ce1f88745012a1d0a034c34f003d01861ae801e80bb0eb4649405380722532012c7e318222a4a00fced71c2d0066012801f07da275c05f805300ba006400f802b0ee60fdc03089db13aa05d403a807080a7017400f806900e60d94029810704da075469286d109d212cc26f84f30ada31cc632841702e501ce02e801f1d7a01a45c4807b13b6105410583d110ca098c00c801f1a1e10640608c33165901a6034805d003e01cc3c98785017a1e8405c835d1ac102e600c801f017204fa05ec05d00e61e4c134807101f902e620a842307a2007c244815f1a7a02e475f87a080e7105421183d10032007c039871104c6124420c8b2d165608fc00f80c1186501ce00f849f026e007c250849f091a219405c8ef080bb01cc03d89db00ba03f408e82dc81230d746ad405d80c227540158da90b310066012802b107a006405e848f003e121c02e89d5080e276c2458cad012203243e080c701f90326048848f090e01744ea801f080e276c0d980fd15720d742e84091891e007c243805d13aa101c4ed848b195a1f1450981b3012213f4495409181fa017600f8167019202443e28019130e007c0c5805c812300640488977012203243da811d13b2305c48c40b984d2054c6fa4091803e059c067837b0192007c1f680d10172105404840b98172007a068cebb003d033e1bd8019003e0d744bd40c9804a17440128b71004a032406789d3091e007c2438afd13b60d4c2e48d0d06ca15b402985030202386443240cf81920ef4012837b0b9a123c00f848715fa276c0f3835306ca031c457823f0091032600c80bc818f36846fd8ae6803300646f7402586ba007a00cc069003e093400c806113a9006601280190042031c40480c9170a1e12063c0c70193122c58840c7804a0324063815d017d03261f6801e818f076450681030f7d02e61ae89f8804b0094034407b87ee007a012c025017d01861f9801e804b007c0708019004a008413f801f07da22cc422846503aa14bc03d81130f7d00961de842304fe007c0128265083a1032012c46100f5006600c801f0476008438883530816122c24380c5051e17540124019803e0084243835300c2163400c406180c2007c1f6823b06a617ac1f989d500d2333c010848f091602e42f7811d10aa206473a853713c502e600f83f313aa0fb40108a0912462e14422406982ce007a030c01f01c200844248a1312562e143e2405d86ba280200fc9f10056007c06389d500da0174424885508fe1544293854f1812155c2578537069e172406780b913b501764f880c713aa01b423f854f1812155c25785510a6e13cc26f8527003e032404f8069002a098c1af85c900a6017403089db019e26040548924819f326c2098d97027a043a034c9f1018e275406484591ba211fc2a885270a9e1f0464d83ad0562394403440c993aa341c08d808d13aa11fc2a885271426326c15883ad0056341c0a584df0a9e005462085c908ba394c49540c793e201cc1de80e501f901ce0158598803f007c0be89d4803f27c4036802b0ba220f400f89db07d6275c56a8864803f27c423f85510a4e326c15883ad005620f42ab84af0a9e0ef40038073003e172422e8e5110c901ce03987bb0b6a1ed205fc9df06ee17e205ec97706ee25e200bc0171c8203b205cc05d06be014a054c2690179029e1088c6f03d1029623f855109be02660798c68812f07c463486f501021932049c35d123e29aa045c24d0005022620a83ab007d01f622981d303dd01e60d98d7510a901de064883a80e7275400387c480d31e4c015892913aa24ac60888188037113400d8b0c80c3017423b83bd046e0ff402fc143003901761f5808b0a9e3024015805d109221544228d41069e17241c5883e80bb017402f84a30166047404680610f7e2b543c9406188123b1413181c5101a028417d8aeb021208dc635405d9a0e00ac4248c3f00ba154202fc02b02360fac02e85510115017629384df031a2d9c634892480a3014457f8b1a809b1e946d187de80730fc44a4403790d61f946e88a94805f0c7c5d84029805600a2016c55108fd00a600f804280330d940234007805601e40158c111ab5000e00c83eb07e2072c2528b11033a2bac0598b3b01ea000c10f821b044205ac03b8007068600da001c0f50152003c00182ed199900661fb80b307f2058c1f581cb0052006400b8cd5035d00a60258357005a0134028819d08420702013c1bf002b005430880e7069e026403f8353003e00a413a802708162904027859f190224c2014c6110052009c24581c30531009e01380150c220cac0758099011200e402e81c3005d01762bd8ca680730d440138117066e0d4c2bd8038805f007c308832b08e216b40f2810b124100a6308835106aa005419580eb00520d4c00f8187010e03fa014c02d00c203a2013c353002a0d541a8801f06560d3c0138187010e2dac06d40278882036401380b9048a0422013c34915bd00561a9801f002a0d3c0e180871481) (q (ReplayFast.packedGroup 6 0x19e0318dd10f220fac56a87aa80c700ac1f5806310b221f40398c9e80c7166c1ad845900320acc04e4061805611fc2ab84af010601843bf835b00ed018623f80830aae12bc255835b00320184031882d00e63802031c47f0ab6140c1348d810b1101863b7881709f6206a02ec02b08fe154426f80f30329014e1ba87ca808b0dbc00f4043808612140b48b108087010c243825d0386064c0d28ae480871214062816315d6010c5778108808709740a480bb15f5005e1ad84a7029a070c780838d094e05340e18f0118aa070c78084a7029a0a3c021825d002e011420d840905f6319c1ac801f01f20e4a022c4a7029a09740e18f01002a010c00b82eb0646308c72180ef072d010e25380c4807f0ebc208803e80731fe43fe87f301121ffa01bc16315d5009601580250072046c0534025804a02ac012802b010e00dc021885508fe155c2578045013631840584045805635d467a81b10996356a021c02501ca00e4043811b188a01fc0aa825d13d2129c66a8045098e2c8a01bc037005600e408d80831bca11ec2a884df18d2224401b802b01060394012403980aa009201bc3f1004900be1bb801e804b021c027801f0e3600840278c3f003e153c28a834f06ee0cf450f4021809e28e200fc037004a0d4c00f825d00860184059805d004a00e411a805300420064031802f0622022c546402f80c200e4012805d00420934045802e80c717e401c838f00c2014c02e802100320094187806300ce0e24126808b063e2fd2033c02507e62982031c05300ba006418785f900c2009401082b300c60fb404580930302298a031c5f900720e3c1c4801f04ba010c03080b3004a08d46b54061804a0d940314053804a0d740128353008622fc4978a2b143639942fc4043804a0fb402180390609010e012803704760fdc1f9802b003e010c54a85f510d6253402980c103420a3c0bc405381461f92021c02506a600dc01283f3094200ac2fc804310b624fc53081d700e2139413281190fad010e2fc8415004a0fcc02e8019064a010c1ae8e1115ed010e012803707ee0fcc1f6802b003e17b45438ebf06ce057c0214037806e019c4cd802507ee26b402989a900ba00641ae89a5064a17e2029c3ed0049013615c82bd1c1100de01580370122009201bc03706ca009201bc04d00c6018402981010bf204742708069006e2532034c053009a062c030405380c200e4026811d0bf200dc54681b3039e24c2026c04d003e005401c801f009a098c5bb8053004a01ec034808f00c617e403a810109c224fa047c06300c201d408085f90712041402e8019004a023c1fb894c811f063c344852080f701d46be807500c604042fc838909b2371203ac0390bd101a608d823f04c60d840bc848715d60104050404d807217e413f87df009a019c3eb81050f2d019e1a9802480c719ac012837b06ba1a02030c03900a628e202ec3610049014e1f9802480730d74012403787ee00962fc806100a600946088066804b00dc1f88053004a00e40b7806100ba269c0158d0910cd00e601c803680a700dc211806300a6018c00f858f04c6018423f855109e6137c02e806718d2046c02a80a9134d019e031802b006e0fc4433406380560094030847f0aa2149c0318067109a37b403a4067804a018423f85510a4e326c15883ad0a9e11647284063804a018423f85510a4e24bc6f6801906b624c2012c06700c60184012812880cf0fc401b406380c62a4c030803707d611fc2a8852700ce28c454d8d0500d1019e033801f002a01842f4847f0a9e30241bd892f1d6a286a033c05d1355018e0558060806f018401b80ab00c6019c015886680cf01842fc845900c611fc2ab84af0aa214dc033802b10d639cc42640678252018e2f980631296018c4a480610bf2116423f8557095e154429b8e730ba5018e03085f908b2017400f803704c611fc2ab84af0aa214dc27984df0152269c4d58e73131500de030805d006e01ec03180670f4a1f8c2fc8413007a1e5a033c06100ba37444d380671525018e04785f9006e018423f855109be01ec634894b1aea018423f855109be01ec63481e7006e1e5c0d98062811f023c030407b806e018402e802b106221543bc8067836635d42fc4037806e00ac435403780c2079c01b808f00c211fc2a884df00cd01d600c835b1ab5019e634894c80c701744188c691211017603a805d1472018c0e1807500ba2524015886700c217e400f825d1e0209940338c3e80c701d402e89490056219c03085f9003e09743f0807b15250176030801f04ba013c11b805d094e0a3c1ff815b00c501760158d5b126201d4030847f0aa2149c2a785f908b22a2c02e8404813f39a4014407580ea018400f80ab077a00ac2fc825d07e221ac3f28aa300a601ee61f855109e6318c68d8e9080eb01842fc802b00ea015408d893116f2356a03ac0610bf2007c015825d094e338442a817f129501ce159806880c317e403980fb00ea10bc03d8061028101ee00f801514ca10f4552406181f628d40308a9700320acc1f58aa9062232345524075803228d40308a970a4a14fc682814107d62aa40cf8aa480e701cc0348a4080e728d40308a97056600ac43687e7023a2e8c4a74061954a01841f88aa880c301841f48141003e28d4520801506b617e45328019012a366c6bb4061803e) (ReplayFast.packedGroup 6 0x138023002e000c0128021000a00041de800f00560e3c024801f006200d4025806a800b112c5758051000d000600d8021000200540054001801e00140158139071e007c0008049165200a400c400180020024006804b0bce32a4009400f8006009400780ad002202bc02d8c7916420074174806b003d0076001800f0042321a007cb3b02b20072005ca43063e002c0074029870a0e2c521400588de0012013c4830009006653b838714d1003e0028365000a000c1ae801f004e0064007402796ae2ec40028353000a02cc593835d06c2012c32a83f302f1002e0058dfc804b0d94002402386ba0012010c3fb0009006e1f980048033006433f869280330e2c1c3867c802f0fb4002401587ee0012009c38b16c100160178004801f0e3c5fa400386a60d3c001400b862a0062003c2e10359000e0018a40800b178c001c0050042000c0468007023611fc2a884df00560d3c1af83e90016004c0c2800f012e07c40f5808108761bb409886fc802711fc2a78c090006005401580130105001e02e8003800600161f880208007007c00183770add000e00f80210046015409a81251806046c0558003004a11fc2a884df00560ddc00b835f000a006c2398027030a001c49b8cdf1279009e00a802b010620b43ba807910b1006e00d8454800b015408d80ab0006009423f855109be0054015804d00fa0d3c0418855000a20b200dc11b004a00540b0801a80470154055802b021a02d2002c47f0aae12bc26183e9000a025405b400588fe154426f802b000d000e00a847f0a9e30242a884f307ea000c015835b123a00144d98d5b008a3512002c0150009008600f801508fe153c604855109e6000c0158377131e24cc42880451495005600a8021000628e2010c015002f11fc2a884df0056015408d8194802b0054015835b06be0d3c01080471736005a010c2370896122457583ff0359005e1a7835f06b6005411b802b011a005c01b8046802f00ac02b804b03062d4a00ac02506b600941fa80208027004c4f2837f0d961aec6fa86b88027214c42c881b1bea20b2007c47f0aa2137c6348064801715c463480d6800b000c1bd8d45123a3adc4c74003805e000c1de8015009e11fc2a8852709be03dc1188043000a002c007811b078e2d9c669818d0562177c239807d002d003e0e18043006600a4734802300b1002e00280f7002a11fc2a8852700060cb419781c3001600cc0208c028017046c0908b670bbd001600a804f01ee000c1de8027088a004c007800b000a010c01482370246034c71940278016005400180f70086013c1de802906c6146401d401581ee01b40018263002a11fc2a8852709be009c22981d303b600e40168c9b05620ce403f8c75105a3a1c42c4039903624dc0f68d511935009e01c801508fe009c01583990aa214dc001826301aa00b42098cfb01be376a013c54f1812154429b8003004e0054033803f132500e652c847f0aa2149c5b3811b0b7a216423f85510a4e326c15883ad127a11fc2a8854f0006009c728845d1451005e0378454802b00f40018053002a005c1f58039133226244c88c3f0a9e30244c9801f0716125201cc043022d005e0018053002a00f41de85e1132a29740278043002e00e413281c3013d014e01580c3014a084201ec053007a24f2029c03d00a629741f58ad514a5014e01e802b10b100f661f854f181215442938003004e00f401f83ad19362d9c158811b011a049c49884591ca2356a01fca23147a3ad449b403d8bba30fc2a78c090aa213cc26f85270006326c5b382b102360234093803d08360fac00f844b0672337c03f893518ea214a01ec939008a020a01cca2519e228fa016c47f0aa213cc26f893710aa264c0548a58800f24d46348852800700b402780390006001c015823708fe154426f891710aa02643cd40078056000c23f85511d722152001c02d009e11fc2a8852716ce046c7258039046e000c01e8007011a36f430f403d807200b40e5804f046e11fc2a8852716ce046c76f808c807300f423f85510a4e153c01580390106200c22c803f075a326c1588e510f3900fe01e87fd007300f401c805f0ffd00e601e847f0aae12bc01c8061084e014c2a884df0a4e153c1d68c9b08260ac43cf8c7500fe394466281b4807300f41de83d1007e00e2030c053005a013c11b803d08fe154426f852700c631d403f805f0ff61ffc0a18c9b05620ce4030835f069e112c042405f805a013c01e8237077a01a402f803880d311fc2a8853700cf104c67d8ddb06da007a031c02d007a11fc2a885370a4e09fc3cf879b16ce3ac40b88d7480c31fc418987d480a700b40278237005600f43bf808900be1df201ec47f0aa23ae401e80530056215420985a080a711fc2a88eb9034500f623f85511d72068c016802b08fe155c25784290aa23ae429b852704fe21540c689e3138d00b601e8007005a374403040459d1e0114624403d807a1e9c01e87a3005a00f423f855709561ebc039835b1c02006201ec02d007a01842cb8d0708fe156c281854f1812154427980f70b1603541348d091cb631242898ccb098a134c13b8b2f1d0e06da01ecd3512623adc2c8402d87d600b401e801e805b00b40038eb900c500f6029837700ce1f543ca80cb0079))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20204 : (runProg 6 (evenMask 217) (s20204,get4 s20204 0) p20204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s20204 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1336 u122 122),(R Z5692 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R Z2740 u54 54) u61 61),(R Z4712 u117 117)⟩,⟨⟨Z452,(R Z5417 u127 127),Z452,Z452⟩,⟨Z1614,(R (R Z5813 u117 117) u127 127),Z1614,Z1614⟩,(R u116 (R u108 Z3105 108) 116),(R Z4876 u109 109)⟩,⟨⟨Z777,(R Z5508 u127 127),Z777,Z777⟩,⟨(R u71 Z2016 71),(R Z6244 u19 19),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3616,Z4982⟩,⟨⟨Z1079,(R Z5594 u117 117),Z1079,Z1079⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z6961 u19 19) u28 28),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,(R Z4108 u117 117),(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5333 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1386,(R Z5720 u102 102),Z1386,Z1386⟩,(R (R Z2877 u117 117) u127 127),Z4777⟩,⟨⟨Z525,(R Z5439 u117 117),Z525,Z525⟩,⟨(R u65 Z1692 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3303 126),Z4922⟩,⟨⟨(R u84 Z891 84),(R Z5526 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2078 u102 102),Z6512,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3759,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨(R u71 Z1163 71),Z5623,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2469 46),(R (R Z7097 u19 19) u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R u3 Z4309 3) u127 127),Z5235⟩⟩,⟨⟨⟨Z290,Z5356,Z290,Z290⟩,⟨(R u84 Z1431 84),(R Z5736 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2954 121),(R Z4812 u127 127)⟩,⟨⟨(R u108 Z587 108),(R Z5457 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1805,(R Z5852 u127 127),Z1805,Z1805⟩,Z3445,(R Z4944 u109 109)⟩,⟨⟨(R u84 Z945 84),(R Z5553 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2214 u11 11) u35 35) u44 44),(R (R Z6769 u4 4) u28 28),(R (R (R Z2214 u11 11) u35 35) u44 44),(R (R (R Z2214 u11 11) u35 35) u44 44)⟩,Z3827,(R Z5031 u109 109)⟩,⟨⟨Z1217,Z5641,Z1217,Z1217⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7362,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4456 u117 117),(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5385,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1545 126),(R Z5790 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z3029 57),Z4844⟩,⟨⟨Z663,(R (R Z5487 u109 109) u127 127),Z663,Z663⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5968 u4 4),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z3566,Z4963⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5575 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6866 u4 4) u35 35),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3875,(R Z5047 u117 117)⟩,⟨⟨(R u121 Z1276 121),Z5675,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 Z2646 116),(R Z7651 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4544 u102 102),(R Z5286 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5315,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1340 u122 122),(R Z5698 u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u126 Z2813 126),Z4739⟩,⟨⟨(R u106 Z473 106),(R Z5424 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1633,(R Z5818 u109 109),Z1633,Z1633⟩,(R u126 Z3199 126),(R (R Z4882 u109 109) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5513 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),(R Z6328 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3656,Z4986⟩,⟨⟨Z1105,(R Z5599 u102 102),Z1105,Z1105⟩,⟨Z2407,(R Z6996 u28 28),Z2407,Z2407⟩,(R u3 Z4189 3),Z5215⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5339 u93 93) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R (R Z5724 u102 102) u127 127),Z1390,Z1390⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4788 u102 102)⟩,⟨⟨(R Z540 u67 67),(R Z5443 u102 102),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u65 Z1700 65),(R Z5835 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z3315 u127 127),Z4928⟩,⟨⟨Z899,(R Z5530 u93 93),Z899,Z899⟩,⟨(R u57 Z2095 57),(R Z6560 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3778,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z5627 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2507,(R Z7227 u11 11),Z2507,Z2507⟩,(R u3 Z4345 3),Z5241⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5362 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1435 84),(R Z5741 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2958 121),(R Z4819 u93 93)⟩,⟨⟨Z609,(R Z5461 u102 102),Z609,Z609⟩,⟨(R Z1816 u67 67),(R (R Z5859 u117 117) u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z3472,Z4949⟩,⟨⟨(R u84 Z998 84),(R (R Z5560 u93 93) u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z2224 108),(R (R (R Z6811 u4 4) u19 19) u35 35),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3833,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u84 Z1225 84),(R Z5647 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u116 Z2589 116),(R Z7487 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R u3 Z4477 3),(R (R Z5260 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5393 u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,Z5796,Z1557,Z1557⟩,(R u57 Z3033 57),(R Z4848 u127 127)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5491,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5988 u4 4),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3574,(R Z4967 u93 93)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5579 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z2293 108),(R Z6894 u35 35),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3883,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1296,(R Z5680 u109 109),Z1296,Z1296⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7736 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R u3 Z4621 3) u109 109),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R Z5703 u117 117),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,Z2826,Z4744⟩,⟨⟨Z480,(R Z5428 u93 93),Z480,Z480⟩,⟨Z1641,(R (R Z5822 u109 109) u127 127),Z1641,Z1641⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4886⟩,⟨⟨(R u65 Z851 65),(R (R Z5517 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,(R Z6404 u19 19),Z2042,Z2042⟩,Z3690,(R Z4991 u102 102)⟩,⟨⟨Z1123,(R Z5603 u102 102),Z1123,Z1123⟩,⟨(R Z2449 u109 109),Z7056,(R Z2449 u109 109),(R Z2449 u109 109)⟩,(R u3 Z4225 3),(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5344 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1421,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1421,Z1421⟩,(R u116 Z2916 116),(R Z4799 u93 93)⟩,⟨⟨(R Z545 u67 67),Z5448,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1712,Z5840,Z1712,Z1712⟩,Z3337,Z4934⟩,⟨⟨(R u84 Z904 84),(R (R Z5535 u93 93) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2123 121),Z6672,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3784,(R Z5021 u109 109)⟩,⟨⟨Z1182,(R (R Z5631 u109 109) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2535 121),(R (R Z7252 u11 11) u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4392 u93 93) u109 109),Z5245⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5367 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z5745 u102 102),Z1461,Z1461⟩,(R u121 Z2962 121),Z4826⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5476,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u108 Z1846 108),Z5866,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3522,Z4954⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6839 u4 4) u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3859,Z5039⟩,⟨⟨Z1232,(R (R Z5655 u102 102) u109 109),Z1232,Z1232⟩,⟨Z2613,(R (R Z7588 u19 19) u28 28),Z2613,Z2613⟩,Z4508,(R (R Z5264 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5397,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,Z5802,Z1585,Z1585⟩,(R u121 Z3058 121),(R Z4854 u102 102)⟩,⟨⟨(R u71 Z745 71),Z5496,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u46 Z1926 46),(R Z6008 u4 4),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3589,(R Z4972 u93 93)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R u46 Z2304 46),Z6920,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R (R u3 Z3993 3) u93 93),Z5195⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5684 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4636 u109 109) u117 117),(R Z5297 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5328 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1378,(R Z5707 u127 127),Z1378,Z1378⟩,(R (R Z2872 u117 117) u127 127),Z4768⟩,⟨⟨(R u106 Z485 106),(R Z5435 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1656 u80 80),(R (R Z5827 u109 109) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z3234 u61 61) u64 64),(R Z4893 u127 127)⟩,⟨⟨Z859,(R (R Z5521 u93 93) u102 102),Z859,Z859⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6440 u19 19),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3722,(R Z4998 u117 117)⟩,⟨⟨Z1127,(R (R Z5607 u102 102) u127 127),Z1127,Z1127⟩,⟨Z2454,(R Z7070 u80 80),Z2454,Z2454⟩,(R u3 Z4265 3),(R Z5228 u93 93)⟩⟩,⟨⟨⟨Z267,Z5349,Z267,Z267⟩,⟨Z1426,(R Z5732 u102 102),Z1426,Z1426⟩,(R u57 Z2945 57),Z4807⟩,⟨⟨Z574,Z5452,Z574,Z574⟩,⟨(R u106 Z1746 106),(R Z5846 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3375,(R Z4938 u93 93)⟩,⟨⟨Z908,(R (R Z5539 u93 93) u102 102),Z908,Z908⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6738 u4 4) u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3805,Z5026⟩,⟨⟨(R u84 Z1209 84),(R Z5637 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2548 121),(R Z7298 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4416 u93 93),(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5372 u102 102) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1539 126),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z3019 57),(R Z4834 u117 117)⟩,⟨⟨Z654,(R Z5481 u109 109),Z654,Z654⟩,⟨Z1857,(R (R Z5871 u117 117) u127 127),Z1857,Z1857⟩,Z3548,Z4959⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5571 u93 93) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 Z2275 108),(R (R Z6845 u4 4) u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3863,(R Z5043 u117 117)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5659 u102 102) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u116 Z2640 116),(R (R Z7592 u19 19) u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4528 u102 102),Z5279⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5407 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5807 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5502 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u46 Z1939 46),Z6080,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3596,(R Z4976 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5590 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6934 u80 80),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R Z4080 u102 102),(R Z5200 u109 109)⟩,⟨⟨Z1322,Z5688,Z1322,Z1322⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7767 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R (R (R u3 Z4645 3) u109 109) u127 127),(R Z5303 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5311 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1337 u122 122),Z5695,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R Z2741 u54 54) u61 61),(R Z4716 u117 117)⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5419 u93 93),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5815 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5509 u93 93),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u71 Z2018 71),(R Z6256 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3619,(R Z4983 u109 109)⟩,⟨⟨Z1082,Z5595,Z1082,Z1082⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,Z4112,Z5209⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5334 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1387,(R (R Z5721 u102 102) u117 117),Z1387,Z1387⟩,Z2878,Z4778⟩,⟨⟨Z526,Z5440,Z526,Z526⟩,⟨(R u65 Z1694 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3304 126),(R Z4923 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5527 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2079 u102 102),Z6532,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3763,(R Z5005 u102 102)⟩,⟨⟨(R u71 Z1165 71),(R Z5624 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7203 u11 11),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z4320,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5357,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1432,(R (R Z5737 u102 102) u127 127),Z1432,Z1432⟩,(R u121 Z2955 121),(R Z4813 u93 93)⟩,⟨⟨(R u108 Z588 108),(R Z5458 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1813 u67 67),Z5855,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3446,Z4945⟩,⟨⟨(R u84 Z952 84),(R (R Z5555 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2219 108),(R (R (R Z6783 u4 4) u28 28) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3828,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u84 Z1219 84),(R Z5642 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7413 u19 19) u28 28) u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R u3 Z4465 3) u127 127),Z5256⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5389 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),(R Z5793 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3030 57),(R Z4845 u117 117)⟩,⟨⟨Z683,Z5488,Z683,Z683⟩,⟨Z1871,(R (R Z5972 u4 4) u80 80),Z1871,Z1871⟩,Z3568,Z4964⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5576 u93 93) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6889,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3880,Z5048⟩,⟨⟨(R u121 Z1277 121),(R Z5676 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2647 116),Z7659,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R u3 Z4545 3) u102 102),(R (R Z5288 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5316 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5699,Z1341,Z1341⟩,(R u126 Z2816 126),(R Z4740 u102 102)⟩,⟨⟨(R u106 Z476 106),(R Z5425 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1634,(R (R Z5819 u109 109) u117 117),Z1634,Z1634⟩,(R u126 Z3201 126),Z4883⟩,⟨⟨(R u65 Z845 65),(R Z5514 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z6340 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3658,(R Z4987 u117 117)⟩,⟨⟨Z1108,(R (R Z5600 u102 102) u109 109),Z1108,Z1108⟩,⟨Z2413,(R Z7000 u28 28),Z2413,Z2413⟩,(R (R u3 Z4197 3) u93 93),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5340,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1391,(R (R Z5725 u102 102) u109 109),Z1391,Z1391⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4791 u109 109)⟩,⟨⟨(R Z541 u67 67),Z5445,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u65 Z1701 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3326,(R Z4929 u109 109)⟩,⟨⟨(R u84 Z901 84),(R (R Z5531 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6568 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3780,(R Z5009 u102 102)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5628 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2509 57),(R (R Z7238 u11 11) u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4356 u117 117),Z5242⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5364 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1437 84),(R (R Z5742 u102 102) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2959 121),(R Z4820 u93 93)⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R Z5462 u102 102),(R (R (R Z621 u5 5) u9 9) u15 15),(R (R (R Z621 u5 5) u9 9) u15 15)⟩,⟨(R Z1817 u67 67),(R Z5861 u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z3491,(R Z4951 u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2233,(R (R Z6812 u4 4) u19 19),Z2233,Z2233⟩,Z3835,Z5036⟩,⟨⟨(R u84 Z1226 84),(R Z5648 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2596,(R (R Z7491 u19 19) u28 28),Z2596,Z2596⟩,(R Z4484 u109 109),(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R Z386 u80 80),(R Z5394 u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1560,Z5797,Z1560,Z1560⟩,(R u57 Z3034 57),(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R Z703 u110 110),(R Z5493 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5992 u4 4) u28 28),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3575,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z2296 46),(R Z6903 u11 11),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3884,Z5054⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5681 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7738 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4624 u109 109),(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1372,(R (R Z5704 u117 117) u127 127),Z1372,Z1372⟩,Z2827,Z4746⟩,⟨⟨(R u106 Z482 106),(R Z5429 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1653 u80 80),(R (R Z5824 u109 109) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z3231,(R Z4888 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5518 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2044,(R Z6408 u19 19),Z2044,Z2044⟩,Z3696,(R Z4994 u109 109)⟩,⟨⟨Z1124,(R (R Z5604 u102 102) u117 117),Z1124,Z1124⟩,⟨(R (R Z2450 u109 109) u127 127),Z7059,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z4244,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5345,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1422 84),(R (R Z5729 u102 102) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2917 116),Z4800⟩,⟨⟨Z546,Z5449,Z546,Z546⟩,⟨Z1724,(R Z5842 u127 127),Z1724,Z1724⟩,Z3339,Z4935⟩,⟨⟨(R u84 Z905 84),(R (R Z5536 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6708,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3787,Z5022⟩,⟨⟨Z1197,Z5632,Z1197,Z1197⟩,⟨(R u121 Z2541 121),(R (R Z7254 u11 11) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4396 u93 93),(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5368 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5746 u102 102) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2963 121),(R Z4827 u102 102)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5477 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u116 Z1847 116),(R Z5868 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3524,(R Z4955 u102 102)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5566 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z6841 u4 4) u28 28) u35 35),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3860,Z5040⟩,⟨⟨Z1235,(R Z5656 u102 102),Z1235,Z1235⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z7589 u19 19) u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,(R (R (R u3 Z4521 3) u102 102) u109 109),(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u93 93),(R Z5803 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z3059 121),(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5498 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,(R Z6012 u4 4),Z1928,Z1928⟩,Z3591,(R Z4973 u93 93)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R Z5585 u93 93) u127 127),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,(R u3 Z4041 3),Z5196⟩,⟨⟨Z1317,(R Z5685 u109 109),Z1317,Z1317⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7754 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R u3 Z4637 3) u109 109),(R Z5299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5329 u93 93) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1379,(R (R Z5717 u102 102) u109 109),Z1379,Z1379⟩,(R (R Z2873 u117 117) u127 127),Z4769⟩,⟨⟨(R u106 Z486 106),Z5436,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1657 u80 80),(R (R Z5828 u109 109) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z3235 u61 61) u64 64),(R Z4894 u117 117)⟩,⟨⟨Z864,(R Z5523 u93 93),Z864,Z864⟩,⟨Z2064,(R Z6448 u19 19),Z2064,Z2064⟩,Z3742,Z5000⟩,⟨⟨Z1128,(R Z5617 u109 109),Z1128,Z1128⟩,⟨(R u46 Z2456 46),(R Z7073 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R (R u3 Z4269 3) u102 102),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R Z5351 u127 127),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1427,(R Z5733 u102 102),Z1427,Z1427⟩,(R u57 Z2946 57),Z4808⟩,⟨⟨Z575,(R Z5453 u127 127),Z575,Z575⟩,⟨(R u106 Z1753 106),(R Z5847 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3380,Z4939⟩,⟨⟨Z909,(R (R Z5540 u93 93) u102 102),Z909,Z909⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R (R Z6754 u4 4) u11 11) u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3806,(R Z5028 u127 127)⟩,⟨⟨Z1212,Z5638,Z1212,Z1212⟩,⟨(R Z2556 u117 117),(R (R Z7300 u35 35) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4420 u93 93) u127 127),Z5251⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5382 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1541 126),(R Z5750 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z3020 57),(R Z4837 u127 127)⟩,⟨⟨(R u46 Z656 46),(R (R Z5484 u109 109) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5872 u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3550,Z4960⟩,⟨⟨(R u84 Z1008 84),(R Z5572 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6847 u4 4) u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3864,Z5044⟩,⟨⟨(R u121 Z1265 121),(R Z5660 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u116 Z2642 116),(R (R Z7594 u19 19) u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4532 u102 102),(R Z5281 u117 117)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5409,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),(R Z5810 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4868 u109 109)⟩,⟨⟨Z770,(R Z5503 u117 117),Z770,Z770⟩,⟨(R u71 Z2007 71),(R (R Z6184 u11 11) u19 19),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3613,(R Z4977 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5591,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6937 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,(R Z4092 u109 109),Z5201⟩,⟨⟨Z1326,(R Z5689 u117 117),Z1326,Z1326⟩,(R u116 (R u84 Z2712 84) 116),(R u3 Z4665 3),(R Z5306 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5313 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1338 u122 122),Z5696,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2744 u54 54) u61 61),Z4724⟩,⟨⟨Z469,(R (R Z5420 u93 93) u102 102),Z469,Z469⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5816 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z3195 126),(R Z4880 u109 109)⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z5510 u93 93) u102 102),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3620,Z4984⟩,⟨⟨Z1088,Z5596,Z1088,Z1088⟩,⟨Z2402,(R Z6993 u28 28),Z2402,Z2402⟩,(R u3 Z4113 3),Z5210⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5335 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R Z5722 u102 102),Z1388,Z1388⟩,Z2888,(R Z4780 u117 117)⟩,⟨⟨Z535,Z5441,Z535,Z535⟩,⟨(R u65 Z1695 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3305 126),Z4925⟩,⟨⟨(R u84 Z894 84),(R (R Z5528 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2082 u102 102),(R Z6536 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3775,(R Z5006 u102 102)⟩,⟨⟨(R u71 Z1167 71),(R Z5625 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2497 108),(R Z7204 u11 11),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u3 Z4341 3),(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5358,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1433,(R (R Z5739 u102 102) u117 117),Z1433,Z1433⟩,(R u121 Z2956 121),(R Z4814 u93 93)⟩,⟨⟨(R Z593 u80 80),(R Z5459 u102 102),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1814 u67 67),(R Z5857 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3447,Z4946⟩,⟨⟨(R Z969 u67 67),(R Z5556 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u108 Z2220 108),(R Z6798 u4 4),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3829,(R Z5033 u109 109)⟩,⟨⟨(R u84 Z1221 84),(R Z5643 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7452 u28 28) u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4468 u127 127),(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5390 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R Z5794 u109 109),Z1553,Z1553⟩,(R u57 Z3031 57),Z4846⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5489,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1879,(R (R Z5980 u4 4) u19 19),Z1879,Z1879⟩,Z3570,(R Z4965 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5577 u93 93) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6891 u28 28),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3881,(R Z5051 u117 117)⟩,⟨⟨(R Z1282 u93 93),Z5678,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u116 Z2649 116),(R Z7688 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4548 u102 102),(R Z5289 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1363 u19 19) u28 28),(R Z5701 u127 127),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R (R Z2821 u102 102) u117 117),Z4742⟩,⟨⟨Z478,(R Z5426 u93 93),Z478,Z478⟩,⟨Z1637,(R Z5820 u109 109),Z1637,Z1637⟩,(R u126 Z3203 126),Z4884⟩,⟨⟨(R u65 Z847 65),(R Z5515 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,(R Z6364 u28 28),Z2030,Z2030⟩,Z3661,Z4988⟩,⟨⟨Z1114,(R Z5601 u102 102),Z1114,Z1114⟩,⟨(R (R Z2425 u15 15) u39 39),Z7001,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z4208,Z5219⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5341 u102 102),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1392,(R (R Z5726 u102 102) u109 109),Z1392,Z1392⟩,(R u116 Z2911 116),Z4794⟩,⟨⟨(R Z543 u67 67),(R Z5446 u109 109),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1704 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3333,Z4931⟩,⟨⟨(R u84 Z902 84),(R (R Z5533 u93 93) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6600,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3782,(R Z5010 u102 102)⟩,⟨⟨(R u71 Z1174 71),(R Z5629 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2512 57),(R (R Z7248 u11 11) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4368 u127 127),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5365 u102 102) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1438 84),(R (R Z5743 u102 102) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2960 121),(R Z4821 u93 93)⟩,⟨⟨Z626,(R (R Z5463 u102 102) u127 127),Z626,Z626⟩,⟨Z1818,(R Z5862 u127 127),Z1818,Z1818⟩,Z3519,(R Z4952 u93 93)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5563 u93 93) u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2241,(R Z6821 u4 4),Z2241,Z2241⟩,Z3854,Z5037⟩,⟨⟨(R u84 Z1227 84),(R (R Z5649 u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u116 Z2602 116),(R Z7530 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4488,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5395 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,Z5799,Z1566,Z1566⟩,(R u121 Z3046 121),(R Z4852 u102 102)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5494,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5996 u4 4),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3578,(R Z4970 u93 93)⟩,⟨⟨Z1023,(R (R Z5581 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u46 Z2297 46),(R Z6905 u11 11),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3886,(R Z5055 u127 127)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5682 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7740 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4628 u109 109),Z5295⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5326 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1373,Z5705,Z1373,Z1373⟩,Z2830,(R Z4747 u117 117)⟩,⟨⟨Z483,Z5431,Z483,Z483⟩,⟨Z1654,(R Z5825 u109 109),Z1654,Z1654⟩,(R (R Z3232 u61 61) u64 64),(R Z4890 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5519 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2047,(R (R Z6424 u19 19) u35 35),Z2047,Z2047⟩,Z3716,Z4995⟩,⟨⟨Z1125,(R Z5605 u102 102),Z1125,Z1125⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7061 u35 35),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z4248,(R (R Z5224 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5346,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1423,(R (R Z5730 u102 102) u109 109),Z1423,Z1423⟩,Z2928,Z4801⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z5450 u117 117),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),Z5844,(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,Z3341,(R Z4936 u127 127)⟩,⟨⟨(R u84 Z906 84),(R (R Z5537 u93 93) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6713 u4 4),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3789,Z5023⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5634 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2542 121),(R (R Z7256 u11 11) u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4408 u93 93) u117 117),(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5369 u102 102) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5747 u102 102) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R u121 Z2964 121) u122 122),Z4829⟩,⟨⟨Z652,Z5478,Z652,Z652⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5869 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3528,Z4957⟩,⟨⟨(R u84 Z1004 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6842 u4 4) u28 28),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3861,(R Z5041 u127 127)⟩,⟨⟨(R u57 Z1239 57),(R Z5657 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2635 u19 19) u52 52),(R (R (R Z7590 u19 19) u28 28) u35 35),(R (R Z2635 u19 19) u52 52),(R (R Z2635 u19 19) u52 52)⟩,(R (R Z4524 u102 102) u109 109),(R (R Z5267 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5402 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5804,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z3060 121),(R Z4856 u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z5499 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,(R Z6020 u4 4),Z1931,Z1931⟩,Z3593,(R Z4974 u93 93)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5586 u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6925 u35 35),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z4064,(R Z5197 u102 102)⟩,⟨⟨Z1319,(R (R Z5686 u109 109) u127 127),Z1319,Z1319⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7760 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4640 u109 109),Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5331 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,(R Z5718 u102 102),Z1381,Z1381⟩,(R Z2874 u117 117),Z4772⟩,⟨⟨Z487,Z5437,Z487,Z487⟩,⟨(R Z1658 u80 80),(R Z5829 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 Z3301 126),(R Z4898 u117 117)⟩,⟨⟨Z882,(R (R Z5524 u93 93) u109 109),Z882,Z882⟩,⟨Z2076,Z6472,Z2076,Z2076⟩,Z3750,(R Z5001 u127 127)⟩,⟨⟨(R u71 Z1158 71),Z5619,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2458 46),(R (R Z7075 u35 35) u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R u3 Z4285 3),(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z5352 u102 102),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨(R u84 Z1428 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2947 57),(R Z4809 u117 117)⟩,⟨⟨(R u108 Z576 108),(R Z5455 u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u106 Z1758 106),Z5850,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3415,(R Z4941 u102 102)⟩,⟨⟨Z910,(R (R (R Z5541 u93 93) u102 102) u127 127),Z910,Z910⟩,⟨(R (R Z2212 u11 11) u44 44),(R (R (R Z6757 u4 4) u11 11) u35 35),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3823,(R Z5029 u109 109)⟩,⟨⟨(R u84 Z1213 84),(R Z5639 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2560,(R Z7302 u80 80),Z2560,Z2560⟩,(R (R u3 Z4437 3) u109 109),Z5252⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5383,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1542 126),(R (R Z5751 u102 102) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z3021 57),(R Z4838 u102 102)⟩,⟨⟨Z657,(R Z5485 u109 109),Z657,Z657⟩,⟨(R u116 Z1860 116),(R Z5956 u4 4),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3563,Z4961⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5573 u93 93) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6849 u4 4) u35 35),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3866,Z5045⟩,⟨⟨(R u121 Z1270 121),(R Z5661 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 Z2644 116),(R (R Z7596 u19 19) u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R (R u3 Z4537 3) u102 102) u117 117),(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5411 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5811 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4869⟩,⟨⟨Z771,(R (R Z5505 u117 117) u127 127),Z771,Z771⟩,⟨(R u71 Z2010 71),(R (R Z6196 u11 11) u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3614,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6939 u35 35) u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,(R u3 Z4093 3),Z5203⟩,⟨⟨Z1328,Z5690,Z1328,Z1328⟩,(R u116 Z2713 116),Z4684,(R Z5307 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5314,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1339 u122 122),(R Z5697 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u126 Z2809 126),(R Z4732 u127 127)⟩,⟨⟨Z472,(R (R Z5423 u93 93) u109 109),Z472,Z472⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5817 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z3197 126),(R Z4881 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5512 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),(R (R Z6300 u19 19) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3635,Z4985⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5597 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2404,(R Z6995 u28 28),Z2404,Z2404⟩,Z4116,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5337 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z5723 u102 102),Z1389,Z1389⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4785 u93 93)⟩,⟨⟨Z538,(R Z5442 u127 127),Z538,Z538⟩,⟨(R u65 Z1698 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3306 126),(R Z4926 u102 102)⟩,⟨⟨Z895,(R Z5529 u93 93),Z895,Z895⟩,⟨Z2083,(R Z6552 u28 28),Z2083,Z2083⟩,Z3776,(R Z5007 u102 102)⟩,⟨⟨(R u71 Z1169 71),(R Z5626 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z7217 u11 11) u19 19) u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z4344,Z5240⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5361,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1434 84),(R Z5740 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2957 121),(R (R Z4815 u93 93) u102 102)⟩,⟨⟨Z599,(R (R Z5460 u102 102) u117 117),Z599,Z599⟩,⟨(R Z1815 u67 67),(R Z5858 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z3470,Z4947⟩,⟨⟨(R u84 Z997 84),(R (R Z5559 u93 93) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2222 108),(R (R (R Z6808 u4 4) u19 19) u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3830,(R Z5034 u109 109)⟩,⟨⟨Z1223,(R Z5646 u127 127),Z1223,Z1223⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7453 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4472 u102 102),(R Z5259 u102 102)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5391 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,(R (R Z5795 u109 109) u127 127),Z1554,Z1554⟩,(R u57 Z3032 57),Z4847⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5490 u117 117),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u39 39),(R Z5984 u4 4),(R (R (R Z1893 u5 5) u33 33) u39 39),(R (R (R Z1893 u5 5) u33 33) u39 39)⟩,Z3572,(R Z4966 u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5578 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u108 Z2287 108),Z6892,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3882,(R Z5052 u117 117)⟩,⟨⟨Z1288,(R Z5679 u127 127),Z1288,Z1288⟩,⟨Z2665,(R (R Z7734 u28 28) u35 35),Z2665,Z2665⟩,Z4600,(R Z5290 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5702 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z2825,(R Z4743 u109 109)⟩,⟨⟨(R u106 Z479 106),(R (R Z5427 u93 93) u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1639,(R Z5821 u109 109),Z1639,Z1639⟩,(R u126 Z3208 126),(R Z4885 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5516 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2041,Z6400,Z2041,Z2041⟩,Z3665,(R Z4990 u127 127)⟩,⟨⟨Z1118,(R Z5602 u102 102),Z1118,Z1118⟩,⟨(R (R Z2448 u109 109) u127 127),Z7003,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,(R (R u3 Z4221 3) u109 109),(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5343,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1393,(R (R Z5727 u102 102) u109 109),Z1393,Z1393⟩,Z2914,Z4796⟩,⟨⟨(R Z544 u67 67),Z5447,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1706,(R Z5839 u117 117),Z1706,Z1706⟩,Z3335,Z4932⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6664,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3783,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z5630 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2518 57),(R (R (R Z7250 u11 11) u28 28) u35 35),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4376 u93 93),Z5244⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5366 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1443,(R Z5744 u102 102),Z1443,Z1443⟩,(R u121 Z2961 121),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R Z646 u93 93),Z5475,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R Z5864 u117 117),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,Z3521,Z4953⟩,⟨⟨(R u84 Z1001 84),(R (R Z5564 u93 93) u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6829 u4 4) u28 28),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3858,(R Z5038 u117 117)⟩,⟨⟨Z1228,(R Z5652 u127 127),Z1228,Z1228⟩,⟨(R Z2611 u122 122),(R (R Z7578 u19 19) u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4500 u117 117),(R Z5263 u102 102)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5396 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,Z5800,Z1584,Z1584⟩,(R u121 Z3048 121),(R Z4853 u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z5495 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R (R Z6004 u4 4) u35 35),Z1925,Z1925⟩,Z3579,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z1032,(R (R Z5582 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u46 Z2299 46),(R Z6906 u11 11),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R (R u3 Z3930 3) u102 102),(R Z5194 u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z5683 u109 109) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7742 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R (R (R u3 Z4633 3) u109 109) u117 117),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5327 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,(R Z5706 u127 127),Z1375,Z1375⟩,Z2836,(R Z4750 u127 127)⟩,⟨⟨(R u106 Z484 106),(R Z5432 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1655 u80 80),(R Z5826 u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z3233 u61 61) u64 64),Z4891⟩,⟨⟨(R u65 Z856 65),(R (R Z5520 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6428 u19 19),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3719,Z4997⟩,⟨⟨Z1126,(R Z5606 u102 102),Z1126,Z1126⟩,⟨(R (R Z2453 u109 109) u127 127),Z7063,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,(R (R u3 Z4249 3) u127 127),(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨Z247,Z5347,Z247,Z247⟩,⟨(R u84 Z1425 84),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2939 57),(R Z4802 u102 102)⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),Z5451,(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44)⟩,⟨(R u106 Z1740 106),Z5845,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3373,Z4937⟩,⟨⟨Z907,(R (R (R Z5538 u93 93) u102 102) u117 117),Z907,Z907⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6723 u4 4),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3803,(R Z5025 u117 117)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5635,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2547 121),(R Z7295 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4412 u93 93),Z5249⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5370 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5748 u102 102) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z3018,Z4832⟩,⟨⟨Z653,(R Z5480 u127 127),Z653,Z653⟩,⟨(R u108 Z1853 108),(R (R Z5870 u117 117) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3546,(R Z4958 u109 109)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5569 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 Z2273 108),(R (R Z6843 u4 4) u28 28),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3862,Z5042⟩,⟨⟨(R u57 Z1242 57),(R Z5658 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2637 u19 19) u35 35) u52 52),(R (R Z7591 u19 19) u28 28),(R (R (R Z2637 u19 19) u35 35) u52 52),(R (R (R Z2637 u19 19) u35 35) u52 52)⟩,(R (R u3 Z4525 3) u102 102),(R Z5277 u109 109)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5806 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z3071,(R Z4857 u102 102)⟩,⟨⟨(R u71 Z749 71),Z5500,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1937,(R Z6028 u4 4),Z1937,Z1937⟩,Z3594,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5587 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6927,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z4076,Z5199⟩,⟨⟨Z1320,Z5687,Z1320,Z1320⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7762 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4644 u109 109),(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5332 u93 93) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,(R Z5719 u102 102),Z1384,Z1384⟩,(R (R Z2875 u117 117) u127 127),(R Z4776 u109 109)⟩,⟨⟨Z522,Z5438,Z522,Z522⟩,⟨(R u65 Z1689 65),(R Z5830 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3302 126),(R Z4902 u127 127)⟩,⟨⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R Z5525 u93 93),(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R Z2077 u102 102),Z6492,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3756,(R Z5003 u102 102)⟩,⟨⟨(R u71 Z1161 71),(R Z5621 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2463,(R Z7077 u80 80),Z2463,Z2463⟩,(R u3 Z4289 3),(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z5355 u109 109),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,⟨(R u84 Z1429 84),(R Z5735 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4810⟩,⟨⟨(R u108 Z581 108),(R (R Z5456 u102 102) u109 109),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1761 u102 102),(R Z5851 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3437,Z4943⟩,⟨⟨Z915,(R (R Z5551 u93 93) u109 109),Z915,Z915⟩,⟨(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R Z6759 u4 4) u11 11),(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R (R Z2213 u11 11) u35 35) u44 44)⟩,Z3826,(R Z5030 u109 109)⟩,⟨⟨(R u84 Z1215 84),Z5640,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2570,(R (R Z7322 u19 19) u28 28),Z2570,Z2570⟩,(R (R u3 Z4453 3) u117 117),Z5253⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),Z5384,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u126 Z1544 126),(R (R Z5752 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z3022 57),Z4842⟩,⟨⟨(R u46 Z661 46),(R Z5486 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u108 Z1862 108),(R (R Z5964 u4 4) u11 11),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3564,(R Z4962 u117 117)⟩,⟨⟨(R u84 Z1010 84),(R Z5574 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6855 u4 4),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3868,(R Z5046 u127 127)⟩,⟨⟨(R u121 Z1271 121),(R (R Z5662 u102 102) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u116 Z2645 116),(R Z7647 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4540 u102 102) u117 117),(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z440,(R Z5416 u127 127),Z440,Z440⟩,⟨Z1606,(R Z5812 u117 117),Z1606,Z1606⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4875 u127 127)⟩,⟨⟨Z774,(R Z5507 u127 127),Z774,Z774⟩,⟨(R u71 Z2013 71),(R Z6232 u11 11),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3615,(R Z4980 u102 102)⟩,⟨⟨Z1077,Z5593,Z1077,Z1077⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6941 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,(R (R u3 Z4105 3) u117 117),(R Z5207 u127 127)⟩,⟨⟨Z1331,Z5691,Z1331,Z1331⟩,Z2735,Z4688,(R (R Z5309 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20204 ok20204)
