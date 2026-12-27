import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 936849887898239002) (lf 90117)) (node (lf 103914386137229) (lf 1035911484024455192) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 128656282812468) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 1044926382142177288) (lf 14832853205) (lf 14832853205))) (node (node (lf 684626317392527492) (lf 85770966990876) (lf 7305703376888051138596) (lf 684626317392527492)) (node (lf 2885984291) (lf 981879287236100124) (lf 2885984291) (lf 2885984291)) (node (lf 14295834821) (lf 119860996030548) (lf 14295834821) (lf 14295834821)) (node (lf 15571108004) (lf 7674566187574735667212) (lf 15571108004) (lf 15571108004))) (node (node (lf 5435957257) (lf 14630158347) (lf 8781532981377116962864) (lf 5435957257)) (node (lf 1351106279510458404) (lf 918828887084204072) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 9150621000632472748108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712007864) (lf 1044919785877618708) (lf 16712007864) (lf 16712007864))) (node (node (lf 18143619768341) (lf 119860995194891) (lf 1071984267951456326) (lf 18143619768341)) (node (lf 1499191) (lf 981884785868062764) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 5682227753418909384712) (lf 123709085556881) (lf 123709085556881)) (node (lf 3490077) (lf 6494001593950499291158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3457383) (lf 7305649331493499338784) (lf 1335431)) (node (lf 6375596055) (lf 1035930179077980184) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 136354072559668) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 7305766411889671651336) (lf 15101321423) (lf 15101321423))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 828759099599880230) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 7084369465202851627036) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 1053952276852965440) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 7305703363693911605260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675923) (lf 128655075369014) (lf 936856486981271620) (lf 1543675923)) (node (lf 846771849111306380) (lf 954863182198259752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 9150621011627589025888) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105569) (lf 7305658332095684329492) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349911) (lf 128657893941344) (lf 101715631349911) (lf 101715631349911)) (node (lf 855785096552530086) (lf 981894681472860204) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698569875) (lf 828743704423596040) (lf 14698569875) (lf 14698569875)) (node (lf 3457321) (lf 855766398478565398) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 882806692772347936) (lf 4630618117)) (node (lf 35736342732825) (lf 8486421091800106762264) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933327044768) (lf 1053947878135300150) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457315920) (lf 6051198665889813790732) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980976582794) (lf 14630838312) (lf 891803991590617126) (lf 7527046286980976582794)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1053965470992695360) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 7674728317161321299980) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801155093) (lf 900825487650652224) (lf 130857454469230) (lf 46732801155093)) (node (lf 11745452199) (lf 1035933474257109032) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 114359142055956) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 1044939577087213588) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 7526974227183351070744) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 1053965469650518060) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967005335) (lf 7674521149379438624776) (lf 14967005335) (lf 14967005335)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 83572212269080) (lf 891800693055733792) (lf 188423)) (node (lf 123705863938201) (lf 85765396955164) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 900825491073204288) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 6125012663782550487052) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1433739) (lf 954857684640038923) (lf 936842186887659562) (lf 1433739)) (node (lf 129205167038635) (lf 1053958871506911260) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044945627757707400) (lf 8486511190180933402696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 24696963152) (lf 6493929535256949604372) (lf 24696963152) (lf 24696963152))) (node (node (lf 954848892909928580) (lf 954873081225707592) (lf 891820484265033796) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 128657893621800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465229) (lf 12349472816) (lf 5436465229) (lf 5436465229)) (node (lf 3162391) (lf 127553281654804) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635348) (lf 7084324427007554584600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 123157785346100) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769369) (lf 7674566185375712411656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162439) (lf 7453232287984164061210) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 7305793443383040573466) (lf 155659)) (node (lf 8117414157133615939732) (lf 7084369463003828371480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7084410014100092207262) (lf 1008918473160097844) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803498022609030) (lf 85765396856839) (lf 891813892295540772) (lf 900803498022609030)) (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 123159933567072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 738667310608580620) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 126453166161972) (lf 1044943977012838448) (lf 9731940489)) (node (lf 97318390292645) (lf 1035922479140667432) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1117012568583372884) (lf 44535388921869) (lf 44535388921869)) (node (lf 1810621) (lf 7010483405318030360596) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 128657088667732) (lf 999913472794493008) (lf 48930482233367)) (node (lf 170428463505430) (lf 119859251085356) (lf 170428463505430) (lf 170428463505430)) (node (lf 941365585509941392) (lf 6272523563778688778248) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244321) (lf 6494019608349008805910) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3408241) (lf 828753601639006240) (lf 1597579)) (node (lf 12819112095) (lf 981890282084106264) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 128658296324148) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321375) (lf 882780299661443080) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743109) (lf 9060122664) (lf 7674638259462424887334) (lf 95117487743109)) (node (lf 56628540153895) (lf 1053942378832248860) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843527) (lf 1053954475876253760) (lf 15503843527) (lf 15503843527)) (node (lf 1071984270166999206) (lf 1044931879968833548) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403094675) (lf 109963646165064) (lf 936857586492899398) (lf 10403094675)) (node (lf 3288719399) (lf 105565599039528) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769924) (lf 12349145096) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17248821441) (lf 1044928581970771988) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094446217) (lf 128658296324107) (lf 101715094446217) (lf 101715094446217)) (node (lf 855784546461073558) (lf 7822338316140471222316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 186922882998292) (lf 7453151213295266594824) (lf 186922882998292) (lf 186922882998292)) (node (lf 3244331) (lf 882787996242837526) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 101165807894560) (lf 10000343173)) (node (lf 53330676293657) (lf 8486457120597125791768) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 981894682143948854) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 7305577262904345001996) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385041) (lf 126452897726504) (lf 999890383050309670) (lf 385041)) (node (lf 26940786647049) (lf 7822320292945868685340) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 981896882375196744) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207784521898) (lf 891789697939456012) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83418980732527781374738436) (lf 119859653435456) (lf 8781532989073698357310) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 119860189790248) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 111061009776666) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 7674728321559367811092) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 1053928084912439320) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 102266795638836) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888278) (lf 6051225685288554807304) (lf 14899888278) (lf 14899888278)) (node (lf 3473719) (lf 7231844337501482516506) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1237127) (lf 864774695634010123) (lf 127554086961184) (lf 1237127)) (node (lf 106113677861009) (lf 954848888546983964) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 128655746875456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 7305604284502109274124) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 882806693846089776) (lf 1695879)) (node (lf 129205167022243) (lf 128657491460124) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175202411205714526218) (lf 981901280690208844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859795) (lf 675621313871790100) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 119860190339144) (lf 1044949475913236548) (lf 10256524826167014998022)) (node (lf 105564995960976) (lf 819749693805723692) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 13960151120) (lf 5436448841) (lf 5436448841)) (node (lf 3293463) (lf 7453178242589612261398) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 981879286967664664) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 900825483422728244) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733439179) (lf 6493992579054663139336) (lf 121510733439179) (lf 121510733439179)) (node (lf 3342663) (lf 7305676349792728727578) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 1044943975536443418) (lf 548899)) (node (lf 2214846491) (lf 1053942378563813400) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 119860995194932) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832738461) (lf 792708307113869320) (lf 14832738461) (lf 14832738461))) (node (node (lf 352267) (lf 102265050595339) (lf 7305766427282834440228) (lf 352267)) (node (lf 15235080355) (lf 900805692213329948) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 128657894359136) (lf 1630279) (lf 1630279)) (node (lf 196819494158374) (lf 7305658327697637818380) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 10805715081) (lf 15704612916) (lf 999895880608448560) (lf 10805715081)) (node (lf 103915460059277) (lf 109955995041832) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495239061920104460) (lf 9150621005030519259220) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17248805055) (lf 720657310145576980) (lf 17248805055) (lf 17248805055))) (node (node (lf 48929945329673) (lf 126458467762187) (lf 127558247759960) (lf 48929945329673)) (node (lf 101717107957911) (lf 7379562415175108132908) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 7453115184498247565320) (lf 1745107) (lf 1745107)) (node (lf 3227941) (lf 7305703369191469744150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 1044926383752790048) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 7527172385566955733016) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 900822192269885494) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 8191246156226359771144) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 12483354664) (lf 936849888703545382) (lf 112711552868493)) (node (lf 88859811120685952419553286) (lf 954865386053599260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 8486457142587358347328) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 936849886958714892) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 14631256203) (lf 111063023157322) (lf 12013723795)) (node (lf 4228243499) (lf 14631256104) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989720716) (lf 93467883945996) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3252619) (lf 792714904183635988) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278484) (lf 136355146457208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184537) (lf 8265096202707324796972) (lf 136902151184537) (lf 136902151184537)) (node (lf 117112149942421) (lf 5903633718300100444168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457325) (lf 1044943975268007958) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 7674701306558673305632) (lf 11074117765)) (node (lf 88521357631641) (lf 1035947771264024600) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 6051207673089068548108) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647215) (lf 94561490010123) (lf 792726998811541546) (lf 647215)) (node (lf 1333091880732491784) (lf 9150485866255372320796) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912455614601) (lf 8265096218100487585864) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994831) (lf 936825694213242892) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 86321931657349) (lf 1008911876090232843) (lf 1044943977952362558) (lf 86321931657349)) (node (lf 35737416622125) (lf 1117004865827602472) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 96768029491236) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 891794095985967124) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 864774695634141208) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 119858981683252) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332425) (lf 7305604282303086018568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375425) (lf 720660608680460314) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134925950981) (lf 954846692946640920) (lf 7674593222366639472676) (lf 40134925950981)) (node (lf 7084274890716363292816) (lf 128653329760284) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 112713432342723) (lf 119860190724168) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 127555698294832) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 9150593952646429409308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 9150539935839179931724) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 128656283361352) (lf 1071964470836396100) (lf 100615582834835)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 114362363281476) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 819738698689445912) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 1035933474257109044) (lf 12953575611) (lf 12953575611)) (node (lf 122610245001371) (lf 738665111585325064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 8191120065332397817882) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 127553684307994) (lf 1204357)) (node (lf 2080595991) (lf 918836588766134296) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 1117009263874179124) (lf 106115691421881) (lf 106115691421881)) (node (lf 1576312652513787934) (lf 936849886690279432) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1400971) (lf 119857236639755) (lf 999889283538681892) (lf 1400971)) (node (lf 1351717) (lf 1008892084880834588) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 765688908372852748) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 954863185621057590) (lf 104465953390654) (lf 14027071633)) (node (lf 103915460010125) (lf 123151745187880) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1117015867520909408) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181687998) (lf 828752501322055700) (lf 17181687998) (lf 17181687998))) (node (node (lf 88520954929301) (lf 136354072559627) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794259) (lf 5903624711100845686792) (lf 1794259) (lf 1794259)) (node (lf 3260711) (lf 891813891356016662) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 1053952274168610840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 7379562420672666271798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690018385) (lf 1044949471886704648) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 112159246352424) (lf 7305793449980110340134) (lf 112711552966797)) (node (lf 819750800901554310) (lf 1116994972639232028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1035947773948379200) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 7305766414088694906892) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7748434236364146507923) (lf 15704997899) (lf 122058139484248) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 900825483422728232) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 87970862596116) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 127555698065428) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 136351858475160) (lf 1008926174841929772) (lf 136351858475160) (lf 136351858475160)) (node (lf 117112082825364) (lf 828744803935240200) (lf 117112082825364) (lf 117112082825364)) (node (lf 3375413) (lf 8781587010278994346006) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 774702707851493400) (lf 7674728328156437577760) (lf 13221798021)) (node (lf 123705863954585) (lf 1053965468308340760) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 1008926175513018422) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 7674521151578461880332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1302673) (lf 900814492534374444) (lf 7453376411968333201450) (lf 1302673)) (node (lf 102816082665643) (lf 9150503880653881835548) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 1008926176720977992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 5682272796012252938260) (lf 16040911055) (lf 16040911055))) (node (node (lf 702645114753925252) (lf 128655746490432) (lf 127556100227134) (lf 702645114753925252)) (node (lf 4362477609) (lf 1117009263874179112) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 96768163708966) (lf 16040714439) (lf 16040714439)) (node (lf 3293455) (lf 8781559987581718446100) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 128653061324824) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 109963645616180) (lf 12685107373) (lf 12685107373)) (node (lf 48933972287513) (lf 6125039683181291503624) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506497) (lf 7305649328194964455450) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 1035911486239457304) (lf 765702102512386084) (lf 79791760533807327459983364)) (node (lf 8265006124671624741008) (lf 837764099160244252) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758931139) (lf 1117002671233892424) (lf 13758931139) (lf 13758931139)) (node (lf 15638225061) (lf 828750301761896460) (lf 15638225061) (lf 15638225061))) (node (node (lf 3288473613) (lf 109955995041803) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 1117012568046501964) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924184) (lf 7305604288900155785236) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282159251) (lf 1035940071326973963) (lf 999907975236354118) (lf 12282159251)) (node (lf 20669964324) (lf 1116987273641361452) (lf 20669964324) (lf 20669964324)) (node (lf 114912858317001) (lf 122059750096976) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293467) (lf 6272631657866327261206) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230797) (lf 918817891967991832) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 954873077803057204) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 7231871349203642138632) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490125) (lf 7453277323980437848090) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 101165405241370) (lf 155653)) (node (lf 121506572181645) (lf 128653061423128) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 1117002666804314164) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 6494019600652427411464) (lf 14832853197) (lf 14832853197))) (node (node (lf 7379382255801213173892) (lf 85764591550475) (lf 7674638258362913259556) (lf 7379382255801213173892)) (node (lf 2886000675) (lf 8264916049926136627228) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 1008922877246570580) (lf 117111478853765) (lf 117111478853765)) (node (lf 127558517031076) (lf 720652912099065868) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 3288604689) (lf 14630871092) (lf 7453376415266868084784) (lf 3288604689)) (node (lf 1351106279510458380) (lf 954857684640038952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 1008926177526284372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140754200363192) (lf 6051252713483388846100) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 13745439023113) (lf 1008922873824018516) (lf 1044949476315889738) (lf 13745439023113)) (node (lf 34638307581975) (lf 8264961094718503436332) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 5903588682303826657288) (lf 123709085524113) (lf 123709085524113)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3539303) (lf 7674584212968361459744) (lf 1597575)) (node (lf 6375858207) (lf 128655343943704) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 1035951066443415604) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843423) (lf 855758701897170952) (lf 1843423) (lf 1843423))) (node (node (lf 81000833945388945089052676) (lf 94560953106443) (lf 7231916401692590342182) (lf 81000833945388945089052676)) (node (lf 94569074278532) (lf 7822239228152575868956) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503794375) (lf 9150485886046581620800) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 7453277316283856453644) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 128655074705419) (lf 107764488273988) (lf 1812111379)) (node (lf 846773498580074636) (lf 119858981683240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 1117021365481701472) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105537) (lf 7674593213570546450452) (lf 2105537) (lf 2105537))) (node (node (lf 101715094462601) (lf 128657893621771) (lf 101715094462601) (lf 101715094462601)) (node (lf 855785096552530070) (lf 8265042159511796252716) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1744981) (lf 7010429355525432049672) (lf 1744981) (lf 1744981)) (node (lf 3522857) (lf 1044939577221431318) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 891813892027105312) (lf 2483200005)) (node (lf 53328528777241) (lf 1053954473191899160) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602263833815416992) (lf 9150449851752004452406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457315872) (lf 6124985642184786214924) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7527046286980775231620) (lf 14630060043) (lf 1044943976341749798) (lf 7527046286980775231620)) (node (lf 26940786663461) (lf 8486367050803601473564) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 9150593972437638709312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857656139978) (lf 882782498684698636) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 29139004465157) (lf 954868683179196480) (lf 7305793463174249873470) (lf 29139004465157)) (node (lf 12819226795) (lf 128655745876008) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 9932832788) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 8781505944386189901844) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 7822122132363240767512) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 9150593961442522431532) (lf 103916399583387) (lf 103916399583387)) (node (lf 14161600663) (lf 675614716802023432) (lf 14161600663) (lf 14161600663)) (node (lf 3522869) (lf 6125039693076896153626) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 1044943975939096608) (lf 319495)) (node (lf 106113677893777) (lf 102265050693660) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336097181763) (lf 954868686601748544) (lf 42336097181763) (lf 42336097181763)) (node (lf 1153045214430625952) (lf 6272586616372495335436) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1695883) (lf 119858310512647) (lf 1044949474168406058) (lf 1695883)) (node (lf 102816082649251) (lf 9150539909450900865052) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044949476249747592) (lf 1053965471529566280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 24696963120) (lf 828744804740546580) (lf 24696963120) (lf 24696963120))) (node (node (lf 954848893111279748) (lf 119860189790215) (lf 8191246189211708604484) (lf 954848893111279748)) (node (lf 105564995961004) (lf 1117015860944044072) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465225) (lf 107763951239216) (lf 5436465225) (lf 5436465225)) (node (lf 3211543) (lf 1071938082557329428) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635340) (lf 7379472332187444281368) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864795044787617948) (lf 126456320278580) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66526426767385) (lf 720650713075810312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 6494019610548032061466) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 7453376403172240179226) (lf 548875)) (node (lf 8117414157133615939724) (lf 7527091320773662916632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 1035940071326974004) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 7231916385199915925512) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 85770967089180) (lf 936849888569327652) (lf 1138699)) (node (lf 15235063971) (lf 819740897712701468) (lf 15235063971) (lf 15235063971)) (node (lf 13758931077) (lf 15705260218) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 1044925282898968588) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 15703900167) (lf 1044946176036126768) (lf 10805715085)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8486511196778003169364) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181671612) (lf 7231844334202947633172) (lf 17181671612) (lf 17181671612))) (node (node (lf 48929945346057) (lf 1117009264881107028) (lf 127557308186704) (lf 48929945346057)) (node (lf 170427993604118) (lf 1008908582655885356) (lf 170427993604118) (lf 170427993604118)) (node (lf 1008921229322190992) (lf 6493884492663606050824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 7305676347593705472022) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3441009) (lf 7305658338692754096160) (lf 1335443)) (node (lf 14966595743) (lf 8265006119719660945432) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 1117019159478976564) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 7453376393276635529224) (lf 14967070927) (lf 14967070927))) (node (node (lf 112709673787525) (lf 3489988619) (lf 792724799788285990) (lf 112709673787525)) (node (lf 30239724199971) (lf 9150404801462079504412) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 9150503900445091135552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044962122311188646) (lf 882806691430170636) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12013707411) (lf 112162668904459) (lf 108863999901766) (lf 12013707411)) (node (lf 4228259887) (lf 109963645616168) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 114358336749576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 828759098391920660) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 128658296627302) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 981896880496148524) (lf 106115288719513) (lf 106115288719513)) (node (lf 186922681532436) (lf 7674512142180183867400) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 127555698163744) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 1053958871238475800) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 1053952276181876790) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7453151215494289850380) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 253963) (lf 126450682626059) (lf 127554489614374) (lf 253963)) (node (lf 1333091880732508196) (lf 981894680399118364) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128106595147973) (lf 8486421118188385828936) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071985919098699946) (lf 8191246158425383026700) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 86321931657363) (lf 119859652853771) (lf 7453376422963449479230) (lf 86321931657363)) (node (lf 16040583343) (lf 954875276826345512) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 96767761055776) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 882786896731209748) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 9150287705672744402968) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 864791188308672564) (lf 102816351084699) (lf 102816351084699)) (node (lf 14094483606) (lf 6125012661583527231496) (lf 14094483606) (lf 14094483606)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 900803497418096664) (lf 1071984265401319456) (lf 1368199)) (node (lf 123705863905425) (lf 119857236738076) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953832472922519257092) (lf 1116998273187381312) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 7453178237092054122508) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 1035922479140667403) (lf 891813893100847152) (lf 1433759)) (node (lf 6862972516324592599178) (lf 1117012564825276444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 8265096220299510841420) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 1044917586854330388) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 1008916276754251848) (lf 8781587035567761784900) (lf 10256632912558071889926)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388905489) (lf 1507416) (lf 44535388905489) (lf 44535388905489)) (node (lf 3326231) (lf 1044919786011836438) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 8264916047727113371672) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179319744348190) (lf 954868679756480564) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 121510733439131) (lf 828752500516749320) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408201) (lf 7453250302382673575962) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 909811793030365210) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 9150404799263056248856) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1008922871206674484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265136760400524181660) (lf 1044931879700398088) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 614411) (lf 864776894657298443) (lf 7674737337554715590692) (lf 614411)) (node (lf 12013887651) (lf 918820090991247388) (lf 12013887651) (lf 12013887651)) (node (lf 43435608825923) (lf 1117015865373425760) (lf 43435608825923) (lf 43435608825923)) (node (lf 1612349146650951718) (lf 7674593209172499939340) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 11879456905) (lf 136347495333899) (lf 127555160703024) (lf 11879456905)) (node (lf 103915728511141) (lf 112155286732840) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495239061920055308) (lf 1117021364676395092) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040845503) (lf 1044923084412551188) (lf 16040845503) (lf 16040845503))) (node (node (lf 48930482233353) (lf 15705260043) (lf 130857453863000) (lf 48930482233353)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 630578720528236552) (lf 14698586323) (lf 14698586323)) (node (lf 3309861) (lf 7674638250666331865110) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3539313) (lf 7305676353091263610912) (lf 1089541)) (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 1008908583326974006) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 1044943974328483848) (lf 1827023) (lf 1827023))) (node (node (lf 95118293049477) (lf 105562176487464) (lf 101166210547750) (lf 95118293049477)) (node (lf 100617059360931) (lf 119859250954268) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1053958873922830400) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 101164465717260) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 123157785665632) (lf 127556906319946) (lf 14161207443)) (node (lf 4228243495) (lf 123157785346088) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 96766418878476) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 1044931880505704468) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 702645107438092312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532897432) (lf 8486457131592242069548) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510330671253) (lf 6051207670890045292552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3506477) (lf 1044946174291296278) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 702645113813434392) (lf 855771896036704288) (lf 13221601413)) (node (lf 106113677910173) (lf 128657491427352) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 981901279213813814) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 6272568601973985820684) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81605370723245044590002182) (lf 102266124468235) (lf 1044931881982099498) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 7822338307344378200092) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 8486457146985404858440) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411994799) (lf 999876089399148556) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525703317) (lf 1035933474257109003) (lf 1044946176975650878) (lf 117108525703317)) (node (lf 35737416605737) (lf 119860995194920) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 12349374500) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 1044943975133790228) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 954846689523728408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 1008906378532012084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769429) (lf 7453178234893030866952) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408193) (lf 1044923084815204378) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 119856969080856) (lf 747687704002871332) (lf 40134926016521)) (node (lf 8264866511433774596240) (lf 1116978477548240924) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 117111478853827) (lf 1008916280176803912) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 6051252709085342334988) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 100059182432267) (lf 7231979457584931782704) (lf 1187857)) (node (lf 8633913991695749628042) (lf 1053968767111708700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1008926176989413452) (lf 129207314784459) (lf 129207314784459)) (node (lf 25233924184) (lf 6493947549655459119124) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268893331) (lf 119860458741836) (lf 1044946177512521798) (lf 10268893331)) (node (lf 12550824099) (lf 119858310578220) (lf 12550824099) (lf 12550824099)) (node (lf 5436416017) (lf 114362497499206) (lf 5436416017) (lf 5436416017)) (node (lf 3195163) (lf 7674566193072293806102) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 102264782356504) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 128655745876020) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1044925282630533128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 1044928582373425178) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 6125057710773940551712) (lf 1335429)) (node (lf 4228112411) (lf 954865385785163800) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 123159932829748) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321435) (lf 101164197281800) (lf 15101321435) (lf 15101321435))) (node (node (lf 1663115) (lf 1008892087498440732) (lf 127554355396644) (lf 1663115)) (node (lf 29140078370853) (lf 1035913683047710748) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106405347334) (lf 981894682815037504) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777063) (lf 1044928581433901068) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 119858981683211) (lf 127556101013566) (lf 14027202705)) (node (lf 846773498580123812) (lf 136347495333928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849541) (lf 1117019166055792742) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753462083774) (lf 738671708655091732) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 84122774184073) (lf 136354072715384) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1053947877464211500) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 6051198663690790535176) (lf 1728707) (lf 1728707)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 7674638256163890004000) (lf 4630585349)) (node (lf 1318945) (lf 9150485864056349065240) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 7822284278442500816950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018337) (lf 999873890375893000) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6346382602072256233604) (lf 112155286634507) (lf 7674728331454972461094) (lf 6346382602072256233604)) (node (lf 1035923583015338118) (lf 7379562406379015110684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 128657491755072) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 7453340366678639755276) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 15704998027) (lf 15570763864) (lf 1220629)) (node (lf 11879702695) (lf 954868679756480552) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 91269397528596) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 7305766418486741418004) (lf 3514795) (lf 3514795))) (node (node (lf 10404098780955983101962) (lf 837755302798655512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1116998273120780440) (lf 128657491591212) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990909030104334484) (lf 7010438362724686807048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3391797) (lf 999881586957287446) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 774702701744422923) (lf 882793493800976416) (lf 7231862348606289805445)) (node (lf 123708011454623) (lf 9150593950447406153752) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 128657491673142) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 675616915825278988) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433745) (lf 900814492802809900) (lf 7674737340853250474026) (lf 1433745)) (node (lf 129204361732267) (lf 981901277468983324) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 1035947774485250120) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911023) (lf 5903633724897170210836) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 1116998269764829248) (lf 1071961172301512766) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 123159932829736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040845519) (lf 12349390886) (lf 16040845519) (lf 16040845519)) (node (lf 3178773) (lf 936830092259754004) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 1116976278524985368) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 112162668904500) (lf 12685107357) (lf 12685107357)) (node (lf 66526426865689) (lf 6493974564656153624584) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522881) (lf 7453223280784909303834) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 128653062135832) (lf 1044928583044513828) (lf 79791760605864921497911300)) (node (lf 8265006124671490523280) (lf 7084324429206577840156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295802051) (lf 119860459159628) (lf 14295802051) (lf 14295802051)) (node (lf 15235326117) (lf 7231844329804901122060) (lf 15235326117) (lf 15235326117))) (node (node (lf 5435957261) (lf 112155286732811) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 24741897609229) (lf 819749693805658152) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 8486511192379956658252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956185273) (lf 7453178241490100633620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282224791) (lf 128656551280651) (lf 127556637098054) (lf 12282224791)) (node (lf 20669964308) (lf 7084369473998944649260) (lf 20669964308) (lf 20669964308)) (node (lf 123709085573321) (lf 15570960464) (lf 123709085573321) (lf 123709085573321)) (node (lf 3391773) (lf 6493992586751244533782) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 954846689523826712) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 119860189790260) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 7305658325498614562824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3539277) (lf 792718202718519322) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 127555698114586) (lf 286725)) (node (lf 6936696433977169445004) (lf 1116976278525083672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292335) (lf 954875276826345524) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 7305676339897124077576) (lf 14832853149) (lf 14832853149))) (node (node (lf 900799099506311300) (lf 774704906874748956) (lf 792723700276658212) (lf 900799099506311300)) (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 128657089052756) (lf 13490495621) (lf 13490495621)) (node (lf 15168209060) (lf 1044923083875680268) (lf 15168209060) (lf 15168209060))) (node (node (lf 5436088337) (lf 123154631229492) (lf 7674737344151785357360) (lf 5436088337)) (node (lf 1351104630041640972) (lf 119858310512680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 1035947775290556500) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 6125039689778361270292) (lf 2105565) (lf 2105565))) (node (node (lf 48929945346069) (lf 1035944471588290644) (lf 999910174259609674) (lf 48929945346069)) (node (lf 1396149973036613654) (lf 900822191598796844) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1008921229322191048) (lf 6051162634893771505672) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178785) (lf 7674593214670058078230) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3285391) (lf 738678305724858400) (lf 1204363)) (node (lf 10805829787) (lf 1116994972370796568) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 128657893621812) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 7305703377987562766374) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 981884784794320924) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 7822338327135587500096) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 7674638245168773726220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 128655075401782) (lf 127556503666756) (lf 1812127763)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1117021365884354662) (lf 121510062301325) (lf 121510062301325)) (node (lf 17249018081) (lf 747678907909849108) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 1117015861950873696) (lf 88520954912905) (lf 88520954912905)) (node (lf 828762948696850582) (lf 8486403088396713525292) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48933972254741) (lf 7231790284410349322248) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 909828290536620064) (lf 4630683653)) (node (lf 53328528777233) (lf 981901277200547864) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 7527172402059630149686) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 828743704692031500) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 123154362794024) (lf 936839987864404006) (lf 139275)) (node (lf 22542605918217) (lf 1053947876390469660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 9150620994035402981440) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130857656139946) (lf 7453376395475658784780) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801187861) (lf 954868679756480523) (lf 7674728344649111994430) (lf 46732801187861)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 114359276273686) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 7305793440084505690132) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 8264843990133075312664) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 9150620983040286703660) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966907031) (lf 1044917586049024008) (lf 14966907031) (lf 14966907031)) (node (lf 3359031) (lf 6272613645666841002010) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 102264783036440) (lf 936836689329520672) (lf 581639)) (node (lf 123705863938193) (lf 864776894657396764) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 119859653853248) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892579) (lf 828747003226963980) (lf 1892579) (lf 1892579))) (node (node (lf 1302663) (lf 119858310512651) (lf 127554758049834) (lf 1302663)) (node (lf 129204361715875) (lf 1008926173768187932) (lf 129204361715875) (lf 129204361715875)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317522141232) (lf 7010438369321756573716) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1237015) (lf 119860190306376) (lf 1044943978355015748) (lf 1237015)) (node (lf 97318457409680) (lf 1117019159478976552) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223439) (lf 114361021104176) (lf 6510223439) (lf 6510223439)) (node (lf 3227927) (lf 6272586621870053474326) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 7527046284777389129752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 15704997940) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1044923083607244808) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227975) (lf 828755800259641370) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7674737332057157451802) (lf 286739)) (node (lf 8117414155484147122316) (lf 7822239225953552613400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356162593) (lf 128656551280692) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045))) (node (node (lf 106507) (lf 85765396856843) (lf 101166076330020) (lf 106507)) (node (lf 11476983971) (lf 102265050791964) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 136354073100408) (lf 14295801989) (lf 14295801989)) (node (lf 196819964190790) (lf 6494001588452941152268) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 11879456909) (lf 15704580148) (lf 936845485422542896) (lf 11879456909)) (node (lf 103915460059301) (lf 12482674728) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1053965472334872660) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936159) (lf 7305631310497920057364) (lf 17248936159) (lf 17248936159))) (node (node (lf 18143619751945) (lf 123159932829703) (lf 1071971067906162768) (lf 18143619751945)) (node (lf 105015777091763) (lf 128655344107564) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 828739306377019400) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293473) (lf 1044928582104989718) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597587) (lf 3457393) (lf 7674593220167616217120) (lf 1597587)) (node (lf 10671579287) (lf 1053947876122034200) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 136355146301492) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827035) (lf 7674737322161552801800) (lf 1827035) (lf 1827035))) (node (node (lf 95118293082253) (lf 100064618266664) (lf 1044931881713664038) (lf 95118293082253)) (node (lf 88858040197222780681601030) (lf 864793393506025500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 981901279884902464) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 891813890684928012) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14161191059) (lf 116560715481099) (lf 127556637884486) (lf 14161191059)) (node (lf 7449485359) (lf 112162668904488) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769868) (lf 9127526408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3195139) (lf 7010555462912068419604) (lf 3195139) (lf 3195139))) (node (node (lf 6789122479188201341064) (lf 1117019160754192486) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 8265060173910305767468) (lf 136902151184567) (lf 136902151184567)) (node (lf 1531272257522401300) (lf 666607517547266056) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3391789) (lf 891795195497594902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 83571943604235) (lf 7231979448788838760480) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 9150539907251877609496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 981896881167237174) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7674512144379207122956) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385035) (lf 136348502523944) (lf 1071984265803972646) (lf 385035)) (node (lf 1333088032240467976) (lf 8265042150715703230492) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 110514274869385) (lf 9150503904843137646664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1044943974596919308) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 119859653468224) (lf 7674737351848366751806) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 119860458258472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966989007) (lf 114359947362336) (lf 14966989007) (lf 14966989007)) (node (lf 3260685) (lf 8781532965983954173972) (lf 3260685) (lf 3260685))) (node (node (lf 6862900449933387776138) (lf 774702701744554008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221098) (lf 900819985864507444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14899789974) (lf 6272586614173472079880) (lf 14899789974) (lf 14899789974)) (node (lf 3309887) (lf 7453205266386399789082) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 900803497686532120) (lf 828753601907441700) (lf 1630343)) (node (lf 123708011454617) (lf 1008892084880736284) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953868501719538221060) (lf 918844287629230152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 7674539165976971395084) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 128654403534859) (lf 936849889374634032) (lf 1695903)) (node (lf 8633859947400709554314) (lf 8486511165991677591580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 8486457149184428113996) (lf 129206509478091) (lf 129206509478091)) (node (lf 1728691) (lf 6051225691885624573972) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 1008916277022687304) (lf 999906875724726340) (lf 10256632915856673923078)) (node (lf 12550856883) (lf 900814488306352172) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 1900728) (lf 6510223437) (lf 6510223437)) (node (lf 3408153) (lf 6493974572352735019030) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638235) (lf 1053936881005592600) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405495) (lf 119859652853812) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 7305649318299359805448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457353) (lf 7674611231267590848538) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 8191264180520473935898) (lf 1106053)) (node (lf 4228128799) (lf 864793393237590040) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1035944469373550644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911))) (node (node (lf 1155211) (lf 954848891969896476) (lf 891802892078989348) (lf 1155211)) (node (lf 15235113123) (lf 954848888547082268) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1117019163908309094) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 747674509863337996) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14026940553) (lf 136348770959412) (lf 1071953475720118320) (lf 14026940553)) (node (lf 97318390243469) (lf 116553870114856) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1035951074228093024) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181819102) (lf 6125057704176870785044) (lf 17181819102) (lf 17181819102))) (node (node (lf 10330573011789929414664) (lf 15705260171) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 981890283426283564) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 792716003695263766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3252619) (lf 828759099197227040) (lf 872488965)) (node (lf 14966579351) (lf 981894680130682904) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 128655344189494) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 909801897425715208) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093893) (lf 105557411561483) (lf 127555698212902) (lf 112710479093893)) (node (lf 127005875298467) (lf 1008908581582143516) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 9150539929242110165056) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 127555697999884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013756563) (lf 123157785698400) (lf 114361558040656) (lf 12013756563)) (node (lf 7449468967) (lf 15704997928) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 12349177868) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 6346382606463792283672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136352328261814) (lf 1053958872580653100) (lf 136352328261814) (lf 136352328261814)) (node (lf 120960574963908) (lf 6124994647185017716744) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178801) (lf 936831191771381782) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 83571943735320) (lf 1044939577892519968) (lf 11074183301)) (node (lf 123705863954589) (lf 1117012564556840984) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 6493929530858903093260) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187979) (lf 864785690750451719) (lf 127555698245674) (lf 1187979)) (node (lf 10994466657705893576714) (lf 8265060165114212745244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107132035269) (lf 1053958874459701320) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943823) (lf 127552744783884) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235077) (lf 128655745875975) (lf 936853182003937342) (lf 117108257235077)) (node (lf 3288703017) (lf 1008922871206674472) (lf 3288703017) (lf 3288703017)) (node (lf 16040714443) (lf 114360215797796) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 8781541973183208931348) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 119856968302616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1116992771199516724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332377) (lf 693629115311538184) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440961) (lf 6125057707475405668378) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 1008889888475185176) (lf 1044926384021225508) (lf 40134926082057)) (node (lf 8265006124671624773784) (lf 774704901304713244) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13490495683) (lf 1035937877941076040) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 6125039685380314759180) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 12482674699) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1035947774753685580) (lf 129206509461699) (lf 129206509461699)) (node (lf 3080313) (lf 828747003763834900) (lf 3080313) (lf 3080313))) (node (node (lf 10671562903) (lf 119860458258443) (lf 936857580050448454) (lf 10671562903)) (node (lf 12550824083) (lf 1008900880973856812) (lf 12550824083) (lf 12550824083)) (node (lf 6510223377) (lf 13288276038) (lf 6510223377) (lf 6510223377)) (node (lf 3244315) (lf 720658409657204758) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 864774695634239512) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575607) (lf 1116998268757737524) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 6494001586253917896712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391821) (lf 7231916395095520575514) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 6493992592248802672672) (lf 1597573)) (node (lf 6375596059) (lf 119859250921496) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 126458467762228) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 127555697967112) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 1071946878650351652) (lf 1155085)) (node (lf 10773096719422698307588) (lf 128653329858588) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113812943986883) (lf 8265042170506912530496) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7674638256168252833928) (lf 1008906381149601846) (lf 891820490707484740) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 102266795638824) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 136355147104376) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973728446) (lf 6494001592850987663380) (lf 15973728446) (lf 15973728446))) (node (node (lf 101715094462613) (lf 1035951068658057312) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 6124985639985762959368) (lf 1728659) (lf 1728659)) (node (lf 3408169) (lf 101165136805910) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 792721501253402656) (lf 1409392645)) (node (lf 53328528793629) (lf 981896879153971224) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595545760) (lf 981890284097372214) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 127552476348424) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 116557292929064) (lf 882796792335859750) (lf 7526974222789667537028)) (node (lf 1035927981061849222) (lf 7822284264148849655836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1117012567241195584) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 7674701295563557027852) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 136351925198968) (lf 130854232637528) (lf 29139004497941)) (node (lf 12819243183) (lf 119859652853800) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 96766955749396) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 7674701299961603538964) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 7084252369413516525592) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136352328261784) (lf 1117012565899018284) (lf 136352328261784) (lf 136352328261784)) (node (lf 120960574849172) (lf 7231799291609604079624) (lf 120960574849172) (lf 120960574849172)) (node (lf 3424565) (lf 127553415872534) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 83566373568519) (lf 8781532972581023940640) (lf 1105927)) (node (lf 88521223381137) (lf 1117021360649863192) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 1117012566570106934) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 1044917586317459468) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1044943976610185258) (lf 1695889)) (node (lf 102815948431523) (lf 8265096193911231774748) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249747652) (lf 128657491820616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1076488969238724782) (lf 6051207677487115059220) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848893111279762) (lf 1116998268757737483) (lf 1071984267414585406) (lf 954848893111279762)) (node (lf 106114751783085) (lf 15705260072) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 114360350015526) (lf 1712209) (lf 1712209)) (node (lf 3195157) (lf 1044949472692011028) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 774702702281457688) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 116560715481140) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769417) (lf 828750301493461000) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 1116976279532273688) (lf 828759099465662500) (lf 110511187370117)) (node (lf 1335331) (lf 7379472334386467536924) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 1008918479200059468) (lf 117111747322053) (lf 117111747322053)) (node (lf 15637979301) (lf 7305631306099873546252) (lf 15637979301) (lf 15637979301))) (node (node (lf 2214731785) (lf 116557292929076) (lf 882802289893998640) (lf 2214731785)) (node (lf 26941055082509) (lf 102266124468264) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 1053965471798001740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17181909224) (lf 7674539170375017906196) (lf 17181909224) (lf 17181909224))) (node (node (lf 6715326495144419672198) (lf 1117004865827602443) (lf 1071965570348023878) (lf 6715326495144419672198)) (node (lf 169328347742228) (lf 7379517379178834346028) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556937) (lf 5460866824533992112136) (lf 123709085556937) (lf 123709085556937)) (node (lf 3440925) (lf 7305649325995941199894) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 119856968400920) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911309471) (lf 1008916274136809524) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 7674593206973476683784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244369) (lf 891813891624452122) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 7453340374375221149722) (lf 548869)) (node (lf 8117288054694580748428) (lf 837769596450029592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292319) (lf 119860458258484) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 765686709349597192) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803497552822404) (lf 774704900767711243) (lf 1044931881579446308) (lf 900803497552822404)) (node (lf 11476967587) (lf 1053936881274028060) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 1117009268303659092) (lf 14295867589) (lf 14295867589)) (node (lf 15570862244) (lf 7305649320498383061004) (lf 15570862244) (lf 15570862244))) (node (node (lf 5436219409) (lf 126450682724363) (lf 891809489148756016) (lf 5436219409)) (node (lf 1351106279510409228) (lf 1008900880973791272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 128657491918932) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105533) (lf 828750302298767380) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768329) (lf 128657088217099) (lf 127556905533514) (lf 18143619768329)) (node (lf 170428463505446) (lf 954865387127341100) (lf 170428463505446) (lf 170428463505446)) (node (lf 8265082710607389065360) (lf 6124949611188743929864) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211553) (lf 747680007421476886) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3375473) (lf 6494001599448057430048) (lf 1335435)) (node (lf 10805829783) (lf 7822284261949826400280) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 1117015860944044084) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 7674728314962298044424) (lf 15101321423) (lf 15101321423))) (node (node (lf 81000834017453136398098442) (lf 3489988615) (lf 7453277330577507614758) (lf 81000834017453136398098442)) (node (lf 30239321546787) (lf 8264961085922410414108) (lf 30239321546787) (lf 30239321546787)) (node (lf 15503777987) (lf 981896881838325824) (lf 15503777987) (lf 15503777987)) (node (lf 1071984270166999238) (lf 792710506137124876) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10134659219) (lf 105565599039499) (lf 1071964475802632260) (lf 10134659219)) (node (lf 3288719403) (lf 128655074705448) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 96766150443016) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249018049) (lf 765693306419363860) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 1117015860944044043) (lf 101715631349909) (lf 101715631349909)) (node (lf 855785096552431766) (lf 9150485875051465343020) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 186922882998340) (lf 7305577260705321746440) (lf 186922882998340) (lf 186922882998340)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 936849888300892192) (lf 9463472261)) (node (lf 53330676293661) (lf 8265096191712208519192) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 7231790286609372577804) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 253969) (lf 123151745089547) (lf 1044949473899970598) (lf 253969)) (node (lf 26940786663433) (lf 9150449837458353291292) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039078920) (lf 1117021363334217792) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130857655943338) (lf 7674737324360576057356) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801122309) (lf 954868683447631936) (lf 882809986475393086) (lf 46732801122309)) (node (lf 12819226791) (lf 918844280247222312) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 93468823470106) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 7453367392674450538516) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 8486204919017992585240) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1117021361992040492) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899888326) (lf 5903651732698609958920) (lf 14899888326) (lf 14899888326)) (node (lf 3424567) (lf 828750302701420570) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 102264783069208) (lf 1044949473497317408) (lf 1122439)) (node (lf 123708011454621) (lf 918820090991149084) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 1008911882130292800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925347) (lf 7231817308207136849932) (lf 1925347) (lf 1925347))) (node (node (lf 1433735) (lf 1008900883591462956) (lf 1071950177185234986) (lf 1433735)) (node (lf 129205167055019) (lf 1035947771532460060) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 1117021363871088712) (lf 1663051) (lf 1663051)) (node (lf 24696717360) (lf 7305586274501646270484) (lf 24696717360) (lf 24696717360))) (node (node (lf 84022336846697872777953286) (lf 119860189790219) (lf 936856480538820676) (lf 84022336846697872777953286)) (node (lf 864788446912544912) (lf 136355146301480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 11811881008) (lf 53331750395977) (lf 53331750395977)) (node (lf 3277079) (lf 7305604289999667413014) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 7822194189957278826520) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 136351925076020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350171) (lf 6272631650169745866760) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260743) (lf 7231889373497756303386) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 891797394520850458) (lf 548883)) (node (lf 8117414157133615890572) (lf 981884784525885464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028272) (lf 1117004865827602484) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 7674638242969750470664) (lf 14832803997) (lf 14832803997))) (node (node (lf 221195) (lf 819740897712504843) (lf 127555698196516) (lf 221195)) (node (lf 12013854883) (lf 864776894657495068) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 1035951072080609376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 196819964190758) (lf 828753600296828940) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 14026940557) (lf 15703900171) (lf 1044949474571059248) (lf 14026940557)) (node (lf 95119232770189) (lf 105557411659816) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 9150593983432754987092) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17248936127) (lf 7674566191972782178324) (lf 17248936127) (lf 17248936127))) (node (node (lf 48930482233365) (lf 123159932829707) (lf 1071984268622544976) (lf 48930482233365)) (node (lf 101717107957927) (lf 1116994973712973868) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 7305541231908302716936) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195173) (lf 7231916392896497319958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3482023) (lf 747685504979615776) (lf 1597603)) (node (lf 12819095707) (lf 9150449835259330035736) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 864793395250855990) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 891787498916200456) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 100064886702120) (lf 891813892429758502) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 900822190525055004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 909828289194442764) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 14631256075) (lf 936859785516154954) (lf 10403111059)) (node (lf 3154468903) (lf 116560715481128) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 81373255860236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3227907) (lf 7305703368091958116372) (lf 3227907) (lf 3227907))) (node (node (lf 720660063086346376) (lf 136355146301451) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297241) (lf 981901278542725164) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510330785989) (lf 1044916486537379848) (lf 121510330785989) (lf 121510330785989)) (node (lf 3440941) (lf 8191246163922941165590) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 100064618266635) (lf 7305766425083811184672) (lf 10000375941)) (node (lf 87046201075363972919787536) (lf 1008926173499752472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1053954475205165110) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 666609716570521612) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647179) (lf 136347495235595) (lf 7305703380186586021930) (lf 647179)) (node (lf 1333091880732508168) (lf 1053952274437046300) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 128107132035271) (lf 981901280421773384) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943847) (lf 909804096448970764) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670547) (lf 1008911878707740736) (lf 891817185730150462) (lf 117108525670547)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 10738139168) (lf 16040730831) (lf 16040730831)) (node (lf 3293453) (lf 7674737328758622568468) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 83566373699608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 954863182198259764) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122059885166742) (lf 6493947543058389352456) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 918817895927611416) (lf 7305658340891777351716) (lf 1122313)) (node (lf 123708011454609) (lf 1035913683047612444) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868503918762827780) (lf 954873084648259656) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15504007363) (lf 693631314334793740) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 1116987273641295883) (lf 101166881636400) (lf 1695919)) (node (lf 8633913991695816810634) (lf 1053965468576776220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 1053958874728136780) (lf 120410282221763) (lf 120410282221763)) (node (lf 15168323762) (lf 6125012668180596998164) (lf 15168323762) (lf 15168323762))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 127556502880324) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 6510223433) (lf 114361960628286) (lf 6510223433) (lf 6510223433)) (node (lf 3490073) (lf 828750302432985110) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682651) (lf 9150359763266782461976) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405471) (lf 1008911876090232884) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490121) (lf 765696604954247194) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 936833390794637338) (lf 1138821)) (node (lf 6375612447) (lf 900822190256619544) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 128657088217140) (lf 175926222913568) (lf 175926222913568)) (node (lf 1576312652513787934) (lf 891813890416492552) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1269899) (lf 119857237516316) (lf 936838888352776228) (lf 1269899)) (node (lf 8338730055520019054755) (lf 119857236836380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 136355146842232) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643239) (lf 7453250294686092181516) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 1071984266475061296) (lf 11879587985)) (node (lf 103915728511117) (lf 14630158376) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 128657894621280) (lf 121510062301387) (lf 121510062301387)) (node (lf 17181819070) (lf 6493992585651732906004) (lf 17181819070) (lf 17181819070))) (node (node (lf 10330573015638421438472) (lf 136354072682616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 3227943) (lf 1044931880639922198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7231916398394055458848) (lf 1409359877)) (node (lf 14966841503) (lf 8265042148516679974936) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 1116994974384062518) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 936823495189987336) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 109960223064104) (lf 855775194571587622) (lf 112711552835717)) (node (lf 127005875364007) (lf 128655343976476) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1008926176184107072) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016073) (lf 1071957875780075532) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161240211) (lf 126456320278539) (lf 127557308973136) (lf 14161240211)) (node (lf 7449600047) (lf 136351925076008) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 114358605185036) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 101165002588180) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635262088) (lf 702645108243398680) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1116998273120780440) (lf 9150539918246993887276) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120960574963860) (lf 6493929528659879837704) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211569) (lf 1044949472826228758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 83565568262155) (lf 7305793446681575456800) (lf 13221666949)) (node (lf 106113677910169) (lf 8486511163792654336024) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161600707) (lf 1053958873251741750) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 7305586270103599759372) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1187975) (lf 864785690750451723) (lf 8781532978078582079530) (lf 1187975)) (node (lf 10994466657705893576714) (lf 1053954473460334620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 9150539933640156676168) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943791) (lf 1071933684510818316) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 128655745875979) (lf 1044949475510583358) (lf 117108525670533)) (node (lf 4362477613) (lf 128657088217128) (lf 4362477613) (lf 4362477613)) (node (lf 14966972615) (lf 11006574628) (lf 14966972615) (lf 14966972615)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1008889885857480728) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 105565599039540) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865737) (lf 6051252706886319079432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473729) (lf 6493992588950267789338) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 1008889888743620632) (lf 7305676355290286866468) (lf 79790579942186610048679940)) (node (lf 8265006124671624773776) (lf 6715389547731715719196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289283) (lf 128656283746376) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638225093) (lf 6493974566855176880140) (lf 15638225093) (lf 15638225093))) (node (node (lf 2214731789) (lf 105557411659787) (lf 855780692129726512) (lf 2214731789)) (node (lf 26941055131685) (lf 1117021360918298652) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 128657491853388) (lf 129207314800843) (lf 129207314800843)) (node (lf 25233924184) (lf 7231817312605183361044) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282175639) (lf 1008918475777507404) (lf 1044949476047454278) (lf 12282175639)) (node (lf 837769598262853778) (lf 1035922479140732972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553310987325458780586000) (lf 13959364688) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277083) (lf 1044923084546768918) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 900803493190074392) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 918844280247222324) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 828753600028393480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457357) (lf 7305703371390492999706) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 828752502127362080) (lf 1204359)) (node (lf 4228112407) (lf 1008908581313708056) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 15705260084) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 1071957875511640072) (lf 15101321435) (lf 15101321435))) (node (node (lf 42334217805837) (lf 128653329661963) (lf 1071984265669754916) (lf 42334217805837)) (node (lf 11611185315) (lf 1116978477548339228) (lf 11611185315) (lf 11611185315)) (node (lf 13490512067) (lf 8486403099391829803072) (lf 13490512067) (lf 13490512067)) (node (lf 131407143526599) (lf 7231916387398939181068) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 128655074705415) (lf 909834889216999492) (lf 1204243)) (node (lf 846773498580123788) (lf 864791188308672552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849485) (lf 1053968771675111520) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105593) (lf 7231871355800711905300) (lf 2105593) (lf 2105593))) (node (node (lf 88520954929289) (lf 1035951066443415563) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 7822320301741961707564) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 6493920521460625080328) (lf 14698569923) (lf 14698569923)) (node (lf 3424553) (lf 127555698081814) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 1044931881311010848) (lf 2483134469)) (node (lf 53330676293663) (lf 8265060162915189489688) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595480224) (lf 8265006136212335362102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332287299617) (lf 1071984263790706696) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 116553870016523) (lf 7674737338654227218470) (lf 7527046280383705464964)) (node (lf 1035927981531652230) (lf 981890282352541724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8486511185782886891584) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 855760900920426508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 136351925075979) (lf 127558248497246) (lf 46731190542357)) (node (lf 16040468655) (lf 1008911876090232872) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 12349243412) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 855765298966937620) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 7379400274593406222360) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 8486511174787770613804) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967005383) (lf 7305586267904576503816) (lf 14967005383) (lf 14967005383)) (node (lf 3473717) (lf 1044957169407737878) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 83571943833624) (lf 7674737335355692335136) (lf 73735)) (node (lf 106113677893785) (lf 774704900767809564) (lf 106113677893785) (lf 106113677893785)) (node (lf 8338874188302428700867) (lf 1053965470321606710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 6051225687487578062860) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1302667) (lf 954857688062918700) (lf 1044946175633473578) (lf 1302667)) (node (lf 129204227498147) (lf 8486457122796149047324) (lf 129204227498147) (lf 129204227498147)) (node (lf 936859236700815496) (lf 1117012567778066504) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449747505) (lf 6124994653782087483412) (lf 7449747505) (lf 7449747505))) (node (node (lf 954846693886673028) (lf 918844284475113544) (lf 7674737355146901635140) (lf 954846693886673028)) (node (lf 106114751766673) (lf 136354072559656) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523156041) (lf 11140792358) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 6715389545532692463640) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 14631256116) (lf 12953559197) (lf 12953559197)) (node (lf 53332287234073) (lf 7305631303900850290696) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195205) (lf 7305658335394219212826) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110511187435657) (lf 1116976279800709144) (lf 7231916400593078714404) (lf 110511187435657)) (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 13758963909) (lf 1117004870257147980) (lf 13758963909) (lf 13758963909)) (node (lf 15571108036) (lf 7453205258689818394636) (lf 15571108036) (lf 15571108036))) (node (node (lf 3288473609) (lf 14630838324) (lf 1044942877501194288) (lf 3288473609)) (node (lf 11068262641749675245580) (lf 900814488306286632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058124478226456714) (lf 9150593979034708475980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17181909176) (lf 693635712381304852) (lf 17181909176) (lf 17181909176))) (node (node (lf 1253401) (lf 119860995612756) (lf 1044957172628963398) (lf 1253401)) (node (lf 169328347742228) (lf 7822239236948668891180) (lf 169328347742228) (lf 169328347742228)) (node (lf 114912724066449) (lf 5534653800828964536328) (lf 114912724066449) (lf 114912724066449)) (node (lf 3473693) (lf 738672808166719510) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 1008889885857579032) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325111) (lf 1035937872303685684) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 747672310840082440) (lf 15101305051) (lf 15101305051)) (node (lf 3391829) (lf 909828290133966874) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p39216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12aa921c3d907a11f3640587cc88831c14384843a887311043838438a3e7012c8f94081809202023b8c8450ee11e6e19480f924860be43cd52f3824206040b352f186424bbe0868368a5db0eac1b452eb825200c253cc1dd14f14ba619d83649013089c078475782e204e230bc4a30b95034e0698757104a202430b51a78132469a973c06700960212972c75701a5472e02591caa5c7046c2a680f0a4fb49f405252e182fa006494840818336020296fc33f06d14b76206824a8fc31f8439f52db90661f743ed8416a5b3049410c8730a5af14142c447f1865e490a3f2c7e3108e1fc23aac099067203c227fc09b09fd1d4608b8272800f034c3a88755108a20d439f87e500f2001c24b45038136140a96ac06b067603c2969c0dd01de0d92927c383249d4b4601a80a4a59f03741b452cd8e861ea20b4c05f030e05a2965c0d901d60d92954c18725514a7e3a880d2a48f491c157479b81424a7c3cd52c980be0b1401c8076a4eb061c07e82c70652493e02f927510161e6c156800d000a493a93ac05f0e8a1da493a525781a6495c12752c781b203ac1b452c585ea0d823bac7650ee91eae40587aaa4bf026492f52c381de1632960c287063d4afe093928a8fd31f3c3f452bd8f9a202c3bc527da4fa034a95dc051061e4ae614382a28ea71d4c069525d81a649740dd52b7821a0d8295ad2870495492e142924aa567017c07a80a100f24ac63a1874aa3cf01ac8f342d581220b52957c2cb255b1e8441f52ab86a6105a39bc7370f3d4aa602f80fd0426092c0b392a78eca1e22952c0d906d14a8e08b8368a5431eac94fc80b0e9d4a76086831506c149fe04a810d062a49fa94dc26d0cc54a663ff87d4a52f4a545018c17027e2a7294ad295027a05045705295949605144e4529386760ae2939c7bf0f4320bc3d0523b81b20394939473b8e7620128f3c33b247520ee1ac840e8fff20f441d47598eb2034a3d2c8490ffd0d6e3d291e706b54a46088819f01014a3e2a780f0a4f7042493d528d850a0a8a91fc0d901be48fa945c06904660e540be5289908a1e923cbc8350f2d4a1e3c48743906a1d0a940c063058e4a02942c06102d11cc60308730a5070de4914d2290de94a0601b80768e93211c3a4527f80a202ea3d3c8470f4d49f63a888450e8d49ee04a8047017549e63aa80d2a4ef20d43f2527580ee000c0b351c9809647223dbc0a106b61d2442387b6a4e701240405271813649be2a480f0a4db49b4069526ba4d6034a3b2c8350ec949b63b288350ea949ae3ab91dd02cd1cc606987550e621d940b74761908a1d82929c06124a549a603b924181a6490439f524b868e01ac1c982b88eef20943bb4795a4961e52933c21902cd49961a383a4a4c721143ca526180ce02023b9c8470ee5497e14382f28fc321143f0525d8ee6211c3a947858f0a093292dc103049649660699257a4821e120e8c09703a1495606c8360a4a70494928c0d30eaa1cc43b281688f33049c0be47678ece20943cc524f82ce01dc926c7612497211439f52498f0e1d76423875ca48b026492251d38136474a39ac7350f35491e3cd80d30e6a1d62922c34305dd075604b81d4a4870a0c15641d5825e07523dac35b01a61ed4920c8450ea148fe02780baa47b01ac1a3923b850a0ae2043c067010d20b60358347050a0aea39cc739105948e600e802f054546ce02691b2a46f025c0ea5235875605dc1b783a2a46717742b791fca46311f43e5c60d0b691cf639e87ca85230a3c14886eea45f1ad437e473b8e762102916c177074948ae0578530a45320e43ddc8490f75489e39383ad0dfd489640a873b0fb21042911d1d50061488612484108fa31f443e2c84b0f89487e15490c4a43b1ffc424880ea437091c20852198b22485e30781530b6d1ef63de84110e6f1cdc3ea521585520e1a400c83d1001484e09a86ee8edf1cec3b7521184ce198a907c3cf07a20dcc176520d907a1ef2905c611015e09941055209852a0d14176520787be1c2a902c34305d5480e1a082eca40318342438528a3ff180c2798528a3fb1bcc320858f907620f440845858b0a03742c751fb803200b424751f985120a1c1e951f7879e0f4c04c828706860bb2186c287061a0baa8fac3f1079d47ce0338113010147c638287090c0e09d41398229087547be0958158a37711548dd51ed8136154422a8502a3d706648f4c12702b1479e42287b4a3cb0f641e951e38e4647861ee870aa3bf037407682729c6712d471951dd904a1d9a8edc4ab23b31a5437751d781c603a401851d585120a2c37751d38aa6140a8e8c1a702b1473e2ad80f0a39b1ba42e447038e4e1c0a8e5c11100ce06ac040427b81ae039413b427584f6036413a51c980ce136c04251c78ca215342c651c586d2470e0758276a383019c0898084a37f019c26c8084a37b045c2188368a377026c2a884fa8caf195c32a870aa373193c325870aa36f08ac13882730e52193438551b18136113c8d851b58a9601b4264844d095546ce033811509ae02128d8c5150a9213ea8d7c611235b0f8438551ab87be46a6308870aa34f0d1417751a5851a0baa2c1c6ed045a08bc1d1457b8af6160c07851a3826e073a8d0c6e90d561a9c1a482b8a33f16542cb8030a33b0d5c373519b851a0d04160519986ae0c028cbc2a9059546562b4856f19fd) (ReplayFast.packedGroup 6 0x3c244ec937038e22729e4c3570605351e1a586dc9197232c4cf93c913224e7c465899f0c3e4f6438c87150d7e351a9edc14503c9351e04780911a8e24dc1e0870aa7b31c542aa86dd27af0d2c38c53d18a9e19629e4c5ff1321241e1f2841091d70b8436248cba7a24f5c4a989370e16023404893c907b21dfc47589070f620c1414d88caa7af24dc4c883f127ab18b438c53d385c20f329e8d3d127a622729e8d3d512a64f2c3bf87f727a226429eac08f012624dc1f887191322179c2f28d48a7a718144c853d1a79e180c4bc53cf812602349e6c56d0a214f2e047808d278d4f26047808d07b622749e3c24703c54f16394870aa787025408580f0a7830ddc9dfc01905454ef63848528a777180c2fd53b980a602f29acc11926b14ed601e806101ee4ed441793b78ec21d1a9dac1df01414ece33686c2a7631f341f353af8c16083a3f0c7e100f14eb69d69107097e43e29d6c4b3097243f29d5c047017918ae31593a98b3217d29d3c22d025e0732330c5ef2345196e33087050cb54d16050934504994e9608991bf809a46fa9d1c59123a94e8610f838302cd4e7e2cc85ff0c3617d29cec1b702f94e6e094822503d207329ccc0fb008214340525397839a074409b85f4a72b0d940778588a5ef19d497b539387060faa9c8c69f0ddd4e3e307870aa71b188c32c538b87224e2622c84570ddd4976048833124b94e1e19e841f26f54e16229848ea70710dc217870aa703152c255537f82be183c105537d8b2216d23cac27f25921e54156537b82360da29bcc4cb09554dde034823301e14dd619e92eea6e70cfc38b53718ca209e29b7c42b0e154db639086230e314dae02a9369824e06740ac5367846a05f29b2c6d50e294d8e08993268f0b1d843c253618cce19fa993c049264d4d7e19f8360a6bb0cfc1b2480980d220229adc50501454d663288276a6af1c8c38b5355846e10229a9c60d0e154d4610d81bca69f0cf411b92e2a39f08dc8e7534d8cda1b229a5c59124614d262238496a68f093405193458e921e1a9a1c39b0ddd473e1a591cea683199c364533f8ebe1d2a99ec75d02914a1e943824ca67719e437753398702102299bc60d0b6d4a8617c92a0a66b0de43dd87d3081d4cce31f824c80274a148ee8012a38b042c8e2431986321c2a101c10f0406149405e442388461c2a0b4c1690e7d4cc633d86eea65f1134247532d8fba1e12995c5a502914ca68fc82a2a64f06a49305325a50a1dd40de529fa53e1d6a991c02105453b3e0c88ecea59b4b3416a53218f2a1fc298fc559089a12aa98ec02b05454c6e02592608f2f1e5c3d4531988120d2c38a531784664c56093817ca62708640929284a62307f405d530f825a1bba002c0a1000a0b523b8c12504221dc43a341698ec205a2986c10f0a4602fa950c0a125420b5216bc09105ee0a0416b530b8e964c263b29284a60f046413953058c1209da229c45308a21bba981c21d0fb94c0603b92ffa49a499a979c6fb07694b4638f86fea5671c843118714a53f1d84942527d870e49d63e287b8834b04440d29247809249828f8c80d0c811ede19482c301f200fc17e87b6a3b7134c97347978f2e1fc23b8c7710379471632b858c9c6704940b742d7864e0b5a3dbc08d0f6d1e6e046879a9097023493e484980c6491a423c06d23b5211604692b2907b183c8f84835822e4712417c21325e505a61098168904b084c93a4821811a4b4240fc0550545206e2608e3280f7017c03d407780be01da03cc05f00f10ab603182ac814b023405241bd811e06f224cc0650931028604680a0892f019424b449b80ca126a157c063055d0ac603182b082df01840b7416b80c205aa0b6c06102d9059e030816689d3024c27440a3811a028a053c08d014d205e2b6850e810301a40404815907a207a3e3c83d0f8d1e7e41e879e8feb21243fa47ad90921eb23bdc8490ef51cbe41a872e8f2320d43c8475f906a1d7a3eec845253d1cae422872a8fb71f743ed47c38fba1f0a3d1c7dd0f451e0e3ee8782901b205c40a4805902e20123fcc8170ff11fbe40b87ee8f03205c3c0480b905e20823fbc82f0fed1fb641787ec8fbf212c40d47cf8f9e20323c9c80b0f251e2e412878a8e5b211c396478f908e1f7a399c8470f1d004e39980128e5f1cbc009472d8e5a004a395c72b00254ad607e805f25691fc603187f0a4cf04940309266a3a301548e841bb842206ea97ec109008e4982949c06b25254a460339290a413026490452038132480a902c099240947be02a91ee861b026418651c78232471a27dc09b09f5030e04a80c2817f025405f42b980d60ae227ec09b09f9140604d8500858301ac16042bd80d60af215dc06b05750afe03582be85e7026417942eb81320baa176c09905d90bbe04c82eea34b02648d242f181320bc2255c06d095505f6034817c8107019c041408980ce022205ec095017902ee04a80ba81830254060408580ce02128d1c0972345073e04b81ce839b025c0e641d3812e074a95fc19d257d4bee02591c0a39304548e4519b80d6466a1adc7210e150b5e1ad82d6a5f301a411381a102f94ad695a80768f33089c03481990f3106ee047812303b206ea97bc67300614b862918588a5031b5c1a647b1905e1ec2103c0ff2501081610387090409067e0348227033e4b8297ac01f005a)) (q (ReplayFast.packedGroup 6 0x634771555d9e0e060c7b7555b803e00540af555981ca035c13c83df04e522ce46282491165555e205954aaaab0b0c709542787c2509aaa9c605038e0822aa8c96b10d609244a04811a41a204243cc2a910f1553e385860f0c22123aaa6c71f0df9552e07380d706d155261f8888b87ae10fa42fc88b10bd551e302870aaa8b01ac03483ff06da0ea2aa1c0751bb9550603580671bee4284164906caa7f0b1c162907caa7b245c154896eaa770b1c42a553980da01aca9bc6650d55422603680671c2e0b1484448c98d622322a9ac0e901ae1632a99c06b00d20fd41d355318d7e1b04353524da49a05b2424c329109154be1ec83ceaa5b1814107552b888e12c424b552982be056430785b4aa4f011c0848082a06300740118029005e467c2dc4779a3ae12aa3bbc55909551b2e33686ca8e9b40fc16390308bdf14740dec44f09f500362f79236800b0a4415c400385f200140de8003001a0c9a002c7790eee1eac3a68004a5430f6c8d44327864e4a82719c2191c655496210842d0799548e08581eb017554862cd845d0ddd547e06b80d5089e015c018416f843e05baa8ec60309d618aaa8dc1090109546624680550d09545e49b86f8aa2b09bc2c0865eaa270f8410593af2a2304a491b54418aaa1aec22e84fca723188c959936d0e425334a5694410cb21e641cd85910b8e16d49c891b4a8530f5ca14489580d2019c13681ae90bf214c438814510bd222ea88888b02822252a88c13f027a23f2a87c06b0576009c078550d87ae1c2aa85c5910ddd542639491e0aa0f0124043550587ea52daa81c5990bea50442e755018416082402780bea9ff13cc29754eb8cca53aaa03c6810cfe0164a0354fd8cce0b6c36254fba41a0deaa7cc3e101720c7aa7bc475090a00c2a7ac05301854d3604d8099269953ce33294f189461aaaa77c6150c8953b686a8eb505f243c2a75c6b30cfd53a61f28716a9cf15a437054e58dba1c52a20c5912881538e1368442a9c315f433154df813602649a054dd812a009400b809702be0832a6dc6110a593bd61f293569c8b3c1c77a81db1c89532e2ff94caa9b30f949b654d786f61f0ca6ac8430de5534e04a8099063d534609e837aa45348a41be54c787be025404b94c6a99f0a6c94154cd8c0e4fd2720cf0303b63902a65c09b012e187c2fc54c98ffe1bd2a63c60b04ce082aa60c09b012e1804a6054c5a98a062c1c18f24a98b368c0c58f3ea98716a4403c37b0f86201a9bfc095004a005c04b937f040953062c985faa97f097c1dc54bd802e52ee01382a2a97300d403b54b78e461c62a5ac369063952ce18f80e101aa0da2a58c6650ddd52be41c86f4a923026c04b9490a95b188c32e54ab8b1a14b2a54c09b012e529e2cc85faa94b097c21e54a3812a025c3058261041552860ef81d91cd9527e37a88370f8a0e22a4ec0e101aa0d92a4dc7090885526639386fea92f48a41bd549583ba3a0aa49c09b012e24c4a48c5990c5a17f2a47cf3720060774759548d86820a3415d548b86765212a44c053017d521e14982950ddd521614282baa907502c1f080bca90311442c886b3091d51fe08d858aa8fb018c13f872aa6f311349bc547b822e10c41b0547989fa140c30193dea8ef024c29f87dca8eb08bc1e481cca8e7045ca38c22901e151be08b946d845603c2a35c33906c951a614382eaa8cf08a419e842508115196088931aa8c7127c018545580d25152a30d44901e2025c1e94e478a12141c7235459a8b20eeaa2fc6e328bb1ce441f5459845251623f0c7e1092d5166a2c8278a8b7060c0c88f94a8b31c94a2bc3b30dfd515603685cca8a7156438a545180aa057aa27c219024a06f2a26c33d0811512e17c820726b74ac4050535981ea00d49ac86510b0e075c9ad532b808a4caaa24c099068603c2a23c6c523d951161a382b8a8871bb4a20c6230b9150fe32681ff04ed50f609a9236a4a30184928543b85060b52992c12103ba0864992543980b200c2140c28105f60b52a1bc7210e2950d633786eea86703bc06e82bb00360212a08c551282149b6109926d02d950c611783c906861022a17c3c9240950b61f282d307990dae08680be86c70dac06d8362a85748343ea542987da0db41e654278c2202e4107542588864d3c33154238c161972a10c7270e15507e30385b482c704a40e6415d82c600640ae541d8d6e1bf2a0dc5b50dd219fa918c593246150662c985b4a82f043c2c554158e4e504e1d886fea8231154255540f8e721b9aa06c7ad1051502e08780bea813014c28e9407889e123aa02c6010b2616daa01c5930b7550060e3820ca7ff12049fec5910b714fee24085bca7f31ca432c53f78dd21a0433f805908a2123a9fac5910b6d4fce2438684a7e305dc1d153ef85c247924cfc99f0b514fb633386c2a7d7099c21e53e98c0613cc2fa53e58c0a4f929f3c1770b914f960e385f6935319ac018499f900a2104379499188fe14c24bcc8390de5254e1ac86e691970924324489d82ae16ea3fdc66b0cd200c2288c5110c5a2642288c51113211e0e2e985a90b4e04ec230820f0a6208ec2ae86488a2326a42cc88cb0e42267c39189530e0a024c04685f50bee13cc4bc856d0a221fec3c193cb11394f8e2c985f4a7c3071c9efc5990bed4f763668714a7b30f643854937a532104212ac26504aa) (q (ReplayFast.packedGroup 6 0x19cad388631306175c7179161097a5642ad4c60d26f9569eac695a710c6157435a89a500da019c4c185d72b522322ad3d58d01d2035c256858d2b4d56b6aba8838ab4f01b40358067217e569c71655ab87064532ad4ce2f2b4f568c33e959d2b492326036806b2182232485f55a5a12a130484955a3a2ee13048bd55a190721e942d6559f858e2312acec2c51189566e3f3927723ba49e40049284ab1b18dcac655998f7e1e8416655938b1a38daac6d58d095a03a406b858d2b25565e3328680ab2b1ba42e55555aaaa38023f7c7ef1081564e2b786b500ce564c71b558f8d721994342558d8ade563c25c91fd2b1e12e4259958d0ade12b435a80e901ae01ac2c690c522ce19f484b82c51199563e2b784ad0d6a563cac9c5dd0ba2218c4c5558f81d2035c0369590ab1b15bcac6958eab2316348ba558f895a03a406b806d0b1a45daac6c4b90ade12b407480d72b1716348c555898f760dfaac2d13b097244b2ac1d1292b0312cc890557b895a54d2aa0d53f2a814cfe0ef933e9f9755ec7e581dd1cf955ee0ef81d91cd155be03680691ee2060c786556d8b224cdaab0c4f30d85557e18b8360a4db0e0c199926caaa702e4298553d889613a2a62c21924a5371e072801f039e4a8491b4d979072360e3dd83789afb36046cc8d7d03b6365a6c0cd811b0607746e34d8183be07646c0533f81464cfc0a451799036385a88ec3db2aa5245e01d8079116f11ac3c78740916712dc25e8f44915b369c2578da4915301a40339560903712dc25e911c8e070eb438146b591661c9c37e88b71166489c45488ad130a206c35a806b00d2019c00f80150d6e21ac48b955f2ade55a47c38421030655b4a6248b7915a1ad42ae806d00ce560445b48bd87664b42459c985115222b440d88b32a9a55ec07280d704f2039cab482c70d6e55441b4903c9167039406b827900d2007c00a885511663dd40c19584915322b44c2881b01ca035c033871f0dfa22a413c8de30d6e5542454c067003e00548bc88551152218c0af88bd028236b28bcd22700d6019ca9e8dfe915b2614033881b0d6a01ac968871f0dfa562491388ad1bfe55bcac188c4915b489c036806b00d212dc8bc8fad21821084ac3914f00ea0e0c456558981ca035c13c91792b0e039406b827900ce378c0348dc3003e00540c0956d1b5945e6ac495869c7701b40338e3b096e45e2ac4c06d00d212dc7d6818720c1561e2b78874ab0b55b4788498590361ad403680690b96166496883b1075e1c7c37e89851181560e35b856f116d2616036806b130a560c25b956f2181560e03580672ade37fa4c2c0e701ae01acab786b712820da41ac90aa903701b4034881b130a173240dc6b5103625944b0855d00da019cac04965875e4b4240dc6b50aba01b4033958112ca206c35a55398f761f4c4b7c359082d206e03680672ade206c48b82a92a7225baab7c6b12a7a15bcab749658d6a157403680672b02232403680690b9616644b255818d6e138aabbc06d00d6019c6fd8919a0de0b2485248c980da01ac03384b5098237ea35ad2d128aa1ad4abb83af12322322ab5c06d00d2172a48cc71f130a1bf448c80e701ae01b403580672ad61adc6fe90bf06d212e4854957f86b225024c2c62d11812466a9e89190d6255bc2e888631309246634482a92ade17444318918aa7b1ac435b953c91934b44abb83af28aa1c7c37e86b50d6e2322abec2c3058a38428f8c6e123e220c2abcc06d00d23ed48ba83830d164554389918c91931c7c37e80e901ce035c036806b00d2019c1b4858d1c6e3ed48629175221a0b1c456838322aa1c4c8c6868b11912586abe886312c155de35a95792aed55f643a886b10c617444385577aaee1c7c37e886310ea21c42e8957b8d6e21aaabbc0672aee215407380d72af60b1cabe956b06d24432abec0e701ae0da4889557b80d64314ab590caaaf3039435a80d704f201a4033801f002a55e4abd957d0312063cab68d94aafb55ec0348067003e00546f08db12ad60614ab68f12aaf701a40c581931ee655ac7bb5579aaf255ec832956b20d155ee03481871f6a55ac7de557980ce55de71b956b1c7955d63dd837aaae70b1c0c88f16aae336dc0c28d9eaad301ac03480671bfe3e1c0c3902e8d6b4b44035872707621bf435a95692ad64312ab6c86302bd55ae07480d72ad955a60368069003e00542e588630b32057c439806b00d2019cab48db503223b7aab4c06b00ce062c0c28d9c8d6b1c9c37e92d1075a0ec4ab486b510c701b403485910b951ad643186b512c221d443885d110d525864b085d90baa25aa4b0c9830bbe2582431c8632ad655bc2ea898505522462ab7c91d05522672ab5c8c50baa22f2ab4d2d100ce55a4ab58e36aadb1adc2c6556b80d2019c1d8872701d2035c036801f002a172c2c8815f1b5a217c8d5858aaad34b441d683b10e4e01b4034801f002a55a47da85cb0dfa16440af8f5b03061ac4431556981d2035c2c695678e4e5072888d37b222121e648e899d05522312431c85510f2218aaafc0e501ae01a40bf955f2ad2062c0c995671edd55a6aaf817f01ca035c0348f9d030e559c824555f82fe039406b955f2acf526413c555faabe01a403395659c3606246dc5561aaba55846d0806900ce558e0c08db8aac301a4aae955f80ce3772aaed55d030e) (ReplayFast.packedGroup 6 0x10cac595e91b7e15bc46289432bb2363a6dfc18d01fa00dc07380e500da01ac03490bf1f564034849821303b20b1495a88812602102c1ed8381070610248a643c3808601b40358dd107863b1c748856f1b7e567c7504dbf80d601b4748870901ce035caec88c506c20b141898e86910b1e1c021958b031a04ec036806900ce44a40d695868787562c0ef8dd111ce010c0c6803701ca01b400f8e210ade38c40e683d9078622146df90da9c6301ac03690bf01ce035c01083db07c20f7c17590db1c620d848824e3183be063407e8037289538ae3a480a09c43084c07e80e701ae4d1444d928705ea0f7c1b08e051285239eac5806d00d23e647d58e570ade239a6e8c0e501ae007c00a81f72b6a02ea473c0e700da01a401081df11360f6c1f082eb11ce3e2c6dfc2f905f636fa3c3c4ad01d2035c03680690f0e084c10882171ece3ebc6e895d50c3e16326e8c787042601a403682171f5e46e4abd4787895a03a406b87870b19225e30888969b7f1c240368e051ba242026c7c0e701ae557a4a1d5bd00da55dc46fc2c521011e1e021958b1b1e1e243c38743031a01b4035806911be3e0c090930891bf237c0c68067027612b407480d700d2081c0d788530b12039c06b806d284e148c1b293ac8f0f1e1c4a14985835e214a3c3c0432b16063407e80370f121d0c3c38749095a03a406b89851b7e4b5c0514e05802a4c8a6e8c0e701ae57641b04dbf8e1201b4073806b1d5a3a4410395e11d4126160c680e701ca035c036806b003e075c0ef8fcb1d22073410383d707b226126c7c6370086562c0c680fd01ce039406b806d003e093412781d703be102c46f8fcb039a250c1ec83c11d7210344c2c3611d41250e8dc945491bf07640eb80e501ae007c00a80bd0a46146446f939f039d237e0369009097e403a021c06d00ce562c70b80431c5d031e0ef80c68eb7035c00a830f01750c4604882830e59031e07b80a28087019c03680691b7e12b407280d7004600540c280430b4617442d285d71c4a123c063875b0622182413b8273076226923adc06700da01a46df81850276039400f81af0eb621d46e895b10b990c46188870b086a09ec18bc65328a90c46033806d00d236fc090806b1bf657b494287690f9a0c446e895eb1c420ccc9c9431180ce01b40348dbf00460054247806b1bf6035c04793251b1e502429180bb1c5638b418883170a6a3834af1810724a5031e25680430b46008c00a806d00ce1694712848f0a0a175c2e880691b7e0614090813b01ce075c30880c71b1e00f44a188df1ba2083410c83e1250a1d8c3a480a301f251ea4a1c06700da363c09d8ddf041e03dcadb48df83da1c2c21a95d101ca035c03680671c62194c13c89851349031e2568023002a123c308806b00da019c6fd80691b7e502429180b91c5638b404985352bb63834194810724a2084c10c8ddf2a463742021c06700da01a46df81850276039400f95f1018e363c0218dd1039e07e40f581af27ea21c2021c06700da01a46df8185027657c40638d8f095a035c00a8043017a55b44bf475b80ce01b40348dbf030a04ec6ef81af03b2214a021c06700da01a46df81850242086494287630eba031c6c7813b03ae052402280431c4a37b43ad81af10e2183c9fa475b80ce01b40738023002a07fc0fe870b086a4a7470693f51286123c05c88de818f019c03680691b7e04840638dd104324a7caf740c7807a019c03680691b7e04840358dfb01ce039400f81cf246e075c0a4875b0ebe1d843a593a1250a38840638213079202846ef8e0505ea0be4a3dd47b1c1957c60368069280a173430d86b51307260c2ee898aabdf00f40ee8148abd7039400f95eaabdb019c03680691b7e039400f821f043238846e895eb83da0f040e655bb8046005430395baab6f019c03680691b7e084c090806b1bf6039c072805d2b6e09343c487870eca1dcc41793a10702388420c8409078206ec6e855b780da019c0ef8d8f01ca035c0368067003e00540eb81d92b6e02ea9a3c1df268d57a600a802106320a8a99fc03d01ee4cfaaf3c6e90b75579630685bcabc70ca41978e02abc357649bd5287830e4a1c03b55df85fa0292aeec6650cfd576eaa595d988664dbaaebc41f2a955756072801f246e1fbe1ed81ce8f9f1fbc26146198ed61f3c30c55d3897212c470a473b8e76169aac5d58b2ba31854a2a55cf8e521c2c216865cab9b12dc7ad55b980da56e4ae4d5c90972572e25b9134ab9344acae2c4c12251570e03395c32b8a12d471c55c7a2ca12fc8bd55c38972570aae2c0671c79570e25b918aab8303a406b8588ab7f0b143ca494386ae250a837d5bd01fe01b4035906f1d2200e417e8821256201daadec34f058e55da888d111231156ee304848eab7301b40338e171c3612d470c55b79ba256d61ec81cc90930b0c42455b38b22507aad8c61b039d56be0c48213049d562eac595a78c465152ad0c6cf0e2d564e07380d706c956460e3836d079d563682384b72085562e43195912b1a1ad44d284ad01d2035c03389830bae562cad08e29095e564aad0d58d0d6a26944c185d708c2568437c558bab1a1ad44d289830bae564425680e901ae12dcad3958b01d2035c035867d0b1a4314aced59d212d569e25984b7095a03a406b858d22cd5646ac686b5134a12b407480d700da)))) (q (q (ReplayFast.packedGroup 6 0x12dcac1814901ea3ac407e958d00e6039c06b801510aa0da412f8437085e02f4293870a8293010c25b806d00d605241559583216244dc964867d21150aae02184b30972448cac58037029201dc25682ab0e6619f4aa0473381d2039c06b937b0b1216341b285212a110aae0369584829356e40a4875f0e7e1d843a0958b006e010c25c813b095a01ac034806700ba06b4426873320923e748598985105e084c09091310a7a112c1554733ab1601a439f8761008612dc8238f9b0e5f084c396c12125090aae155872c8ac7088494242ab85561f720a4c043096612e489140a5a5321be2021c04300da02940a484ad2b920a9e3a79534814b0524021958b027612b407480d700da01a4011801507ce1cbc153945b220e13048829109117201b44408ea101ea01ac8528505014a1d04964867d2101029607a806d00d23e4403590a5006e007c3a480a3014a19f40eb81dd128642047fb82fb0eb6433c3ca9475070643d2153c4ad0e5e0524ac58043006e01b406b801501fe22140c181210f520a9c44088c9058e0ca410387410eba1ccc33e95a504fe1e541c085630a4e0a7417a80bb03fa1c2c21a92f28ac7035c0118015017a123c0eb8562854f01b425680e901ae005415395a30b0e520c32b47a9910a04840c180ff027612b407480e501ae01b4035805d0f52568c7668985218645cc19482070e7e1d043b08749274245442109359113645fa4c2c023002a14548d888e7a80a123a3d4c88503060f9c01b84ad00da1ea446482c7040e1d04399867d2b4a239c76384c11d91239e13f82fd05391ea609d80e901ae008c00a87a91173161ca66848e8f531ea433e89428f531454282818301fe00dc03b873f0e821d843a4867d20de0ca43d491c711711ea60368021014602940ee95df05ea0be43d48fd9285e41da45cc06d00ba3b2c762889b844251da442c0ff006e01b4256806b00d23e0c7d682c7098206447d580771f621d043a488811cae570428280a505fa19f47be488181d2035c00a91c50a46520a3d5c2fd01411ea603680691efa424409093a08e5f0524021806d0ebe1cba3c3c357082d1d7eabd874f8ca251523a1c26d04ce217a397c72f098212fc8af472fa2c212f48ba43e78862552a1e1c0e501ae184498242a7ab46148cae3416983fa1c2a0a4c0432b1601b40358169208640ac15390390292564c1e1831520420b1406b8015017a01b425680e92bb622e43058587118a159c82f43c380da576c292852707cd052603680691ee20484035902b027655bc01b84ad00ba008c00a8e7d011a03d41e1872f0e96028405182f50a0a381481092c904fe1d04396875d08c6052482b85a3091d1cbe0368e7d01ea01a47b8812100d640ac09d956f0e861d9496493a12042413c831867d270e0f9e82b84bd20bd0f0e0368e7d01ea01a47b8812100d640ac09d956f006e039c06b81d71f961cbc827821f06660e0c9d0924f0ed20b143e6902107ce102c1b082f506120f0c819472f803e039c06b806d083e51d481992c5078701ac036902b05060cbc07a808d00ba0b543d487ab0e861cbc3a792c91042408423190630cfa415a153d58b008605a4036813b00d640ac163956f00ce01a40d7885482d3010c03680690f0e0a9c1e1816904263eac2608fac82d3010cac5818d00da01ac034875f217e3eac882812102d11d7e021958b031a03f401b806d00d612f42b7824d0f121d0c03b89430ebe081c85c867d21851d7e03690f90cfa44222b1c5a302910f0e15383c3008603f4ac5803700da04ec073806b00d2158c440856f0ebe42bc7cc888504264a1c30593af21124f1494e475f910215bc02184c1097a158c153958b031a03f401b813b095a039c06b806d0046005447381210426226c20f824d0f120d843af94270292168c24791609137562c02182a7110212f43c388c90982239c09095571135239e03680691f59226e0c6803700da084c95492b507060b148a191510cfa4242440c2a70f0e010cac5806d00d601a489490bf1f560484aa5840b083e56ac95448518c1e123a2b1c2a70086562c0c6813b00d2019c4c242a78f0e010cac5818d01fa035c036806b00d200540eb81df03b20a9c85f8fab1d8e403410980bb05ea158c93f830b2126436c964827f065e4b322b1c01f00d201b47d5806b217e44143ad8207058e493c39f914d251251d4a1d90da854f010c036806909823eb43c388c92b16075c02184bd110213040ef806d054e3b220b4c169040d0a9e072801f039e0f0c3c380432b16035c00a80bd054e56e430195da854f158c3ad80d7002a02f4072801f039e180c25e806d0a3a17c48b1870b0c7a14e4153872110a1158e3ad80e5003e084c0e6818d01fa01b444d8563054d226e048809321b2440c1e482c7249e452a3adc06d003e0ca4199832f21ea51d486742a781ae005405d82f5042604840c680fd006e01b402e87dd0ea649ac39f87a700ee081c4a182a70eb60b54867488183b2075c0c680fd00da035c035806900ba00547e58fdf1ffa3d9c80480bd0426149c28e900b2bb6024c29a8ff7040e0ca492043c38f0e1c2438386630f0e010cac5818d006e04ec44283c3113602740ef88e7040a38842b7806b00da42fc4408dbf058e3814189910491371e1c44283c32b1604ec0368d8f040a3f2c763856f1135363e1e187090e0e) (q (ReplayFast.packedGroup 6 0x322bbc6970aed39be39286fe9c77011ca8d466184621982101c04f040538d635e92089c631c7c38b4e2186824692703c0ef09f937560e385f89ba3071c6e3c5f70dda0f4a6e2c34501e137062b686409b7f0d3c21f4dbd82760dfa6c9c6b10df9363e14282b89b1b1ebc6c0d20d06f135fe1b683a0930b0fd438b47e190521b8a003c33b057d0006003800100161f824c1c02b07aa0f3414883db0b32073a4bbc10b2621256e1c782bc92870a1415e4919a7124e0246fc4fb26812336333868091931b9ca2e86f891731bb41d2489b8842516244ac04b2519221608780c0910315541a286bf0db921f62cc862d0b8d21d631693de90df1c8438c485980aa05821e1c3c3292a3f4242ac6070b6d214e33286a690a3044c1b44077806a01da006c13700191d9e3b3816c909f04249d5484d8b2617da424c23102c51ff637784530f5719c401847a98892141c27447958d321dda3c8c6bf28f11d86146920280ef03d49ad80768ebf04dc2f992368eb7246416388de8e9f04bc945474b8ce613c43614743803a113ca94473385c20c6a328c25f07be193e391843c8aef1ba4148846986760aea153c0530175052625d850d008203ec29b84472a561f8c93b878f0ffa11a42ea85768087111c29b93990e9649dc24b403780d212b4ac58043006e052425c84b71f6a54d4034806b006e010cac5814909723e1c2568067096e3ed42598fa90e663e54163813b2ba23eec32881af1eea063442a414980d2019c09d84ad1b8612d42588dc11b7a37140a487331afe36dc153945500d2019c6e1813b0ca246e40d78db10cfa063c0ef8db310a60bf41f088588c8f1844107457183be1eaa2b5c74b0f220a722b1c60d0b750f9e0f580bc855f20343244207807a4d1a0fec27f109101ceaec83bc80bb17c40e74037ab160484021813b00d6017425c84b3096e060c0fe80372b8643148b38073112a552c88680ff040e0b1c194873f0ec2498c33e90970f2a09fc15785632af24622039c4ad03fa010c02e84b7097212cc01b91672b76562c03987210cc615ac1f3910c8ad701ac86281832a7500de0fe958b00ba060c09095d10c4600da1e1c1df03b239ba01bc4ad008612e425980732b1604ec8b68985029256ecae78043096e562c01b84b901ce01ac8c890c91da64614888808d0896081c39f947d0cfa42620fed5d1008607f418884ad00ba12e4259958b030612dc0908073027601ac03480670d6a21f40d7823b0c8e20643ed957b218a459c2b5895b0786576c88682070e7e1d849d084108ad701ac8628431221a0b1c46643c381ca035c011801504ee0f0c42843118d6a26920fec4ad01d2035c2c6805d008612dc25984b900da01a4ae191670b9a18548fe806b218a19f4ace405d8086562c09d806700ba12d425881fd1c4e569c153c4ad004600541538863091d07f6ac5805d027607f43a784ad01d2035c2c382a7aada1ad44c185d10bae26920fec185027612b4036806900ce06bc2e683110c9e533430d81fd004600540a482a71b8e123a188c8750d6a177443e42a78276019c6c0820510a507f6034806d0b9a04ec9fe88710ba2188c43a405dab160484021813b095a01a403382a703fa378c0d7821300ba14dc29e8e37250a38d44318763130a21c43a48e2908ce011443780c70a32364a02ec2a700ce562c09d806903fa06bc4268de300d637fc039804300ba0e0c711831100ce562c09d8069035e010c2568e37095e15bc71488752b761c843314311842601ac0338dff02424e1c70883290206494202ec84d0426019c0358dff024212b407380d700ba20bc3b1856b24d6041407b81031c6e364c70881491c52111c02283111c0e0c2c1b2456b80d6019c6ff832906663844aeb8e2283fb019c3af8e37008607f425684af1c5256ec110c721271907f603980430ebe1ea4ac58121054e019c71b85370e86039406b82770eb615ac92880e500ce562c0398121054e010c3af8e370a6e15c4711874301ae09dc0fe8221043238ec6ea871103de1c2a3d4c06b00ce37fc0738329237a38422b5c0670ad515c603380e501ae1d0c13b875b00d637fc02e83330706087c935856b8ae215ac08389771c220f0caed475b811a023c6c981eb1ba91d0e03580671bfe017421884211c22388c19481070706087c935884d0756213a32ac4170c9220343ec42a780ce010cac584ad01ca035c0bf81811bc60a9c71484af1c6e19543a782788cab04eca9a86550b7a1d0a153c0672b1606046f1817f00e612b407280d700460054153827304f2556421a954e854f12b4ac5807300ce06046f195bb054e10be21a8317885a1c2a153c4ad2b76010c033958b02fe06046f182a71c6e039406b827103fa0aae18b870a83fb075c29b806b00ce37fc09080e701ca017401081fd03da0f841ed8d931baa0bac04680fb0432381c197925d25b24ce47114073ab16019c03982ab0306061470d42ab808601a40338db909723e72039d5b900ce01cc02182ab2ba6386a155c4ad01d2035c2c682ab0a0a562c0338073095a05246c6803d00d236e4090874f1bba084c98580c68557562c09d84ad01d2035c01180151171052607480d725c101ce0a480fd01fe03d402184b7096612b403990ed21d23a74440903480e7052407a8043096612e425680e901ae01cc2c48eb30a46448a039c06d0086) (ReplayFast.packedGroup 6 0x1c7c95086b70b0a0d8c5e08cfd1982338c1ab85691ac9209e3ef8826acab2e5c1ac8b06aca30d5cb28565382820dfab28c355167d593e2b691fca41f0fc4907564d8b321bbab25c55309f91f0e74887c3183d58fe332963e8f871f0c68e564985362d7ab23c6a72c8b0d2415c49418946138a3e1cd171282174c5dd94d50f860de414d8b5cabd30a1caf4547d8bb651f2b21c6650d0559061d593f0ac7f128c353563d8c2a1c62b1dc6150b9953c633286b329e1200e2e884670ace169c28787f7100558e6104820d021602fab1bc177075158d6a14876107da35fab19c01b005e123ab18c5c10ddd329e64d8467194d25e62ee8978ac5f1ae433f4e918c5a3a42b16c299250558ae23c8684ac4b589451d56298ba6175c2ed8a3692832504683500f8c2202d480756278c22007405a848b261558962ea85d919c9588e1aa83008e771cec37c561fac3e32bab10c353081d3eee7dd8c03184e174460c4fbbac423eec2ee8bf8ac432ff42eb8c12ac3f177464c4a3b94b628ec2e88a4ca957025404d80d501c652aa435c03710d55876afe83cca81f503c41f561b812e009caaf5619823248aab0bc5dd13ed58562b6856f17ed584e2f18bfcac2313fcb07c5530aaa564ab06c56d0dc158161aa8b18ac030f6caf783cf045208224a0d6052b9e1234240847b0c1e0f6c90c85912b3e2504b0080972c060fc4b0449419282582e391870aac130f3c1e880992bf9581e04b809907a1581620595cf091a11ec1ed92192c061644acf88632c01580e06a80df04f24dfab00c3db2bfa00c40e1955eabff18f488655fd86e60dd401855fb812e025410655f98cd60a5aafbc2790415483e1e88099241d57d68f684ff259a173aaf9c3f1087957c62b7919cabdf0824106810b04f14c2e985852eabdb14bc087858cabd70d5c20755e986720bb2907c72307e2483c1e895e3868a1c5aaf0c3cd1c6a1bbaaefc44f09f9576e3588700abaf1c9c91755858c1e5612aeac263087d574e33586650ef1573e307937cab931994aa955c7a3aa0a8aae1c36d07fe0f3aae0c36d07fe0f32adec14506f520062d38801105556ee0a290dba1b60deaadcc29b06f156de2b788c8ab6b1f4c20b55b186ae4242ad5cbbb197633dc1ab856d1ac9569636686e2ab4700c41b987fcab3f0dcc33586eea8331804a0c559d889e1402ac9c71f0e2956362c885c6ab17091c321558782764fd2ac2c1530b79560ea6889ecaaf704eca0254fba9f61df2abcc6710ddd55de3b083ccaab31ba4aac556f891214c2aafc3d3079e0d0c1765559856a1aba844c2472111555e37583ccaaa70db4a85554f82760792aa0c13b06f554ee04f93c6aa6b0b74190552386da0fec1e6551b8c02164ca89c05900aa16eaa7fc36d0ddd53a61b683d4a7c30d3c9f0549588b6171a915c6112455520e0a085a8a8fb05044cf547b80560bb2a3bc10b0175201e40385aca8e70db4a1483ed075a1d841d043c190ea0f0438c545b8ba6308a4d4c6870d02122c4d454598b32171aa25c5f30ddd50fe0758270a87705044df543587b61c2aa11c09d03cd4f8611d84168def175c37b53c5848e09044ff53af80a2030a6e8c60507b637429d5c3d706da0fb41e753a18ba64e760a2899ea737014405e53998ba6267a9c9c5490cb14e362ff93d8a70f16840e585f6a6b7152427e50dba1b61f029acc3ff0e314d1e1b694348aa311542a884fca68b137402684e2a67347941e6822f039d4c9630685150a9216d42ca85930a054c8e2a4858ca623037428150c9a1921bca985c5030a9214c2984c2471391163e2c78642a5d7026c2da85b7089e4baa982c02d0a052276306848911394c061ee9420a5e74e6c32e52e1848e15bc32452d98e3e1c624a0c03712814b5eac78686a59b03b40be52c986720bca962c02b005a0bcc0778502a3eb03ac07691f4a56b045404252a9805a00740af529f8ba61e0c37c529d88fe3b1294cc57f01e14a360a0837aa5131c9438552878b3600c2942c25101e149761ff871c8f07184441c88410f4a20343c152538e461c52927c6650d5d490622e844f0cfd482614a82870d01480e36694e8a3eb0bcc0178502a38b167401851bd82ee17328dcc5d30bae338a8d2c47f29d546461d19189845a04bc0e7518585321184342516d823216326cbcd970df1458e3de837aa2970fc4a5b51318aaa448ea908502a2231ac442950f5848e079a86dc8050b55436635895dca19f05f42e750c9ab1220e2849c1452125430e01883752163167437750af828a2ba24dec145028226f284cc1790b3a04e2849c24721230deca158416a113105c840d2990de941de112843ea0df0d7c191458f8b1e1be2821c47f0d0940d6245903385421a12807c48b0a61402e0a081451389402619c83689ffb15bc3734ff7848e07827efc249136d3f66146834105e53f469d385ce9f7717442e98c029f5f182ca8940038656000a11ac23527391e6e031879a8f2315543c84571820615c2103c0f7040d0c9e07c83269f3716649f34f9986620faa7c5c03f2bbd3df630194fe9ecf0984a114ed3845650fa765c33d28e5375639094ac908b00d4422495b8c0a3752147c28f12b51ea629a87a880bb08c402e40c7807a031a762c6112aa53a4630293e0905f0184417482181ea2082743c3d723e9261634585108d2f1c8c4c2400d8462))) (q (ReplayFast.packedGroup 6 0x6046db486d90ee17742f0886c90ef21dc2f1896cae931bac1d154a98c0a52a2b63d6c70bf618ac11880f0abf7183cafd81532c055d1e335829f0d01482690482f2ae8b089491b5743841e082c0949450ae8307140a5820cae7f0dc491b54a9a9525c14018573d84520812b9dc03103865822b9cc173027101de70d908d00ee0b14859475782961d5ab9bd09b1c7a0b1486557358c364f7aab1cb110bba2c62aaed55d1bba558c6d0573388f616542dd5731812e02641e9571b8e0e083aafbc0d501be57da868c09b2e3541e611b83ce9d333a648688ea705f6421274cd07905ee0bf474c50799d120be483c572f874258dc1de572dade25932ac4c1c52b115cae19c82eeae530ce419f86c4ae4f403c95c572586720baab91c0db05d55bde33386812dee5c8602c867eabff57fc81e525581d64952b40c6eb05125a02b8fc22d025e05f2b8ec22f246d4efe01593beae37113c018571989f6154c2e65701ae0231cc2eb8c82ae03174cb804dc39b863c446d681871dd15c5e5aa82a91a155c562e98a1a9b875c4c6e1818d1ee95c4e0c081831bc55c461a182f2ae1f116c27d570d80d204cc943570b8dd21a123dec7bd06f14af670d90ef058e42ca916c177245a0e8c7ccc3470575048e0919351257a3e62b84c55709555c1630285a1038a5c14b83d64b0bf55c1630296c70bee13f40e291d6adb307042fb4e239c463cfaa9fd6f10ddd41b622687789bd75b646f5953f20d95c0e14d82caae03177463756ff82661bbab7ec2370b995bee1c885caadf32e8c2e98b9eadef199c36492b90d015bc61b796f0a61b014c9864ba7974e2f0c2e88bb6adeb03b425556f382e606b2b75c5992d8d5b66b7596d8ade30dc401856ef8a9a161ab76c34905755b36b668a330bc23342b66c5db0ba628dab3ed6cd2bdd58962b386489477589451d967d1a1d5bae16482c31bed5ba670e90f1058e42d2b73d4f72dcb16741b886eeadc7183c8cf8031029e16dab70c20f041a094491b56df8172536ab6ec177074d01de70d80771d65587e37683a0993b32746518cb50ba2330a64ed61f0bae174c64e4e239c463e82b6dd11921de10348244e238306388ab6cd0a12a7e3822b6bc37708a500060328000adab015c0af56d38c164a22987c12b261d5b4606e80ed04f15b3e09b86ee932318444c8528584ba4a12b66c22b04115b2e308852ead8f18142fa445f8b36117a11cc17b04715b0e37781310b955b061ac86e4ad77159cb6656b9acf61b92ac4c5a10bed487e0bd85ce9b8f56244144bc997c62c341548bc899eb0f8433382e10d8a33d40e386051b8e1c4c1e84cf5ad92199c17086c50d921554b6384fb089e19fcb618023005e46ecb5d809b07c20bd436b86cf2d720ae4056831f10a251fcb65860f19ea5b028cbd273232d33d635b844f03ae33d2664c56f0ada332267ad21f117a05fc67a96d10ba231246648b492d9e336ab68cce916a6314c68296cf8ada0aa46ae521f9a2a336462c8d0316b633cc15484670ad242ea67ad6cf2da25b4c6648c4d169a33d42b7921eada715b48b38e371da2119c42256d19a2a336462c8b5b19e60aa42b490c4ad9f340c6748b5318a634142b6921ead9b119c2e89166ad971c2c38f96c0ad930f84b6256c7ad76199c17086c901361b141f080b90c2240d4a7c84f106420cfc14f836901ae045c01881c304155b16305835aad870b841f095c0ad83137c35c56b98dae03c420196b8ad775af4b5f82e10cce1b2436285552d6e0f8404d84fb00465aeab5fc61123c55af630291e2ad771b5c1f880f12d7306fc1e856b787c202b41af831ea95b1ca413394acad6b27ec2f18bf8ad675acc2eb85db14715ace66a85e314955ac62e593670b8d586e01b88d8ab7f060cadf54138f863d9e1ff936c913709846ea44eb8d9a4aca132c7250c4609949b643fd87e24db2132c60b1cde3d9c32e826511350fee1fd83fd09d5482e392941289d70f6cb0d87c3038e557c905802101e213ac30e895aad5f0f6c20181bf079d578e20095e307995ab630785b6abeb59a4afa56ab8dde1eae33787aaad5311dc2dd53dd8c2a4f72b53c3ff2aed5a9625184dcad4718cc38a56a18c2a1b3438e569fabaa03c2abbc36d2aee35fa323c0b50c8d5a760c18f94ad370d642b792daad330ebc37f56978492195296dd2db0dcd5a561ab919d2d2759ec2075691a8560deab47c2a90d1d5a3638f8e312d17156c38c449d893a117ab44c47d2b094a6631984a10b9915e62bc9298ad0f04440445685855242aab41c04f02bd5a0633f8059054559fe35b954cacfb177c66b567b8e721f5ab3cc5d917f959dea3f811b01de0d9aad2c3e52b4a38c2b3ac34526ad59ce1ac88c8ace3046413c80ed0b1559be1ab8355167559b62cd849f08bd59ae1ab8355167959a62a984feacaf0d54371558f88c2563aad5c59b0ddd51ce2a484fe9a8b0d5446447c38f8655343e195ab2cae0f6c6a281c7241d35be40688309a8b1c9c95086b70b0a1ac4a3983db241e0fc48a581bf038638c4a09863302fa1b741a48cf70ada351462d8d6f07063572ad5ce912b55599e1ac8b04accb58e4b31c053041956ae3e196570e3e4a84aa686b70b0a0d8cad55661a9ee19fab2fc3af0e0159761c983ccacb70d5c371565787b6595c90781c71a2d595e3e196572a99596630a92d8acaf) (q (ReplayFast.packedGroup 6 0x212642485f4b05b521c1765203a406103a1ccc6ef0d5e0a441cc582b8d9a1b82c14c6cd0dc90e661a383990571609e02780c2b00f601c9fa58258d9e1a5ac11c71f1b2560862b486e6b03f12f487e581d8c1a121c2da5751aea200c2bb6c55b2ed9606e367959292b713cc4ad58198c6a1c62aaac55b0aa64eca83cc23120f11aa636786a8a15b1664b875075a0ea55546f95075a0ea0b1c1629086a0eb41d416490ac9f7f086410e8fbeb02f0d645815815805e009c010801b07b65872c09c591302305dc2e5580f8c021c2a9a7d593269e38c2c06c709063d4da62c893f50b6a015c9b4580b8b224f9ac04d4cd0c0e601e02b85b4b0030ebcbb4544ba8960f4a7e3c05702b1017617083d1079a1bac09a805d0d9115aec00856b1f8d601630f914ab007183c2dd580183be3f1abffc1df03b239827f9c091011e3fca45bc285073e511201dc03b0892142c45b97fd81ea01eab45d68b0db93f261a282f29e0b0b4c0dc83d1190d3bfe84790f1058642d2777c7232ed61c6273dc65902321972733ce6703ba076473d4e679cce077c7e44e499e0a3922721ceef1c85393e7278eff03b63c42bfdcef703b63c2a782cf0d03b63be2777ceef03b63c127e3ce7903b239922b5c1dd1f8d00fe01f82fd0ad63e2abfcc2c71f0d5596ab28193030e3e726dbcdb70326061c7ca4db7aff636da7bfd7f903263dfabfdc1891c215fe66f881891b655fde14882baafeb00ac0ac57f18cce5fc2bf9d30f02b15fc6b9492e2afdf0f7c10557eda90e0baa9cbc22f07924e5abf5c55303795fa6a439204afcf112c29e849880f300d403c57e581b203b42c455df8a92577abf1c6070cc51d563aa942907715e4e11881cc90ef5e4c43b8d9eafc3016423d80309cc702440478e62adaf00bc01696d6814700fc05157df95da271c1248ac2afbb045426d858d1c7616142a4852eafb71c943315333820a4ccabeccaa714da0aa457657d78cca1ac434057d5851a0d0415c523b824e48ec0be57d39b1e012c06d9260afa357bc1138208a3d301248f457cf822209e2be6c5910b9115de2bb948b0d09592e227964a8a8f151c29d8640af9713cc9dd57c98bfe187c2fb539386920afa30ec61d272617d2be3c60110e94f46136862327a2196abe2c17703695f0e38a862d2f83154c27d57bf8dda1722bddd7bb13d6174c4f357bd976e2f0c2ea89eeaf7717842ed8bb0af7315a489b57b784ae0fce1f984388f9f1f3c37957b589f217d2bd9c59d0b955ec61d5825f08715ebe02c90d0a82f1464a0b57ad8e4a1bf2bd5c62d2dd55ea60349609025e00c2bd3c68b22595e9617382d90f8549be1128097023249babd1c225039905a60ff8168af4316fca43579f83e2073abcec2910579229604c8095063a2292a95c5372a555e6e29e844b092d5e6617782eb052a1b0abcbc227034209ca214c429083a1c2abcac0c7276e20babc9c18d030e3b82bc8c6670d895e3e1d59532909b1804426578d8f4a1faabc5c3f507713dfe0c38f7eaf1304ec88e5787a1660e0c88c563d87ca58f29e9c66d11d537de1ed83ce934b1afc27e49a1aa8216e24cec5e12ee924ce307920691530ee4454491d80da01a4462c5990c5a173a43cc6eb07490c466fb868b1c2d008e46289a106221b3c01146ad87b24f4a188c3110046267437a883f10161b3435688790d1d1ab6aa2893280470c4401186ad0dea20dc3e28697123a21e44d283869deb0fc49ab49a59dea008a4b5d5e70d09253e47582e12aad1ab601b896b00d601b435986ac804701ac03680230d5e01b403495948047253c1ac806d00d601a401188790d6a269437a88430fb6103c1f283a92f0b1bb42e540e989025062011c311133a035c0738369129e0d644d0978501d2008c37886b90dea4fb4333883f0f42515431682cb09f60a64821578580da01ac88b91090d1642b2bc1c48129d55e0635296ec8ae300f42b8472f83021cbaaf9c7232be55b2e05c96ca8e670f643994f8b81f23e2a769c10b1da54f5e38f93d6ae6b17fcb9a55898c0a5622bbfc7252d311d0e22d874293070dcc4c1526d80c649b2935c06124d5566e030959aaae70b14ab9577d897a00ec03c54c5811e5312bbdc35f06ba03c29c8c60727215de6311865aa7af4f5c38a5773a3f65b52bb8c6db0e2d503ea0786f4ace759cc593425584aa5dcc6ea53d18e424db49598dd507f20fdc2a7870901e2046c2214a11a99220aa492c057091d248608c928e84ab09545088aa884ab188c43787210e2a0d2cbb9892512424f4412a4a118c4621bc11487210e2a0d2cbb89773124a2484bbc8a1104d64f44078577983ae05fc13881190cb15dc6311977110dd5dde38b83452bc60f4409a81ce926f24dc37a5775827a535abb9c5ff18b55dc61f88c34aedf10ecbb6c33f28dd5dae1fc83f701e157ce1eb95f2aed305dc0d951b9a37233542ee8d0caecf3cdc70d81831f395d96191832106ba0bcabb1c30907a15d86184841f07a141be056906eaebf0134043575d80a6015c102575b8d8a388435747b7a1de423475987b721655d66b948364abef025c04a95f6aeaf025404d852eaeab05e42e597090b915d4e0bc83a4aea35bc4858574f82e20e92ba6c6ed07455ce6afe80310296070c2ce9738ae9719a423d867e800703e400156c78c0a5b1a4b6c6870d0219a42474877831a) (ReplayFast.packedGroup 6 0x832c83c05f058e0ca49345905845209dc06d8408a94f035406f8276a50f04b4943533987b20b84c388cf52671212642494a6b20704a40e75901825208940e758ff821663f602780bcb1f71b2419085550bdd63e62b488c8b1ef15a496d5027805e0bac17883450e95407670490ed097a43a280dd01b203a376c1629026a03b0b241618dd8a03740746eb82c7203563d61e4800cb1e7012c04358f18ff61a0ac77c2e107b20c82c23c45d0a014336866909f058a38fa097d3ab28520fb4097948d07514ab637a8359255d0b3637a92ad0599158e2448562b08b16449fa98130b6a05540a684a72de21ff2bb3c3e1041119be33784a70d4d5a4eb4986e2ae7f1d841d447ef8fde0f32a36c635243d3aa6016801d02b13a6e74d8adb027a304274dc13f02822a5a745d845308d0bee04d855328d90bde17d8ea91d160bdc74d4ee3846248da6dcc36d2e7d3686bb38da11dc606446dc4da1831606146d058edadda1b129f5c72907be4faa717ce29097a38bac75c6732b55559603587449edf55947b758e98b226072c73cd8d05fd11f623e95e4b1cb1b34bc858e38592131ac70c2e10d91637e27986c8a3ff02ec06d810f23fe0bb2c6ec10f01754e3e1ed938eaf3f1bac1d054718a72088c3ee50d3869651c2843c1292f3d41ee1ef843e85f741ec86982fb210d41ee17e82f920f55c6e382971aae7b08bcb9e58db8a32502c00e935aa8eb0f24a3a942f246e1814c5658d9835e0ecac6bc6fd0769635606d82b88f270e0c1564745850a50e20f6c1ed039d0a76c6795090b1901eebea91e7064100e6162827f007201ec14e87930e89634e0269260b173012c95c5433810a50ccc534497867262e2005c5370426062425a84970016003a24bc189096a084c24b58d18cce1a12c57c44d315d633e2c486090b194a3e08d928eb19b494ca1858cb8a0613f430185f6b1930bcca9782ecb18f0dc4097839f3185631635086eeb18754bc3b083d48d7b1af437758c18aaa1aeca3c555986de5564abc58bf867e03c41b4855b2a0949e629d833724f14a3e19f928eab371a2424d4497ab36125ac5ed48705e55bf611996fcb1771dac3f4849ab1730c241b258b7843e62c2976c11325d913a608b88088893112427444998692156436e444b88961262c5ad389095562ce269869d286612aac58c091066249e2a1cc4532871040626d808880f7040403d58318aa660c2aefc5152bbd513e93b849a8eeb38cc3ba944eb15f132c3ca58ad87c202b410756cdac4250acadc562982a6058a714d6291c5212dc8b35629895e12cc71b4a3b94763916b6696290bc6177452349c3938627142e989ca8ad715ac7224f6fa09237740c58f6e9db7062c0c881931db547961ec91e49ca3394417d82f71ca9394672882f91ef562ae65a8ac7028a2fd2bdecb93172e174c5ce57bbaf765ef2c54d6f107455b66b6c98a914fe050453a58a9827a04fc5b856d993ce26d40a289dc9eaf1814b6c4e4d8c2214a2723ce471e91392e7258f570a163932725c50d0a0e392ac53c01d09556296090926ab1030244c4058a3842605b2c50c04f02c1627e02b8160a16b273c4e981451365003e928959b001e125a847d08f216a0b1470e51e5a3ca08bc1e6589d84b2196ac4dc9c715be050454d4de58462179c0e8474d8e9a3792b77c10f0a4a5bbac4ad8973129626637783c50d91625ec4b824904862992c4bcb3f048229b2c4ac9d713a2091c4d95893826a0732c48c113311f0134042588d82260222c45c51b0bca5faa264c4c90cfd483e1eb920eaec30f7404b976129252656a6f89949c9f15b432443c38786393ac44c60d090e5d5ac43c60727f56216240937cb107025404c870706416206198926ab0ff0f5cb98587d87ea4db2365c09b01321b2a7e0c09f0a253bb61b494d29c8339047764e739ce63f040ee8f02b0f752ac23f97569f970db4b984e758132025c1b691e49c93077473a4de99f9639226c4cd891bd2361417b8d8a9bd30be417d8de8b0f3026404b83ff29d109360ed824ca487026404b8de69c07026404b92429bcf0f5c1e84d899b12379c17e8e02b0ef16642fe5599ab320df2c3ac02f005a0ddac19c6653065579e30684872bce4fcabc9c02d0b3e4eecbc985f4aadf02c41ec832106460b7408d956f00615a7e1f0969eb0e70f64c3982dd2c3961ce01881cb2c1161c6333802d05c20dd4475934123ca15540e584faa0671234819473385c20f64399986f864261b608680bcb0d719ac14f93f2a64b121c76293252d9561a61e586eeb0cf1c7c30a871907ca18ec20a58658c5a1c52958d1f3088520869588820b0c727c4506ca0d028a26e2c30c4ed0d85617e11483a2b0bb12842e5585b824205aac2cc5370935208e0bb81ae8e7b1cf441158578eca05143c49332b0ab071c9d5569faef65a7ac29c2670cb961461709428b09f05ec2e44acd99a2051456645238a464ee2c26c21f0e59612e12c86250cb92b460a28ad0b0932bc40a28d0eb08f342c2f08a48b08b174c2ed8a56b0872b8c0a08a9eb083272c57185d515e160fe33686c4b07b5414bb68696ae0749ccb81576f87e25a3496c8e3107ae1c8cbb7583b87961984af047df855256e434787df0f715dbebb795f2b07319b4c1bc6cf0d8960d61f0938e9fa33f442fe5833afaa1abac18c45b0bda140ac17c3f10875))))) (q (q (q (ReplayFast.packedGroup 6 0x8bcc495713afca073232fd7350c365e8c32f52f3ae6a186c97957058b3218b4c3297c724464e9c2e795030d9e1542b77c6ed31795aa66648d68a8a718cca294f899f1217eab3ac13503a557562b7856919e509360a6815500610846108824caba70464c9d412f86e204ba22ec45d31811e4e199879280170414005553d8312628aa8ac4ef2f2501761ec805ca9c30f7caea537184564dc230ec5ff0c3938960158e24a0df0f7c83740038436000aa4ac53d2a792446394891089331a9424c464b8c965bba9afc11b26bd51c630696a8a3d3066c8f446a98cda1aa203cc0f500f148ee0cd923aa86b00d4bfe54178a92505a9f1c3ab2f6d1cb6304872ca6131c84c8d52238c024f8a8bcc1fb31fd457e0f499009cc7023473151298b2260220eac22d03a9148e08785229c5f1004bbb4043895e010a716c3db2e7538a61ee97649c4f1154a4a4983851a260a712c0192e09048e10d81229b8b0fdcb3a4c2d830a5c4a614c60929c1309633495d2982f0dbcabc4c0d8c0a50d2396c7292a29115e22684570b75186630c872c98031b0c36485591b892fce08593b887cf042c1f34a9d80aa488a126c0f70499280e0ac815d00ae5062213c2bd05760e04192926a8837106c213870a8be317c48e9490f921e38a425c84b50962389a487c90f140612fc25d8e2c9407457c2608e24921f38bc8b0490da2f244a2485c6090afa11fc2944413868e0afa19ac335048609245624335a61228b20d5d957185a2434612995d182e174c60f8be5133e04eccaf8d4f329e2fcc4868c2532ae30b4cae8c170ba61bccca48c29133e2f94420880d183e04eccaf8e4f181a20e43d285a708c219242ae994b153a04fc501856f180215d4321890b121e157423086f310861f6c41f880b0356137c69684912efa1a44346873f066a1b7ca388412b293655c616890d184a657460b85d3133e2f943798841101a307c09d995f1c9e303441c87a50b4e1184324855d32962a7409f8a030d1265246a78d2d035706ac6b5595fb29e2fcc4868c250476091c88e8a9c8cab091c32a595db1d2307ccadc62d0c0221f42a893e2b2b316146bb5957983e1c7caa6862d10fa61949eb85590d321b72caac2630885236639188d8b2a71b34b0659518576522c3358680b29f307cc988be4a2234444a9b95970692363aca6c7b1060d652e76287c2b29330a425e8c010aba01bc23084a309bd52961ef94a4b28f055424185b8b28b52341e659438cc2172aa12c2b5052d4fae394860b07be50949f559418c120d6a8c8d5c306da0ffc8c8490d8c462432c9fd45f0de948463059210b27b19949f9490d8e422432c9cc075098d649ec9386e0b0a704fc4cf49118c16614a486c71912222434c9c8e7b0cba196438a993b8a9e434ac9cc5ff183d64de9b690d3256538be7179174b26b187cac959339cf6162432c592b91b6466c1e65917828a16b20f0c14503c15fde30184ef08f214bab63c54f0b1918c631886d524a53de6b6384f701e23d5e3178f569ca704c41bb4e519ef2394472947fd8b265304a66861b2e6a4e7cc04812928aa577c2e4865b0f324e9c2e3836d0ffa5042942d3bf10b142a608b8278a14b61d49c450a38b96049cb584ba590fa6194c579418973f0ba414b4b9187e21b3c7184a7d87460e941a397f691b70d1c16048d9b22e1c6241bc6cd30c910568518837082a2e7c2ea90a5325650545c892d1075e1bec1b186b10c6e1adc5b68b7d174a0aa48498a7d11b2103c4b783e50c7e38c45c2991d2542161485448d98552236c46c86370fa61f543dd879f0f8e0dec1678387071604ec03783e5170a05940d7968d1c621f0c36b9284af7b0a44b764b918baa2e444f04b9f882a428c35b8b9e882b5ef42e98415175d64be1f8991722951056bde85d3082a2e4c316914b170d1056bde85d3106e1bd441f88430e721f6c37186e7175e1b3431f862d082a0f9438e592d848e4b6abdec63732665eec41b83631ac22ef47cd83b4a1430aa48504837a14620dcc968637325e5ef42e99933977a2e3cc98c62d229560be39183d7305d64be41b85d3214664b41ac8b0a9f3718b47cd592d8baa42945c8835932571adc57f59298c5a16649f44b91a82a1adc5c859279056649640a968ea14b1adc4f14837a1462e7cc0b8b930d6e2c0c31b97bb214a2ecc41b8b7f07561a5c1fa96dd246a5bb241bcbb70dea20dc3e2883f10160aa41c383e50d1e648e3669356a14b428c3598b9ea14718dc25685d10bbe17745d389e7282a2e4cc0b85d10c6e17742568ba70bbe279c2b792d1282a0ebc1b186b116062dfc2568bb3055264943668bb50cce5e449f695930c5a648cbea94112362429425890a2b24b1b94415879f102a0b3c25c8692b2472c0c5d98b7f055242a4bea93930d8a2ed2c90c18f2665647e0c7932aa3ff04f40a08abc9efb199cc6f98d11efa0a1c028830f23fd647634d9392b237189c36c8714b23311fc34354638b92171c0bc9462b22f1c8c21e843b2eda1c5a7c4c1cd03a608c42fa44498a8211227bcc09d1ca23de417e8f88b1370d1c9aa543f81b650fa524d89b149204fc0a28a009493292409e8c14b22b042c06059138a62180c281852ab2231ca4a8654a587565292c5cc3093171643e98c8718b21b46ec26f854909f549260c7933324924caac85c20b009e0822c84c05500a2) (q (ReplayFast.packedGroup 6 0x49ac09290189d0b3a148844745850a019c8d04341850a019c1a087450102049c8d0c0d529ed1d167cb93631f3d0d067e983410e8a3e8c9258f9e8e8b019c3a243419fa6019c1a087458102049c1ce80d50e890d06398840d065608540818fd3099a46cc0338fb71f6214dc0328f9f06824c9ca42838f0cca035498787448683012c06d834124c202047c6817f3302024492b4fd3899a0a1403389432476468430b4e85a21e002c8894731834a1cc40d4904a8e6313340d290632366419c29b804b050a019c8f997d324c24bf481f838101aa036c0798e85290a0234a7b811f06e2049c094812d1eee3f4cc62821920d60cb439859a19e823d847ae8f531e660cac005599f83460e5cbe95937ab2e1994c9b599da6f603bccbb599b825a2162ae9c7212ba5666642c989f0d09665e29393b8b32b63842aa88ea85ab09ac08e428385060cbc16a4ed9830e063476c59938cea0b7c362599187b20b8418f598f8d6e1c023f7c7ef07a9631e035803105761684a5858b38aaa5bb40de85a1318954c63598852934b15544d2543381365f54a4696f12a623f6428098c70396168409c479389a662cc34e802f2866036c15d4767843e0e0c3b38792a607023c9815893845e0f1cc49598d81fe017c196854524d1662e08d935d0a9e0a7496f598981b203b42c659878ce619d4126598587e2660e1eb83ccb3033ef431f8fb6b2ff65248e6597d8bae174c5d158d5b1aa0212cbdc14b040965e62cc85c8aedb1c5cbb6871883ab0814a9681d4b2ef046c2c65495882a2ec23f2d4950fca5e6acbac72307e241ea939d27305a165ce1709790b2c302e4985585f8aaa06f2437c61f10dd5e8e16f8296ad37607437493f2aa730a643de536985be19d414b469f919a11fc35c4221aa722d7a052c0a50d3e617c34f83e107b22acc383870907b20f84b4d93690d3e320411097a30d3e0f64cb08b3106b2424a110c69f04420f6464457a38d3e0f741ec8c64a6d31bf49b49976acf35e8ccb9967918255e8e4fb89ff0ba227ea9b4d6990b224df4bd193692dae65d2cbbc59127ea4df4bd193691d5265d62659708a6d316449b459738bbe17545fc597183a607448c48137005a03b425585ceb2df1134b7d596d84620742b4dc0a50d3e5a6cc2fc3d919194da637f93690b911ed619685470f695a6e34f83d907ba3194110870707b21a7cc2f922f1912091c598969b18e165aeb94937ab2d306bc0428113022a4432cb2c59132c9659e2269453095565962da98132122602aca5c56d0dcd0a460bb81b1329600ac2ce812b0c2e48b2052c3d90442029434f8c88814b1a7c1ec9961014a0a44a6b85d31901658e1ac9088a1231134b8442918d3e0f641ee829118c90c762c893f53026093422685b485231a7c1ec83e11566658405294d70d3e0f64498824732c20294148834f21210a4638483d90bc2177418e8863048e658405282912d22486a18ed885142d0a461f285910e1216d49fa83e132c2029414894fb03ce02740a683d92dae2a741269487063964ee30a958a852305542c89813327611343758291049965861ec869f17bd657e36793b2afbb46ccbee595d82224b9acabc24712dd64063599596a443203c3e9824932024882ca7d08d21de0b0c859591b8d722332c80d63d0c85628e07d98a2814b04ec38493f50d3e0f645ef83d907c21a7c052814515652ab623098d0814b0f641f0870907ba2ab4c8083d907c22ac41108c83048e2cbc052896eb2031c241ec83e10d3e088409d93f51902174c55a814517c1617e34f83d907c22aca556c13b155a2f5c0a293f518c5613e23f98d0844308841ec83dd0e121c1cc21c6230e323754114990e9dcb1894c274da39b46062c772566183123652a21d1b32f8944a6b30867e84431a7c1ec89310c460f8411083dd0e121c1c32c8e7b0cba5154c8d99010b9908863848707044218940bd865d2f7e617a110c22107c20f7438487070c46610a110c3e10e1205dc89498c128860882c60c015003e019cc60594b82ee06c4be2804902c108869f88221256544a60bb859122525334ad98863029a64ec3d58fdcb2775b94a85815932765bc2ca4d7092b2964ee2269812b26f4c3c54e591b8cba06841139842b203152cc9b56618ff60a8434344cfae8e5982264c4cf09914c4e9898788b1ff172cba683471171499607096f124c963060b081b28a7f188c98c40d3811e14fc069400383ba000ac50c1b5036e05ccc5053138eca4c4ac54d1fb313d499693298a8a97303d4a5c4e9b9d3629140a289fc8a83150439858a38a1214d442558439cf609c432e4101822a0402bdbc2293031574e38c82218442574c6ea577d832e01d45af41e1828a53ec0f04c19aefa610c09f813d18315df652689cb028a2812979d2f329990a461489636ae771664b9a861b2ef93f763758a7c8d3f0f841ec869f2f6d3d9637583712cc120967f18fc51fba3d944128dcc8d3f166438487070c5a619443a87192e7610142fa8555274e1aec34f85ceaf6f0f641ee87090e0e18b4bdb8874affb5ff40d5580982e656528b1c247028a458abfecab7028a32129efc5990c5a4f7a34fc69f0db95ede38c822f321d5e8e37f93690b955e4e431824c866b0cd46608aef048229629efd3df2efb4e9c2e45777a3360b041a49790aecb1874c99573b8b3218b443a87190dde) (ReplayFast.packedGroup 6 0x44a43c98f508fd30a142a2894300960aec166816501c2019c24888528fc7616c0b6821f1e7d0d1e2568067088e4d243f187e70f1e47741a3816b02da047c10f912909b63cf23b5c3d90799003e3f4876b2292440486b916b043e041c0488537001d1fa6c2d816d043e3d0a3b5c4470ec61dac3c787e9068e54ac7af424fa31e41ac8ae91170c7e103412747a9a21e442c3d490fe90a7172caca86ed0c9d18668c5853b0c3120be2a282850576036cb76882f23b6464a417c2850a8a11a402582bb01b649840bf82cd02ca002c2139595239219fa213d6ed1f3252348c6911522b63d8c873917d0a6e041c10f81210122109a3c6c7630f1e11aa3a2c6070b791cc68cf85ba8d4f3b447ad93b520c9193ead59750859b002c064844b059a5774142804b00ce250c15d817101c21fec33f42cd889603242a289432cbe0a147cc846900160a64152806f26c218e48e583ab059a3ddc7d1840d1f2d0b365a182cd198d18e6ba4867e8a8b112c068449b8a0a075c427446dab2a19fa126c24d0b71112e22582850d660aec07089430f26012c033867931fe0a3c2e595ab2389112e359894302ee0322127c103042a093c9d8878c868f1694022846c86831bbc189c5a10b3e00c217cd13d0dbe43ba068c00b2bb90326025926101b6521400580c90d361a8433f40c981a21e4c06440d18096498406d953129090326025926101b6521400586a30cfd002e26c800a814f2c2c1ab8b44801746cc00580a71f6e46ccccf9136814f0d041a48d8f050a5bb43508067014e0264b7340a7850a0d04b76868901a20c4c25684cd014e002c0648537068e025c04a849b1dd63ecc7cb8f8d1ed639742258107007a0be40ee8e2b0fc5126e02580d524c20d240bb8d8e868f0d041a48d8f050a019ca7b96ed0d425b921a0c28500ce0d041a382bb01c219ecb7343419286133433d86a686270c4c2278285068e523415d80ef08fe5e4427e4313889e012c033828521a2026c1a48d8f2de211fcc5940d18096479c053833b099a21440688431084a4a44ba685ca81a3479c8f9811325d20c4c19d8851075606c445b864e81933ec4ccf912c8017029c26691b3095a0a1400580c92faa479c15c97d3247a250c1a4817f01a2418c8e5912c81a31a2403085450a6e0d0424d92770c723ca479980d11e8118e6c2690552396446a2a2cf5d22ae463cc2685453175032605384cd236612b4025828500ce0e040648f5d231645dc0c2985b0ed611d423f87e92f36460c04d90d11eca50ccc5988532f22381c15d40c98702133425682850096019c0648469291a0aec7cc96ed01c2036c077926102fe11d423f979129ee13f408f86392302442486e91510a76041c10f98808c7305ac29b80610ed61d943f4979b21be442c06891528c33018488990e522b2034608398b6819312b434480c901a20d063b587e930b103461a386a10702002c053804b050a019c71980d128ca05fcc2d83411e0103467899069024206140b540c9868e1a8415b86890702002c05384cd095a012c142806720c645ec7a981112396061423a847f01a20d0480886190432499c3b587e922e614d406446198136155427d8f65318d0326090917b030a019c064917f0ab61c4c11593c30e8a03ec76640c9830a03221a0c475012e53dc09b953e81a311fc23a818502ca02644d28f6529ee54fc8b983a3026e14d48e790111f7e45fc064c6390c31002e05384cd236612b410980d106820e04005948d0d120324417876b0eca1fa43c4873122f664840eb81df1d9a0c3c93d47318d126162064cf611ea614dcc5d953c801712b48d984cd01a20d0411d8165014e002c06491f325da06c2064c895095a46cc26680d10682002ca42868907020414109823b02ca029c02580670e6249840bf81b124966684090882f0ed61fa40648745b0b243748a891730a6a6202398c2f5021201fc18f870707ba1bf41de8eb5276a3ce21a3c4cd10a5002e25691b3099a03441a08381020a084c053804b00ce036c1928349068e0cec9308e85334205fc064800b0242461c8bd90e522b214f4c404341820a084c03082852faa479c15c923d12860c941a486891d0a002c8bd90e522b2464c29b8091289e49e2005c1050426018431f800b21ba45448c08091081a14ec92c95ae81a3084c05384cd23660a147ae91770302048406897d523ce0ae4871910f064a0d24048810324a215148c740d1a36612b42669177014e3d74397876b0fd25e6c8c1804b00ce032614290d106e2113c33d847f286662cc37797910b425672053d1b31fa6029c012802d025a03440648341035244da1a0c12d06e2012c93080db29625212068c04b00ce05fc93080db326e5212064c0a70252047c398834104263f4c1c084cd095a059c3b28789019245ec808863f266608440eb8ecd021211fcc7e40c9823e084c1c081670ed61fa40828129050a14dcacd948d1fe6109a053c067050a5ebc1a08fd307021cc426691b3095a012c3a2926102fe53dc04b80e1290a1a240539177230614f406440a7814e022c04b804b24c205fc99383411fa60e0439884cd020a468489640a781c252143448095012e012c930817f06823f4c1c08731099a46cc25680d1019245dc05382f51129032624d87e723ba54f49339018814f03247669173202214240ed8771014d468610985370016))) (q (ReplayFast.packedGroup 6 0x7e6fe8def0586383a00ac86b006e007c00a806700d2056c42f882f0e4600849b7806a80d35e3c01b406790d6569c01b806900ce007c00a872300da035c0728161062e06ba072c06910d6630206bc0e501ae09cc432801f002a056c454406d81ca007c48e81cf006e01b403497851d0d21ae01b8723240d008600a802110d60a8a413c723087d01ae0358067104e21dc6ce82c31b3d21de16282c91e3921ae8f08036905f54cc01b482780d6019c78a8d9b058e3c5a3a6cf1d1b3e0b1478b46198c0e0d6a1b0c6130e150aae300940284f75a7479841939b6a0b0c6d940e78322062c7704037806e1d3430c80e704f5061e80d8db7032606247bf82c31b69039e35b83bc806f21ac4588619006e039406b806900ce039c13c9551030e378c6e19569105e0b1481241878c322582073d54b01ce186407280d7030e09c430583e10555061e4588067030e21ac413806906b236dc6ed418781ce21ac458861904f6007c1b088770306061c44a89771e6240f48e887f30779225645880372afd21de03580692ff23e521b0c0e71162209c1ac886b0316064c30c827b00d23db444a83bc81cf21ac458882701ce035c034806706c2586c1a98db710ee376c7b6818b207925de43588b100d625dc0c59085058a42aa4bbc06b00d23dec1628f8090ef039406b861904e2586c073836110d601a403380150042381443b83db12ee0bac4a4cd891d32062c728487784f61864b6983bc8e9b008400a874d116201ac03380d701ce0d841519074905f186400f886328a11d3603580671162039c06b836910d6186413d882700d20d641de88950e9a20bc43b48958c32039406b82790fe609c2435c86b04f6186435a83bc90d7186443588950d6e5eb249ec3db2b2123f630d9502912b18641de827a8c3309ec30c83af112a551449e4895904e22c41ac86f510861f6c30c806b00d2225420748b18c325514458489587ca0ea4376956a90e70f8405c83228fe70f84b6946198fe61862438c7210e2d18661da827b929221cc13d886310e109ee44a898b04f621cc30c813b292e23f24c5c0e501ae01a40338619036a054c13b489590c6225213dc87325a2262c0338069036a18640a9939104f521ce4a4806900ce269409d81b3123a21ca44ac06900ce22524d2d2d1134a24744cb49a5a8aa4e643118022912b22540da494982fe01a4033801f002a218c0af8da0916f5e1c7ce489584c26302417c8632ab5209e48e89488fe7569c35a47e98d9e1aba3f1c2c91bfd1ea602b96628f270b849f783d10dd61c2c38788ea8f1b164c8d1475d8dde0f2cbf646a387ae0fc4b03992e8c735dac46c461980ce01a40d945f18d861b241a297ec8a8b0d0cb77449b8ade15b4636446fa91a35fa234c47f0cfd112e35b84810dfa1c14a0d4449904e1b8a223c6b70d0d109eacf90c2871749d41c543e98cd60a143404347a39e0bec36142cd80920212127c24f1c810a3e14781dd03b63c3a147cd2f03b23a02127ce7303be076472f416f813e34ba0b6c2050f8648da0b3d2530811002e033804b050a002c04298d501aa036ca4281670f261a8caee844d2ea105ae8b7917b095e462a0b3c2850096002cc6a808501aa019c429804b00160a14c6a817731e504e6109821f20a1047e04680931cd5034637780c98bda154cb8740459b72003e3f792368017112c00780c903520b340b2800b050a03444a18f990c71003e2a2894300960a1415d80db24c205fc19283812dda3e6423482cd02ca002c08f800f23b6134431c882f2396093a007c2cd050a012c005854508d2250c7cc96ed0576038406d87170e42047c09c821f291a49841518707063e05fc1928381095a05ac0228f4d1eaa003c2ae9417068e14f47ac4045843e04840b387630ed21e3c3ae87cd07d20114880840d224e472c82e40458b4a0114995849b08dd05ae15d80ef01b65bb4213917d22e23d8c2c5844702420114282878d02cd04e60b2804b00ce214c8ed915c823f002c2a28943050a3e6402582bb01c20b340b28067089205b430c82850a8a11a4a4689431f325bb438b804b0576036c93082cd02ca0a8c383831f00161c1438e979102fe038403391cb051e04e41c0816500ce214c24f84d1006214a408f884f02d6075c3b187650eba1e240b7821326664514c8f8f3c82df41349958f0882db0a142a2894300960aec06d82cd0546002c19280e10702019c10f816d0be2472c3d491db09a244a408f816f0ed21f341f4840d0dbe419a3d4c16510a517c6142854512863e6402582bb059a059400580e100ce112631c879310a505b6166821f0fd20a142a2846912863e640b2800b02da18e43c990ea82db1fa42a282851f325bb438e948d00960aec06d979101c211a4166816500ce472c147813902da40e48ed903e82db18643f482850a8a11a4a468f992dda1c5c02582bb01b649841518707063e002c382872102fe03bc0b68765089104e6c1886ef0cd21fec2f8813882db012c14285450576036c930817f12860e040b682cc88931fcc3d484d10b1643e4881850508911ea63f987890a52213c0eb9333220a476c3d446198fd20a142a28469291a250c7cc804b0576036c93082cd054605fc19280e10702002c44a88b723b613443f187650c3122de883914f043e059c3b487cd07d2103489591cb20c12256033811f0242) (q (ReplayFast.packedGroup 6 0x5ca495b45758aea0f24be5457589e61c4c363449ba7d2256c37487de814715d4051885f0f8a24a466a8627194215d438f80a309360f940d5896119c6458c6068ace92c3028c30f8303002a24a44b880a30bfe574a494c0a30c5a15d438f86fd0d62199c051849b25b21664c4c891da82221f23efc60309e6637c9cb85f88aeb1f14051857519ce1f7c3dc91b88fbf028c2ba87c519aa126c7488acf035605143ef4575814624743168574923b028c31686670146126c2cc887d0dde50442fe83cb268123fe35c868091831ae4a0345758d9e15d438e48b1802a0c4cbda80308f7317fc3dc48a987b65002432c82f0ddd1f163e29405014520be00a92f68f8b028c3e2849a8fbf06aca6b8ce68f8b0054300862d270e488ca6085930b6a21f402b844f10c91ee600a861f2996574c18145758c4e126c1ff83b509360ffc1f280a30c5a15d46018bcd32f20594a4f45758146126c20183ff0aea18b42cc8d6b32f24c54b8f94052f9228ea2bac01501465244316859909363a442ba83ff07ca1f7c09d837b0f721eec3e287d3081e10441a7823b06ae20bc30097c70b6a05340aa922310fa624c2298865ab465042417d979105e05941c48c4a905f126ccbc816503360e24c50999116f91f7e051849b1d2234fca0287df15a2335a3efc0a3280a34fc051862d0b32126c74883ff07ca35accbc81650fbe05142e98acf159a64a439085ff2ec91f7ea4f8c468aeb189c5f4849b07fe30e465083e5014615d409d837b0f721f141c3949719461f7c316981a8fbf30e464f82a9167118c62ff8dd48aeb189c5f4862709360ffc61c83e501463a44a028abb193256f43dc87c50712059428fc62d32f10d9e36793d28607187ca1b40a38c4e326c1b380a30e3e564c1818cdd09360d3c1ab8ba105c223ac9ec99910d8e19cc28f97c08607126c1b380a31c620ffc62483e52b26219466c86271936337420787d50fae1f1c39c83890dce0594664874b06062e849e9994911d50c0e051886519b2189c64d83671c620f9420787d70e721b9c66487d30f5a337433380a30e3e189c64d83670936337471886c30d8a0b4c1df91990e160a6428d98d081470d9c4328cd90c4e326c66e896712c6126c66f86310dea20e441f88430f5a1ce43ed866711d62e841ab919d0f0e103c2b685650aea085412383370ea61b143a482d32332028c18143678c4e326c66e849b0d9a1b3c66d836707fe1f7a1b3c8a919ba1b3c66d86d70d9a219466c86271936126c47f88b101b208ac118882f05c223045d083672d5e0d5c6a58247159520be24d83d107b620bc565824710d523fe3338cdc916322a466e86cf19b61b343138c9b093622c41708ba12cb620ac40a868f054a230437785c107521f7a460c8c1093522c666e86cf19b61b343138c9b093622c4460c36d0fbd22c6377859d0fdd22a636692d90c62337a44bc4010dae1c5a435c7872cf6596a432d2b319ba1b3c66d86cd09363d9c3138c9b0fbf31245a4844986b21124b4746318c4e326cc9f83591691189e00a849b0e460f5c1f892430c62219430f86290c4e33743ef8cdf0e2e1b3436b80f1327e09bc6df4865802a21943ef8cdf19ba3364318861509360fc492183d70e461c5c366855b0dae64fc37a834f108210fc406823b2f6e190c07885e104d228d23efc01519ba18c424d83f124865dbc5c88e31075a2fec66d86cd169231243ef8ba119ea0172432c62d0c61218e301950c8d1b0b4cc724631a296126e3468c610e4631c424d8c730bfe187c318823b0cb920763678714893731dc63899290c6e1a34630872318e231b424d886518f2207443588632e0221de300970490d71a349ab8c6090cb31c442fc62d25b1126e638862d0d1a318424d86370b0a31b4318872318e235e431d885f18f26194431c6cd0de65174b06485f8d1a31841fa8c3118da31dcac9981b0d9a31d4b06882b324a2caa318c68d18c21c8c63b8c7110be31e443192d907f218c4639886b0b0a126c43284211ad121ae30184f327d217e48d585a1039921962c2849b1a9918c600a868d18c2218c4948c7118ee18c477787230e5a17fcc9948638c5a31c242fcc71103a4f7c63885ff0c061804639858509365c046bb481d8d1a31843918c7107be551a328c3f50ca11a365ec886518de218c63c868d0f760de41bd8145155e207414d8b2a903b31c4302871f10be1c2a346c81d10c631e438f8c7718e221f431698650922606c366868d18e921964318c790e3e31c45d286fc90c731c443b8c6f10d6164c50b886318e617844ce94d70de62abc09d883930061fd4230862d10c921de63b85a310ee5c046cb86f3053220e43d28895955a169a43bcc710bfe1c84a3e8a1708163e6cc21486b98e231bc3008593242e4f7a432cc710b2631dc91193e909ce31b424d850e90c7218c63c8c710bfe1c8450b947d25e631ba431c01518e217fc30f89292ba664d242fc3db07c22e12417cba107b231c235ad2250c910c5e0e1997a82b700546e893e505ba0c4a072d745041d035e23b87ca80db045c804406b8de65174a73406982364b5200ad5a70d6a0052033c4b3217500de09d9496802b005448e88c080473704b0686150d9a494a00ac91d10c623fc4cb80152b4e008cae8803712fe25cc2e9939d112d00dead3802312fe174cb2740218ada232200ac8630029) (ReplayFast.packedGroup 6 0x311aa24cab7190a4344511543b8946164485193fca56351949585439a6ae18cc6d948a987e23f4a1b5cf0f06d60ee20adc605223a22a411d80b30c8618540ad41e983d2196aa1bcd072867174c68b515381b2454aa0dd4f32c8a58fa1b5c15329990c5618a836a96072c0c1ab8b3aa807188c9b684210cb5500633086eea5371ca494d53eb8e5209b461453e1848619220b3c54d0a9e059a6a3d36d1a8e4aca7e1c4a32e8e1994b2394f29c9308cc38c4e439c865ffc7248fc2a3b71ba48ed87faa7a7516c60a50cfa2a21664ac490cea7a300b49e1c59b2d614ed61ef82532dfa10fa9d8c5db15b94ea600e80baa6df0f849b7539782e645fa8d5d1ab06354dbe4398323016625b29b2c6072a114d7e085831ea69f0ee43515349837207927a0c2311e81499e3329266a667043c9cd532b8c16256a993d6d7091d4bde0ae8d2e8e5b4db4311872d1b654bce13387c2a5e3474c38a52ed88f219fa975c10d31f94ba6bc8934125c71b5427d5217a91a485a8b8d1712a6d4ade14c8d96a56b36dc13783dd087d4a3e0288055041d4a1e018927b8ff656aa93acfd324ea1c5a93cd1d50b820ea293ac349075149c631686012a053c060a781571e0133262c28d17199235da937c59d2ea9479e23d91e6a4cf121c33f52659c82184a92cc62d275135e6b26866b1af1495e30594aca1d74e7c2a890eaa49758dcb729564825b04b4b6a523b8cf6193a912c0db2771485e15d833b0635481e06d80ef0b15108e20c8422a3cf1994246910ea3c35d540ac51db829e600a8e7c6672dc94716a4698eca3871204ac251aba7360c7a8d0c48d233f327ca85517d8dd645f28c1c6eb2305464e70d8f37031a41228c3d8f32ebe1a1a8c1d6810d0146060d9995d036145f61d2917d074545fe334997ea2fb0fa47cc517b81ba03b413b412383ba048a8b9c4070c521c628b8c00b09c145ae1b6916aa2df17fc385516bb28a58da8aec019017d456e2c885cea2af21342a98848a2a7094c1ef86050382642c05f97eea2a316647ab5149af321b1a897c1b1036a012495a512984da5f8a424c5930c022122893d6eb274e61da890c3df2a59447e1b683ed275650a48c4973e8f1b47dc3e1878ca22b164c377510f979a38aa885c40501e14426376839d0b9d4416052832098ef601c63b44778c1a44142db85b508ee5e4a882c60d0b2a2f34bc984890b79440e2ed85d713ed3d0e2bd8f4301e14406a82855b0d2d19461d58650a1ff09ac72e485382f2214a875c61b28b1439e1b8974ea1c70ffc49e46ab856a1aaa86fc55b1c811b6e36d86d901e13fce1fa8ff2a1bb327c327494f87b2253a775c59b1dd5278e90c89e2a1af0be489a50d3869e503a868c5db30a52abe3088aaea1875504a66506b8c12198a833c4f90d85418e1f0905d8172184410550558e52099c83d50518e52538a787c267298e3c3c488504d8da21b4c078503fa90e0bc2808d189075140261f883d72a0a1a5cc1d94289fe70eac46c4fd3ad161c5a784cf0932c93efe303872125e53ede06d91c29f671c1c38b4fb18d9e1c72138c0dd01da09c27d1d48d0d913e760df8db69f2f18cc0784f8d8e4610947994f81823a36ca7bfcf7f1f0214242838eaa9f03447c2868eae9eff3ac4897850b22413dee31486dd0e350396072820c9ef31c6438b86330dae03c27bbd07b2f16110a7b6d71d303248da7b2c37906f60a6409d8f649ed713cccaf4f65a84e4f844394f5f87c202e4b70497f87c225fa7aed90f2e7a1c627acd2f106353d56b8f97d09ea718b43094f4d965650ea7a1c26f0cc53d0633081cf06ea57821a3c10d0181005600a83468e6300543984853802a214a31cc0150c710d0600a83408627005418946a3802a1a8a327c0150c9d093600a824c9e7b0054cc34427802a109a18ec01506392a7600a8a9c9e670054bb64f29802a4992600c0151801133e00a84ce9e2700547bc4f0f802a4faa46cc01511b13c2600a98449e030054c7842fb802a0bea777c015250d1eae00a87aa9dd70054b554ecd802a518a765c01524e13a1600a94389ce70054bd74e6b802a4a3a72fc015317d397600a90d29c830054b4f4e2d802a61ca715c0152a7d1fee00a87fa9c0f0054ab74e05802a430a3aac0150ea937be00a983c9bb700547774dd5802a4d3a6e8c0152fe136fe00a97e09b730054b0e4db7802a5dea6d9c0152ed5363e00a93d09af30054a544ce3802a38b266ec0152e71335e00a90d099ab0054b964ca3802a5b8a64fc0152de115e600a857899370054afe4c79802a58224d4c015135131de00a92ea98eb0054a7b4c6d802a51ba630c0152891311e00a9460987300547654c31802a4f0a5ecc01525c503c600a80f08af700542bd4031802a00c25e6c015233d226e305889a970b619c3224b7d848e1e1a5a4c35932952ce6304895a9657051409f89f692b700544ad4ad18482105a567c82f11d52b361248e4e95770f7c3029420955f005405c94271d8a5b2c937820c946b18b4a824a178b7e5fb24d2c2f31f920d0c38b49978cda5d6a4c5c3df0c2250824bfc0b9064125de92f831e92e7005446c83f90c725deccaa497182624a2a4b1c00d046250f43774961ae1e03249b2495b8c46574c959479387b21e4a494c2e12aae6382490c48d2a3216ea3efc0c329ea0144c6847c5802a24849af8d4a8c4f)))) (q (q (ReplayFast.packedGroup 6 0x248c37c95171082210c40687db0c92562c20b8539020e088c19587530e92561c55b49899136056c5548c5f03564e8462b995b18b5056e0ad889b04a9056e44d815b0f8630d20adc89b1eca313c62f815b2432262462b4f659136317c620815b0ada486462b85d32ce515f62be929c976b0d2438b4af3b112579c9f9814d02aa1fea55bc6f910721dec8648f8b03cd24de54381451769226e0d59283126e0a6ca4b889b156e29c40a28b56956f06aca4b813b299a2bca49bc1ab126e525c09d889b15e62a1c0a28ab69137226c579caf3126e06ac37a88390f7654aa579c93703561bd4a4b813b10721eec3e18af32b723d94844893703561bd441c87bb292e04ec57995b914e14226ade8b569ecb1bd441c87bb035624dca4b813b0f862bccadc8b5d03562f06abd949695e72f045438bbb274250145da4ab7a99a2ed24acc09912ab0254a594937926e25540ad81ab145a525c4ac97fd07b265024acc9590dea210c3ed88390ef606ac9418299292e056c49b8a2d156e0514686921b21120f941a78c8507b20c8c04e80b7278e06e4a978c790dd658aa55bc955156e0f644aa815b126e06ac5168ae115de174c37a88390f4a4a0c14c86f10b4e118434286eb0cd61994579992b076a29c46b5c2a91ab532a609d956c926f255465489371eca1bd441c87bb035656f41bd97fd1ad6341a9c6c72122dd3d964aa8ca9126e1bd441c87bb03560dec57497fd1ad71c849c6493799521bd441c87bb126d32a64aa81ab12b21bd442187db107e1ce441c87bb1ad63d9465495bd1a1a341c90d862d07ca654c38e4ca995de32a45704f6595ae56f46774d6b92b21bd441c87bb03560dec09d928305322554420880d1ad6656c0518d1719ee2ba412385dd2c4935ae2408cc18d0a1ba42dc495992aa2b140d594970276051465d9405196525564aa86f51072210c3dd87db12b23d940d5495992b2226e44d815a92b325646508d1692b3056c90c89591953174c37883b51ad525666838e91190925564aa860b12b2256a4aac15b243232cc66085d30de620fc39c817f03ae25544ab8841101a496c654878387c202e43c1525b8ada58347278dc10dce151c196821724b5506e04c809506414a7e30193dea51b1acca0d5029ae1a1732650d7ab0aa221f202dc07d00b52b362b48c7c94b33f242a287169497036cc644a399c764e941914a2db11261ac23b49fb890e0aaa4f6d5b9167926261f0898893b331d4342498981724a7a30cc5932e0e21320adc15b0c32262452585d314b21ee452949898c321bd441c87bb02b6262449bc9372999262652c85dd14724d2ccad8a52926f55040d5461982b6176c2f08619131232cc5708d0d0482536449b49898c32056c2f093910dea20e43dd949f15dd18660ad85e10bb618644c4932b1a1918662c8860f0b6e00dc0d543b793f6174c4ff415b8de620e43dd83b713b2056ca8a89ec82b70edc51183b702b6272437988390f76186452595bd035518661ec86190de620e43dd86f107760edc51689d902b606ac1bc829910861f6c19a82752051056e51181ab07c221ec3798841101a20e43dd837b02765b1452c815b14a50ede37988390f762b341db81ab252e0dea1dbc6f3159a328441c87bb076e06ac1bc829b28b50ede5668ca10de620e43dd83b714e132865668ca1014a1bcc42187db10721eec0d594d106f629c494a896f0c320cd2650cacd0de620e43dd949f15892b3656686f310721eec0d5928d2a563284a6595b916ad54ae59a95b91719328637988390f7606ac56690c30f852b360d583e119421bcc42187db1082203441c87bb1eca4a34a9596c5159954ae37886f3194220e43dd88430fb60eeca9e90c32a5554f637988390f760dec09d940516b95456adc81aa99432d0c379883f0fda20e43dd81ab251a0dec1bc8cb302760a64307896b2bce11842408ca92a2a3282a9bc243172d54ce332950aaa6319f4762552d90e601b44bf4fc38d663f0aa95c37906f60a6409d860f07c225ac7aa84812ebe557411d8417069e37acbea831aaa2b01d42b484c6aa070c849648322937b26f48ff8a26a053105c1a782c306365f5481454f7abce4fcca79c157029e1feaa71c2a917e1535e7628cd72dbd2b365258cef159a3432a54c09f2951532e4f6928d1769531e2b78baca95315a42894f9792b6038c6a34f4d8c6a3e5a595cb2b1e9a2a429e2d43f18613f7e05680f087ab63241ea4a43a78a3f7a1dbc6f1076e06aca2d8d9729ae5dd414c813b2bce290c04f8d3514a653d41554a4394865dd456b549fa9a206aa8bfc66522fd51d6390984a93534bb44d452118d6658fa2d8c729242104b62d8812ca2531ca4894492987b224a2312c625313951c63019514a6e304649b84e25805a38928b9c72122e54bb633492ec823f023c08f4545878a1512a37c59528e1518ec7d86c4a4d3017c9344e0781aa381a3a1c02d0e8503fe07f9906a8c308bca3a4f0587ca3c12717c0eb1c5d444635891109e271664789433b86766542a2ed6072f512e9ea2c8ba69c5b380c7164dd1a9be37426dcd6071b713f7e7ef8a98a8b7560c5435459adf265f42ee8bb0a2af007405b8057261521264cf8d0682c7212427e80ed02c6455aa2ac6d90c71513e37784530b622492901c8430fb620fc39c83572406596a9e1c02d094e4f0a623c4030802) (q (ReplayFast.packedGroup 6 0x52d2452c2f720ea2292b9ec0eb080e3f4ab7cd6f90d0105ae0b580a2a87f1c84a1f865aae7325849a05737a9be5b821a6c40506995cb697e91f3063d481e903937aa80319b4a008fb0ae2b657c35c570fae3608141e48716ae0f50443bb86c6ae0b468c8c485c8a05340a42e3564796b658345a64b0b94e62d4404f8b0a9bf71d6c6fd82c31c19412613a90b320923acc89e912b2006076c34597dea5030d64b2351d98cda1b3c35491d90d5d0b9e20082e725015be682186b8ade347940e756eb88f24b5ab73d8391f621b3cc6656e3b0725fa47d856db8c0a5b6caa35639b21258e2b70c6d70daa03c2b6dc8b10e1a419ab55c00720f5433ebd5862d219d5a8e7a68ddaad3f0434102431580a20c52b4ec5e12e2933be686856d19dd59ee33686cf2c7e657c8dd86aeace7521c4d256638e460fdcbb84fd1b2523f42b27c5db143d4ec620f8fd29387270c2f093b09fa3166431698650e320d2c36e94530aaa3f42b23c355173958fe36797d5307d572e123856f0bba1922a6ac6cf32be572c8f153dfa9aa1f6c9ef561d86b264b2b0dc4f30c065f2c2fc86e90e1a5582b04c5790a551a7e34f98d093f731d435c473193f61cc2afec2bd24620fa2afac4810d714d8e865909b2e6e0b0c9b19112abd30d646b055df8de620e43d285a7165d574e1ab8afcaba30d54c9f55cb8bca494a7c0c7231f0210fa7bdc72301d603b41fc8f7aab8b3714a3455858c226582438c7210d9e60fc40e887105b65612ad7c66d103a0344caf4d6f9ade1b92ad3d5210a5d08e60788f4d080e08e2a72c48b0d0950fe138943f29c9568e9eb86dcab3b0354041559b8aaa1c5256ac56f0ad22b52ac8c6c90d861b5ca34558ba5d2113c9a055879f0e4b8e97186c8a19f15448674e678daa1b125dacbb719e2027c57148db9cce5fec69742c18582236c5da55858c521022ab2d3672ac9560e8d392450e2d560651d8dc2aaff10247e9557daf821c52ab7c01d00361b5c36a82eb09f61b22ab5c6c50d8e19cc27d55698b3a1704ab2d28b0e31556e0e8822f04621c62aabd30f0061554627a954b8daa1b0aaa2c733009e63ba51fc4e50942162a518ca3f146154fe198832f216d532e27d97eb2995419e7c38099105e419c01855158492545229cd4910a7114a6c6e8528a7bf2e246328ab316fa3222724c62d27be147c3828e49321d54f630093deaa2b09045414cc3998654541248af0aa570f4ca4f9902aa2b28bc6618ac685db03ac176949ea1e709044354f2da1e61694796549f879a08bc1e9531fa8224c7c3614a5b94b6272a991c4d50cc545a68bd916ca2cb4c8c297461b8c3622c22fdc1c70c0a167c27c85fa916f3dbc45b50278ce6409ca4f416b82d654548b484b522c9545625d84b122ed4656c37831a999b465466653878bfe4e1a661c2430482330a52dca5b048e28ba504d7092f7d22deb6d88b71411536634d86c4a9971b5438d54b38daa5a8aa4fc4f10d9118ae27b862aa8b7154c92951c18c66173a024c049238151169c485ca92bf026c04a8f7f12bd4f1e2789340a69b02549e394aa9e8f4d347a353c78136035407198cf0a55476e9699976a1d75c2425590bda3b61722520c7ab0d5d282e50582a9148127064e090bc9c1f43ac70784bf098243ea707ce0f0976382a875d0eb1c214e7e331865d272b046c2a68588a60f57d40168500a53b08c42e64f4f813e0c1a127c24f1af930063338c008007444c80c90e522b23d840018ed49e934acc2a78d469e8f19b47754f0b897e35f24e3c2a9138d3bde6f48d7d0966399c6978f0b03b63bda775d0b11dd600c2725d4110eee4fb2459c8b31e9212cc7a748ad915a36aa723ce4b1c8e3d1a785cf0b09663c32949c66d2a15366e6cd82c31b39248e25e8922a3b703b498a4e438ade15a45a74b6396c6276c2ee89d696c7178c2ef8b6299cb15649294ccd999a15b46724a3783fe41ea518ca310ada28da127c24f058a390a62bcc5723b528fe2b78569147d48c6bea991d2f21486e3e5988917994806306852e9bf337ec2588df8a177634466b9340938327046fe84bf2175270626084bb1bf126fe4df89cb31f227028edd12b2b96386a842c1172eb141ce1a282ea9f0f1b14363809b105d37c69499445087d1f8e3f1957d1be20b1c84247e3a1561f8c839427b9f0e0b1c13d4f879e4a060c7c346578cae4c1a875d81f221942f685e8dfea19303d407e8e78a17b42f425e90c4a17f19f440d5089a11237f425a8dfaa11312e426090be9ecb3d946ff500d9bfe430425b90c498bf17ac377406780ce317a7b2d0bd0966430270cc0db01d609ca70ac3092bd1317e6fe8df9095e37ea033c067097a12dc85c406780ce42fa486c11b2729206e486881b2b02386262bcc571c3212d470b4c5789725712627c4870b09312e08a8088986b387489b84b72259206e40d84af1c292ade19f86dc93133e641d249238966403248fc56908ce04fc263978d0b59247648e97aa91371fec8cf47fdb112121c8ed4731abce6224243860d2e664c2c028873130d602ec06e810f0a0648020f4d0eb24625334ad9939f2e6a186c3fe95df03d118662c98619089e17ea3a9c87312fe0ce4c5e4539a4b221d42778255838a00c2111c89b04aa2624282889b18be056c5548c4103564e8462b860d044617749a58c4a84474e8462b8247123e) (ReplayFast.packedGroup 6 0xff45ef4303a6121b3ccaf83030379151e37888cd0d7201ac03b85470f6a535430991e28f6b151c03588cd24621bc435c8077078a184cb3a45478de2233435c98d100d647ecb1980770e52151c85983772b5d151e03b806b1c350cb61dc975f1bd501ae03584810dea20e43dd832d09025064c688c1e865b1a1437489a0842f1accb2140ff82260c8a038cbf322f23302035c0ff12f201dc038939100d65dec37a88390f760f7437892d7091a46541bd82170276501467b406b92f201ac37a88390fea01dc1ee832d0a8715a4051432d8de2151a07fc6f9107e1fb44bc807707ba1bc496b848d232a5f5423093910b0a01ac07f80a30ade131c46482c9058e41c207fc0ff12f201dc1ee86f125ae12348ca939119fa085e1708c7c81ff028c378807125ae1be441c883f0fda1eec230806b06f215a4c71940e80e34e44035807712f20f7437a88390fea01c4b7186f12eda151a038c32d0dea2104406883f0e721fb49c8806b00ee102c37892d708c201c45498a91111a222456a993924b501c64bc807707ba1bc496b848d232a5f5423093910b0a0cb437a8841101a20fc3f6806b0f6a23ec5fb961524661f3c32484c7042e150c1218071119203fc16490708f6b25e4196806b00ee028c37886f510721fd41ee85670a8f434c191831b013a38ecbea85132b1e41d2196c6f5272225e46048bfd107e1ce4a738be1048b1b34cb981aa80d725e412280a30bba1bd441f873912f20914035834f047a3ff45a3423d8dea20fc0a1c739329501ae37a8841101a20fc39c88390f7601ac9c8858512f2091403b83dd0646027471d87b5168e299c45d856f0dce1b844ce837b028619240818547065a34ac11e92688f6b1bd441c87f50f760dec051813b1c862ab42308512848b4e445b098d121662cca035d39112f20bd403b840b2ac62c6445388ab1622298458986f910822034b12823d048a1be4420880d0ace23243da806a96db65343df4979a72225e45d18b6d069e2eb437a88390f7656e4bb74badadc65db4a074ba3a72225e45d193911aaa25e25b6c97927222db45d18bad2edf5dbcbbdc5dd01455dbea4b813b280a2ee25d6c355053635425d1c58529522e8c051856f1aed2e8e5d18bad0ad235da5b6c5851aaa5b8cbb68d6506aa2db42ee8b74aedb15a4b0a8bfca9530a6c6cb4d558df220fc3f68585014652a40d598d108c25854a0798e31aa952a65ba8c090ad23512556d8d105562d724bcd3910b0a25e405194971c8604ec6bb94050bba2d6a4bccb19162225e43fa94a9155a06aabb2c5850146390c6bd5759aed6172a0b1cea902c552a65898af9162252a453056f3828a55d2b71cc090bba2fdab3ac7232a1a55ba4dfc56b137d386ec6891fb2c66199c1fe8e1b2add284650880a29c9344d46d08a309aeb095c13497369a5b5cdc9f64a119a5a35d425b8d7680ef1bc41118a111c920ed4c6888cd08fe029451c923108f2199c81a848705ea537c9dd99412972518c94082db0062167498796750d721bbccaf81310a3a0c8c1b481172de655742b58a3b00ed59d6b3a96cea9730f641709462a77713ccc6f82df00620c4c90993baa3b318a40784821904252e2724c22331a228448598e490446634446691d90996284433394df2b165b0e16f8c752bd31674b6154598e120c8a8ecc22331a228448598e4928b2088a859c73300a663ba01cc2f5119a634425684d509b20ed49188038a11b58cc8fd8e1b86ee593201cd08d216644d401c8e1aa0cf164c333903330721b3cb1f91d905be419c09a97c6a8b32334378967b0d7128461118a11119a48c4a2c83c5b072166431691d91f620f14b71545984465164508993d119a0d8c91886f1076a1acc36792b32bea653caf48c9cabeb1bc41b183b521fd51665088223119a48c43f4c6672ed61fa29efc3732eb134d6c47811103612846afa8a110dda088cc68866729be34d423f84790916326c1f185f1328213ccb8093de9a6b34d4bb24d538bae028a508d76f04466344bbd8a1108fe11e424582230cce537c3788b3928b232741ab86ef327e167436680312f220ba4b804a11aef65dbc11198d10cce1bc469a931f1422516464e835710fa503caea80a29a6b088cc6894f5119a1bc425684d509b20ed491883631a5335846a98d351ab634a4bb68d68a1ff3584b358b049423088cc68866729be4c7c8fd87b92ade1c84959936d0c4652cc36684030b9a05f487f865b0aba2844370577b84465dc6333950aaedf088c33386f12df2088c46698d10de253d4bb284ad09aa13641da923106c644d470d908d1d6642cc877976d85fa00e2bb2c6f13236088aab7d8d10cce58cc8fd8e3d0dae55bc17590baabeb088c46698d10de257d240bc8172c1a139cbb24f59a91a0acc7ac576b8d3246ec9f657658d9a4fb2badd19531fa036c179552fa02254ba912ce29244a0bcabacc8cd24622e7a452c677114a1feab2ed48d2cb91a0e35c8682aea31ca48b7574f919a634426c83631bd538f6bc893ed05d603bc0de479b9daa38f47b090e52196444c01e82c70f355786ae083ff2e365c3cab495e0aa1f4dec2f996dea5030b7ca3140a7a502029a452c0df0132035407080e32a1e498445257498af214c21a0c7fb0681229604a88a4ae7f5c4419c98c8a87f188c7a4943eaad3587cab483a8a96b026404a80d501c2))) (q (ReplayFast.packedGroup 6 0x576419180530c5f123c9c2845132dd01de4ce98d10cbe00e446686f10d7247ec1d596d508c21c1430986f910ea10c41af93b900ee52c41c894df0b92172c2f2862f180101de41c87a50c2617ac2d383c315ba01dc569487587ba21d24ced8d123f600e41d596d52c66199c4ce89a107be59943858435041e522402980db091e42ec228875c9343267421195d9119a25e4c68803907565d7c378846113421b44aef86670fc60e3cb2649a186da50049d5499d80722334c68865f0de21c14384899d0c0a1b441f693ab03de10fc1a792d3037a4fb4366945f0df12676c6886670c262674b268599072217c4c4585c8933b0db462f93aa92f31bc4c8d4933ac620e8a45dd87d0071197ec68865f0072199c24694df111311ec8cf465f8072537c444865e912b0f741918bf30885222639483f50d2e44048b992b52dc121d61918bf300a621be21f838d2709197e39494df0072197c38483d707ea1a5c880917310de55bc36b8f428cbf197ca6f80390da70fd446c465fa4ae1ca4c6888cd0de21b4c38483d7085a4c8c36898d123f65cd4b89865e8da7634446686f12ea221d436884d528051b4633386b92c6638f436886d3037a0bac36448758072495c315d00927550f1690c961713fd056e242847519c501ae1ed96c4807300e43158b5d078a01ac31596bd02b518ae378806b078a18ac33398d107c24a04a6f88cd2cf62222315c06b0c0a6344466887d0c5618b443a96e726f10f1603583c511761f0c01c8b34878b00e449995f531a223343789231078a225435c4933b1a222ec01c806b08c21bd4499872307be551c37a883f0e720fc49ab86cd2c8d24ce5998077165922ee035860b117652b40ad48bb80d6151e30594df12b50dae1ab98168337199c9ef403980d6066c01c860f0a8e056c1b589331176478c3078979006e4fea4bcc6f510721eecadc8bb90bc217744f1496b8c1e1a14a79896a926700e45e0819a917700e4035854706d6056c307819b23c652a4331c7c317190dae035854702b600e4378836a8a8f00e437888cd31a248c424086b90fd21bc401c88cd31a2120435c90670072634424086f1119a1ae491883c4807300e42a38d07007201ac2a3815b24ae50cc035854702b600e4379883f10821ce440692571a2e008c67b45478072151c03596c91176198a444c8890d7122ee1f0866731a24a0467a94df119a5c04444cc75099657a2331c6f3007201ac2a396c931a2118467a8c8900ee31ea0e0c3e1040a0c2c21f40398a8e01ac302803923c6056a01cc54700d60f84aa386f50cc6210c3ed988303361bc446698d100722224ad6813b038208ec4b788951939070630283e12ece5c6cc5681c5038202ccb7099932db52256265887c91130f84aa398830f6b45444444039b1a201ac2a38cf5119a48c41f095470dea20e43dd860503361bc401c906f237e1ed444a95412ecd2256c4181c1111341bc30283e1111100e633398d100724232444c62b1e2636dc16d831a8f6b10dc21a8dea8cc75b2403545478f6a151c3318c8a8f6b151c650806a8cc7151c03587c324ae056a2a3c6f1119a634491885470cc60ed41b1974f1bd647ecb19804d311e5c8c85d46638a8e01ac0cd861b299e2e2230dc3df0e46551a2a3c6f100d6151cc6884610cce233491894df03364f7c3da86630c3622223dad4cf0de22e9cbdd848508ea3372331c6f329522ee403b8baa8c370f6c30285fb038e59943d48c79124a108c20d84d91bd5151e33388cd24626344a6f860b24ae0ed41b1974f1bd647ecb19804d236638ecc478111006242ec06d866308a21c1c3ae820a865b120410b419b83561bc446698d10a8e066c24086b9065a419cb3d432db1a21204378806b119a48c41b192190659066e3788547076a634423088cd246201ac0cd87b50dea20e43d288950ba63eecba78cf517c1066e03596c90de201ac30583b5119a48c4c6894df2e9e0d8c35c91fb2c660cb46f58261009a46cc71d86632902186cb8d819b2eb122261da88cd24620d8cca7454780d6634423092570a8e1ed440bc72312651ed66028c1300ee1bd22a3c06b24ae634423088cd0de2168c2a38fbb09961bd441c87a51175151e035925707be634423086f30e46551c6038c1b00ef20fc39c88390fea205a035c54700d601dc44487b51a0e601464247b58f6a1bd441c87bb2b7a151c53887b50dea20e43dd95bd00ee222439485472b722a1c1ee916f15d1222637a8841101a20fc39c854700d601dc4448cef190a343439183f1281e1b841eb834f0d9a10fc38d823b29dd22263da86f510721eecade854715ae1ed42a386f510721eecade8841101a20fc39c807715de1fb62e980228f6b06ac2a3d8d1119a151c26584850cce537c03b87b507ba5b0c8ca47b58f6a01ac37a88390f766344466854709961fb4ade887d114d1fb6c6888cd099621f43f647b580d61ed437a88390f4a634446685470996118444490b311762f72444c06b0f6a1bd441c87a50fea634446685470996118444488bb8b4e174c43e8c1a91132dc46098c05152a15b47e047b58dea20e43dd98d100d601dc3da888907ba42ccba88c812b7a2aca444c7b5119a63442a384d500d601dc37a88390f762224a3e95bd114e17fc94d99111375229e54095b914d522263f685ff0c3e4fe23f6cb532b722eba3dac0770f72) (q (ReplayFast.packedGroup 6 0x199416b83df09d20c6c191868529a602cc4448451ac66123c228844d268e3f647e486ae8cbf19948f383f3085d13a6060803305ae00e439183f52202598c82a907b29c21f0c129893b01e10b5e01c80c10cca00cc16b83dd06360c8c34294d300a62224274462f85ba443a274d633091e4894228934685af00e4060866505ae0fd434b84e9088210e4acb86850d3612341d3961f23d616da274c039018219943918033020e560c21782d7075624ec8f381639916058c15542d7807200cc0608665020e0b5c1fa86972a0a1104acb86850d3647ecb25961f1f12322a217c36f2849107677580310dda129c2e743f3a48a1d8417891a7207e0a4caac85c307510b5e01c80330182199408383ab2891041e1b6964d223d03060608817020d074e34186e91e02600a060c03300721bc406083dd06360b5c1ee81d28183041c01c80c1083a0fd422083f2883b0304083803907ea1104cb240c1806600e437883ab0d721c8c1fa86971fa61be436680db06920d1441f80c101120bdc39c907515fe539c580441b87560db41f693ab2cba404430083f38b224fd4c038ea923c1041e378810707e61ae49b743f38de20fcc35c913a87e722ec01981070f8600e437883ab03ae1ae41c092d706821a049fb91872ee645fc81f83970f350d0635c92d700a625b20eac3ed2e21041e01980390de2075408383dd06360b5e35c92d72e8e489212bc3f51fa5041e37880390066075412b86b925ae4fdc16b98a929ea40fc0bb82f7020d0b5e8be868084af22ec01c86f10756057435c91131ec25b641aa976483ab0f5c31581d3864650a416e812f07ae3f2c1f6836d242e54bc1a0805325ad07062ff88fc820f5b647b040fb84da05dc0d840338072537cc688667006611ec8d04077883657641d040338cbe199cc6894df119a00e4378803300ee07049d281d5090a11d40838c9f03a65ca41ef96e50c9e03ec94096d5210a0d943918f6d2d3d074e37881d303ab03ec51d41c180ee00e4a6f872307ea1a5cc0c81c081f7097c12b40778066197c33398d129be233401c86f100ee4e9416b848508ea327c07d86132bb2075207dc07731a21bc401c865f006623349d282d7320203ea16bca3b315208e61d5976880ef197c03b861323c601dc37880390cbe00ccc6888cd0472121423a94df0cce327c16b864f0dde1c8c1fa92e9246a3884ab442d7a8520ba43274239947647ec36893e3039e4eaa03bc0330cbe199cc6894df00721bc411c83dd0646213c5f9805300ee28ec12bc3ab2f8908e637880390cbe00ccc6888cd01f61acc51d963323f662a41d5886e81f7199ca6f86f10d72121403bc47519a900ce03b83dd31a2199c01980fb2d7a1214a6f803908ea327c940864e81f701dc1ee98d100661214a6f803908ea327c333919505be193a03bd8d100661214a6f803908ea327cc80866700ee03ec39183f50ca24ba4377948d2ad10706a7096e0820f537c1f6942905d2056a03bd8d100661214a6f803908ea327c32f8667020e01dc0e0861303ab106c11c4077820e6344019848529be00e423a8c9f0cce01dc0ea841d047324cca8241d58cbe03ec309960a83a7121423a81c1a9be199c66a4107b1a200cc24294df007211d432f8667020e576466a8612820f197c07d8613085e01de07d87df31a200cca6f8039119a136426a811d00ee1c1c1eb86972202556c36b823881f700cca6f866731a211d401c848519a901de41383f5007100ce32f98d10cce537c46680390de258cc8fd8077020e0bd41ee8a390d7216140e081d720de33d40e997290f6a518cbb5830b03aa10dc1299383084a07bc720904d0a6655543618cd700663acc8959135227a4464801913901f60284032833726061d1a0ead1fb07025f14b6a81d505ad074e83783dd31a2537c191940927da413412983f2838300e4466810731a20f7451c807723f6197c33394df315242cc0e0834f06be4ee412b861303a64e0c274458382ee06b2274c6f1036e13a212bc35f277262a417a9729069e161437886b90702095c2c191df101239222c1c6f105ae4e9c274d193137d0b5e2c2955d14621a9c7da4257ae5206dc0d9825709d2413427b86c2838363443918894820f01dcc6891fb2c66199c46680390de2041c35c81c12e524214969836505ae1b440de83ed1afe1a6c9f642d7821a18bc89097252a3e1b220e0c8cd0de201dcc6881c10d461b420e0c10707be00e4466866700ee1bc435c862f22a618140eb98d123f658cca6f840b03825b54b3282d704c607ac82697911c421eda16bc3df31a2083c21c8053240a42ea0e0c8cd0cce18bcbd8886f240a054485d410780ee63448fd96330cbe199c46680390de262a43ef89790b0a0b5c31781c1020d0b5e8fd86670da20db49d586ef0b06073a083c8cd0cce18bcc68840b10de5d7c43a8e1905d65e4474c869b2db24af47988f5b1e363c9c08382d690eb537c1f98439023a4814826979090df2334333862f31a221bc13491bf2ed121bec688439036e481402690ba8c5f0db41f693ab1afe1bbc34d85f30d850706b92983680ef63448fd88cd00721bc41d596d5133a0f7435c80770382576419180b30c5d070667a83dd31a247ec33388cd0e0a1814a31976b10de107c218830b0382075494e923690df0f74c688323016605a44374077807226741ee98d100ee) (ReplayFast.packedGroup 6 0xcc08382d707c200e4a6f8667193e21bcbd1864e80b71a1437586e9296a016c1a087fb235a05c41d4871127cd0d06342866b0dd61ba4c6883e100b61fec0b88757075207e4b88832082b7041c16b83e103a600cc01c86f11cea0ffcae0815b090a016c1de846e85af151c08382d731a21f0c6508c8a85af0b5c2a381070f86322c01c810703a60b5ca4884e885af00e40e9848508ea00cc46684cb1012562ca4682d706c61bc41de974f21fd0b5ea6f8c9f0cce1bbc8de875505ad074e2a38107006600e437881d307c20d04afd896b091a1ae434087fb24321ed21a0c6f125ae041c0e989790a8e00cc01c86f12c66198c1f086b906824dbc96483208cc70f841b683ff2b82114c9c297a5124a02cc7e9832300da5c6a0e9c6f10d72198c4bc8547020e1f0c01c893b03a6123423d8c9f191638943fd91148cc7198c37892d68cc700cc1b186f10d7225e42a381070f8658cc1788c8b0cc60bdca0497aa90eb05e453e4547820e182c2a38f9680b702cc0a8805a90df3d6490b45478a8e041a3f7c36d07fe1c5c93a8fd302e20d143f7484986da0ffc1ec8e2d2a5e59748c843f3809e5d6a083c039020e21bc4138cf7020e00e4437882707e662149ff87050e125cf4c8195c319150fce08380330072209c9c883f3109121be300953d0c5a4964aa9944124b9212605182750b0a0cd42b48d4c904f537cc6887b7a39e160a3dac1790d491d7e2c8824c8d4b0ef4148446f87b20ffc23795c089ab1e942d34107820e00e437884d50d4a1d7c05281771f36184c38587b70f6a209c34286eb0cd6473490b87112c6d209ec418177014a11d42429195193e3f64b1b84050e22482426585cc8f6f05dc8bf88fe8d4b029446694df31a2199c8e788090d491356083803300721bc43db84d5287d1ede05288cd29be634433390b3239e1eda404d1cf0cce537c31685992c9a0dbc63a931f0b8d1edeb9d86a48f6b0ffc8b5479ba63e173a352d28113f5041e35281070ebf06ac3add295292d1a9608380391f361354a1b8f9b05a913563908d470c46514c8de42d59092307c8578d06820f00cc01c86f1119a537cc6886670fbe0b54352827502ba25e408384cb090a11d426a8363077a327c08e86ef0eb6101c1ff96e10d865e443af948d0ad6270c824475b874618940bd96e08d4b199cc6894df119a00e437886a53236132c2428475193e1bbc8de87558e26032436146a5b1a200e44bc848508ea0b5a312c6c301921c7216bd4df193e199c8e7964d2c6e5234ac342d58fbe199cc6888cd00661bc44bc84ad020e13541b182d5077a1ee4ac5948d1a510b56a6f98d112f2121401c8475193e00cc1b188cd09aa199c08387df05aa0b5c1f18625080e4e3439096e10dde258436146258fbe199c4bc8107119a634426a803306c60b54a6f862500710b5e01c83ff05ad18968b987211ef10b5e01c98d112f2233424284d529be11d464f866729be473c312964d0c9e0ba43f740458eb637ec6f64033808a640401940c18dd253ccc01403380720fd416b803301820d743918fd281830b5c06083df06461c8c0b4843e82b70b74671815b0c5f19a434242d780720fd4019803905ae030482a80390066030451a87c3191513a624284750c5d030601c83f501810a463748fdc818301140608481042e22ec019803905221c8c34b91011fa62adc70c843f0e126212148c0450182120410b803907561a1c14884e90d090a46220970b0b6903060229901018200cc01c869722021b741a294292891041e34284d90d01030602280330072640434b872307565a2c07083492f3e0e84873868506de31d203bd2d3156e1a5a038c3ab04da0a42022c0390de201141fa80710ca201dc51d886d0c1e4df49fa814f0b0501de3aa905480e300e4880869707ea011401986f111761e6c0388ab70cca03041af8685277201da060d1010d2e2adc3328723293a041cac1842f23ce1a12038c6f1007201141fa869711761e6c39180c107ba0c8c038843e81831bc401c8033008a0fd434b88bb0f3603041d5981307e61a94b6e479b94760eac0bb8761a46a5b74ba697810b951d562d8939512211a9e2c8847b2eaa160e246847b11350fcec05981302ee5c248bf847b0d09030643680c107e6106e332865f0d090fce2c886b90d0e1a04ba5848d2eaa2292060c36d07ae58d4a99841a808b00cc01c80c10b060f7c39183f50d2e0cfc3aa98352d160d94a4e92cb0d4e0fcc08688d9146a01123aac0390066030434b9505067e160c378876106be4b5cb1987551c5202547a64755a20219449d581bf0eaa1a8a3b0c0390066160c0608697067e1a9c37886512a0a0fd4391968b06ca1994131810d146a258cb7282052daa4b5a353d87d0f85011630783df083e10c4bf7820f029e0112317cc9f1af1160e060803300721a9c332858307ba0d7c1ae868527720c8404c80772c660bcc34b95051cbe0db483c407787ba0c8404c86650d0a40cc23d862f193e38a47ec94870b5e01da2c1c6a70cca030401980390de2041cb95842f293a160c8f392d68b07030435380390066598c3328107293a0d946f7811328920eac2c181b5a61e666207dc665302616442538685091a38aa024c26d02ee03ec02481b48d4f030401982d700711a0e51a952e89d315dcbcf42d78e460fd434b833f2d15030601980390182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4c7184e179afa0a3c25b8de880bf017c0328e169e0315a4a63483d907a3bf6382949a93a3522c18f49cd939a0d5c4e84eb3848e192274dcded1af2507a217c2dd085d38f6ccc81b31c79381e24284751c0e31d210ec02d01725fdc10e4e5f9bda15da726d5a32b250a3e1478fcf051e528477e4e4991b60f0c2588de89c7b46043424577b1a2540a15dd48d057615dc06d91aa879b52347cc83cc96e316d423d9792887b2dc421e4e2d8dd219a443a4e2587ba109469a49a9ae8e00c415089a89c37006c150848b016e63447144875993e21d40184e0782f222b479482ba9bf70a846f7c48d25ad37b6335829f0d0935e637490331799355675490309a6b4d7c8d54ad7a3aa2b5a694c603260133f651d8c1902ba3d6a677d813093e5e4a66ec2252151330633390352775328638f91ae82a7182c0a984870b793276c4f81b2990b53c415a86b309465a949a2885318e909b61b89098809309b4787804898f3181c18e4c5f88c20a64c684aff8b32199c57f41d3a832074c3534c4795e6016a600c5931801305e3668bf70c49301624392d69803546cae34bf78cce55825f9c28523892f0633f868100b2193a5d6c66d1c4253625d3c4790916327a038c3d92b850126024807122512e8e04e9120973f34440a28af496b305145ac4b718ea210ea5a3c0b102391b4e1ee86d2916745942c248ad86e25d4a3d4c8b31159173e0bd822b2e9a173a27ac14f10c9127630781570f52600a239c4f508e61272596c4f12d952c461b686ac96030db456a83d92bc60ffc7e946738ce665fa57fc4f30be12b5ea43919495ab0db41ff86ac8a5318342949200878b0f142f096128ec305dc34b83f50ec12b4e2bc84de88e311c49e384f1061e0b6cb044aaf85be01b2166c1772f8a0b340d841b39a6a06ca556c2dd30292966794849f31fd1d2e1ed86110e9528c616f897e93f74a0c1db49bf8c220f6c4fd870a8e97191c4df874a904338744108eb493f7071cb0d406d8c0a562403649e38afe48aa4dfc1c3029608224d0c4ed0a9e39324ced305246d0bee17d959a92f31c8c1ef83f12d5e578c8a590df0e2d0cb619699908e971d2c36282e90061191e0a88646876f0edc2ed85e1182525ceb4e964f190525b6420880d107e1ce441c87f5279e496a49dc93b19c525aeb8f817d06ea37da3a7d2bf0e9e08224b1d6e130c12586c1c97d50d51257e1ec82e131de02dc05893c7012a326c6dc949f188e5b8427686c692770ba46dc492985d254aa492d4df16711cb639494b30e59126e27998e112521ba424d48fd805a073a411c373104522ee05283e287e70fcca8148b18cda38aa452c70526f921c61b388708e3718541f28fb0855f21042ee82ae8803100438d4895a4062dca038d4432b650126136817700e244bc024929b0e124142444d1032d69208e33a8b9e9013121c90d47b58526296230cc6010c311e36016926e8eaf0f84557475599ea4c92217c671085d1cce339955081af165406b46d18dda1e32352c3dd12e51a7606a92b48d071acc8b8421d8c223d7a069c21d01a5198e3068e068aeb19949cb406d80da22c224dc5750935197e0eb8e9a8a8f1c8ca5944e9aa0a1a5c1fa872330a250a41b693ab05b21984b4598c50d05132e6db831a891f175c9ce446f80ba1c62228c3b904d210fa20dc2e10e6642ccaa28019003a0aac20d86eb2de24fba20dd8e1332a13ea196c2e11252379c4a785551f390ade1aa994a820f0f7c83d94bf087503eec3a952080db025c04d85f880b700cc02d80fb296a1994342803900da40cc444406d80b6199407d86850066640401c8107056e640433286852c6647ec367983732be53f42279409124a02940368323259e06f2036c6cf30ca02942cc862d0e0a0c8c7d885f706d201b4a3042b7814a58cca81805308a2123c8ca831b089a02b41b492df056e1aba181c3e12a8d041e02d866501f61a14c808681007200cc1b683d9270a513c51c805306420c8c16c806d06d20364ae1964d07fe0db4a5891a32e365c3c411869b2ad103ee02d8107065a00e4332882701f6554c181841b272221b2181c05b020e00e433288272aa60c0c64543419036257a181c30300b6041c37c88390f7600e433288272aa60aac09d837b17c90c0e02d81070072199441395531276197a07dc039020e209c1818c8b0072016c08394c101f50c0e02d81072b9200e20e9d4c10b26506460b91e6820f016cc80810700b600cc37883032d66016c3328685020e016c3788033077a0c0c332803908c2074c1b696a707fe1c1c49987188607634418186cf0b0a28ec1b183bd21ad0b5e34e9108820f016cc80810682e30f6cae0415b86b2574a083c05b02b600e408381710f860b567cd8c8a83a71cec642415bb1a2016cc8081070cca58cc367983732be113ca0489252f861c14383820d285e1c7431697ea820f016c332868508c2016c0838039320219940ad91b902e3188c95991bd27ce1a649fb415b8df220e43d282d50b4e59341b68c84820f634402d9901119a00e437896330cca1b3cc1b995f089e5f0c38381070da24814316871c820f0db41ff94012b85016e08382d707c2074c01980390de2056c0b898d10d0a52d443786eb0cd6016c1de86a5074205e4b8887fb01660c820b8c039020e0b5c01981d302b605c4a5a84e9191505c60e9848508ea) (ReplayFast.packedGroup 6 0x5cdc36e406981ca509c1f0905d0252087404b96bf0172075c28282f5026e25fca7c82a1053e419c3fd94d7258e388c22292ed08f25fdc9bd80691cd648dc8e496cb288e1abc3aa952328a2088c0bf8255333a12b435b83b52226066418890c9122e21147554255ad7e04dca7c897f1c460f84072905d012e4b1c150942702520a7ca6b80690ff6419c23c96cb01725fdc73594470d5e4bb42be87f30d7104de072942707c24174094821d012e02e409b906708f25fdcb659521079647d4a1e413781ca509c1f0905d0252087404b96bf10e60954b1387fb0d0a11e401882dd026d0956439833907c2039482e942702520874b5f81c72a1e62f209bd2c7246d03960728137043a0946333930e843b0874333903529be419c5188030843b11e45964137ad92039467a8137043a1d5a0e2d43d2d9d04de1f086110172083407294df0cce18c409b921281cb5afc05c861107c20c4c12880e5201e3b14a6d900308f20974106952d053e419c0e181c504aa4b1407792a329f1097618980e51d8a11e43089003029618c2072c0e504ba0c4c130861130f602e41f097471352052c10681c5038604d409b95852662540a12ed6bf06260984308987b01ca54b405c861107c219f483397412b090396189825d04a209840bf96bf017218441f081d705ea00a497684790cd25fdcb65868523da3b2c2a491c91166267425691a501ca0b64a7c817125aa4b7c1da822304b2066418888451d5a1a2c74741999c3e211475b40e588b647b401680e50332172a189d6c92d7e02e430883e130f65b4430c91a90eae140c30d900f135a5d1c4d48313038a56247ab820d0e2242a413c812b149653e24d6cec52d7e19f4a96461bad7e1844c3d93712b12186a3abd6bf2da21864016801d08f2116cb0c827901d654a43ab4619adbe046430c499dad7e1adc8b695312a5918c6b5f861ba0ce54b212ac99d2fee095230cd6df2d9611fc2c642598c36331464a8fdd15ea18c412c8d11135a186469049ad8c6232541ec938d1a351e4e3908c288c3330ac5cf8d252b7a424c3e0834f0f02664404e90f484b3346c61586310c3633147ee8af5192a26b43008b65280a506412c813b1a4253ec7fb81b90f2618625b2c631192a126c6924631978a3f745b28c2b173e186c6628fdd15ea346c1bd87bb0fa632a411d82470c623482654c61b0f0e33125b2cb65178a3f7457a861b198a32a4955823b048e34843188d1a99532f14615829b0c3633141a98fdd15ea1f4c3d687bb1e9e0dfc6548d00a21f18140e387929fbb349464a8fdd221e34027eecc2b192a33d45e2861b198a3f74690856d222a1efc3eb87870476346cbc4837aa22b1ce48ce4fdd9a363f7464a461b8c36446464a91151a4a447e391846ea2330fc464a51158c362bd45e291151a02027c6158b6516db0d54adc829b16d9445668d8c950e46218a889cd253252346a30dc61b1a35443e4df8d1aa2070a6cb1141a18e4a196caa692d925a206848819109872a1732881c7250cb655340d092d121ff171c2e6859d25f143ae862910d058e38da0d0c7950dfe00b42cd85c90342089c9c5817ca1bf2fbc1ab8b74a1af006cbfa500da112403283bc7fb0cfd22c60f787c2879b42bc67141ef87ae07bcb0541f582ae2f320f7d85103de615431541ef916250a4c2882e9304a4eac0fa870507da0f5c0f794a503f20db41e695e091630f5c1f693ab30a21c1483b836d30fe073c8d18019005a22c40975077a59641da869c6f12dd6016a1e2c6f1078942ee1ef872323510f161e28fbaa1670f6cca083ff2b86570487181c3215e338c17482dd0f8542be24598d12c4d338e3fd962b19c5415682a8267273d42663338cf505c26344a5c98df216542362c895cf2d5a11ec87590a287170aa41c595b8a10b0fc41eb8e7b0e2e452c8388ab701b60d1421f831f20f705a48db506f855241ba83cce23156d41c673d8fd2a0df56e41a997029f7f05042ea957524413ece38f98349cf733d42374d8b85324d4c02d4d8786aa0aa4b8195b88cb3588c3d7920d2b71187eae083ff1f651876ae68f508803005cace42598c0e1c8430f8593283250143188fbf1cf619649c392230c3a4f942278a0304b203c49ad96e1080136166c28d8b0586361a833c2a1053e00c2828c6ef1ca70a247294c038df2300a826c10b27354126393907aa06f5c7c102501189b25d7a7afd91d1ebd402602c80532a050bbe3e182eea007025404d852c908f16fc423432d8e460fc4196846e9ffb4fbc37598e09fbb1c846064fcf89026342213c59108f612342134fcb8936199c1709035278e326c9f791e523461bba7e0cfc10bc2176c5aa4fc193a6174c4eb4f9d81b603642044f91a2fe1a1276fd30f28a13b6e90c956d277139de08a81090a55370e28b870a9b630d541ac89e09b3308a411592d883170644ab9818b1dbd30b66e18edb1b3230b40c78db09b333b6cb308d989cab39dc7c88f931caa05247c74e77831240ec73b9037029240e27cbd44d067a4a920c3c1870fc53e2616d83209ef30d6453d4f6daa064dd418d4f5f9c62626cac94e2381de4b3a542c2a9150936eea268e30938f271c4dc4da39c46368c0c881851b753d66044810102225f6a66ec20f19ba08327a1d52109f53ca697e80ff01110bb617681cf2abd3c9e5e685b89e270cf47184f0f8826)) (q (ReplayFast.packedGroup 6 0x38c41f296cd182504de68686cd0d9e112468540f586ae03d4641840b05ea0d8c6b08d03075e0ffc71890e3148e1b348798adc81eb343c641836d1a1a0ffc1ab86670dde340c60b993e81cb12fc260907f236a420a06fc35706aa2c3a069c3631ac101de304805a80bf1c8c1b28db326e500ee6e48fd5058e3f5a01acab7020d004601a805f1ab60e0403e84ad1c3a01dc0088eb501ca435201ac07d00be041406988ad00a21fec26792390546327c8ea83a50b86138c98684e0802301dc03e8e1d00be53c408280d31ab60e0425682872576381c75a9361224a00d4a1a8e1500761cfc3a090f12266498c3c7832905620ab4008846b0a0a154444081a480ef037c02f807d2dd2034c0828077003600bcba391d5026e4b4c2e1833d26ee046c271407781a6017c45694f1020a01dc1508e2d099d01de02f94f101a6381c9b0807d2dd201dc1b140df80be01f4b7480d3115a21e41d384cf07ea0d8a069c05f1ab60e0403e80970132022c04a809b1d6a387486a9133200a03d419780d301be3e7c8a08219024a1502072d3212869034e0bb807d00be53c410e8d5b013243541978e1d012a3ad407a8097200a026c89994df00c6553406f81a51362171443d913b227e178406940df81c6038406f80d500be53c4072421da9be26aa02fc10500fa12b4142821d0d12128c946838100be0bcc04b8099012a026c75a8e1d21aa44cc896900501ea5f9c29e87e724ee47747198f9f073e446c10d98b085e708743328105050a4a34b7284a318ea1a0a10ec1051286521407082851c0e19fc082894300fa52140708285105a5234a4584ad0dd638b49f8805100aa0a849ff8eb51c3a3ce4a7696d903ae21140c8913a820b646402d88cd2a9a2d9cc80810500fa0cec46682f30b3218b418b8363043a0bdc9294317a0ea5ef418b42f38d9a18b438e868105e619ac7cc907486772334aa699190673016c68e4317a22e38fc164909e85ef1c8c9c9834907ea5a2a179c36306764d5c20f908e820b5534c8c805b05e6233403e9747014a1a1c340848508ea31d43758665242e041417b831b021a2d9c847821d0d9a0d2c1b483bd076a0cf4b1b421da11e433410e833f08664ec217bc30b20ea2d9a082d747014a1a04332921700b623341a683212a060ce45b3908f020a1b3417b872325460ef41da831710910bde38b88a907fe635a082d08f043a10cc454407daa9a0414c8c805b00fa0bce04c8095220a025404c949d05ee23c203ec10500fa0bcc26683e90346565434043e980fa0bcc26b8105119a5534c6980db01ba0ee41de8c850dba1a5a179c1050d0d01f608282f300fa1a1c34084cd30121fea179c1050d0e0bcc08284850d02565c1f48e2d05790d36052832285e74bf4082991900b62334aa694f105e6634c34342f384b2036c06e811502261b7477f82f316a213342a88f7e820b002ca78804b020a0264a6f94bb014a2554144c0e10e4622a4a4941058a0e19ec23a84cd09fa01fc082800b2a9a31d4833828705121b141a583630a6a46f41a68f4c869750e492942898a0e041427e807f18ea0a1c144867b099a002ca7886190c725bf41a580e51cce21f4cc28c8a8c731864082850718ea0a24143998308fe19ec266872310fa1bbcb9c8c8a8c33002c28384fd08fe11d4082906718ea0a24266954d0c325bdc43e985e8c3314d4b1b8713237914d61b18223076a029c87845078a0e012c04c94bb014a255433f86eb30fe524a283c105009641da27ec1050096498406a87fb0cfe0414025926101aa1fec26780dd01b2036ca32800b29e25534266847f090211d463a8289050e5b5427e92fd2c9a4ba436e8d470d2e05b41dc82f309a113f624081050096498406a84752daa31d4143828908fe13343fd84cf01ba036406d946525fa002ca78954d077a593497486dd1a8e0bcc0b684d184b229247458f36820b0414266867b2bd10c96012802b10a50bce0d28d5a83ab431c8c7868b22ed0696bd39140820b002c0ea88ad26c213f411182f300fe05cc016802b004a1d7c2ce94f12a9a4a6428f8d47277e1724bd991ed0c6a3d342688325227644dc89291330a6a141c08281a504ee186479c85a519e104167cf817f020a06c227ec2f300fe05cc01281d50b3a4efc052985d0c710416094904b200a0414a6242f3801607544569361005a00aca78804b2a9a4bf493091f328ca036c06e8115277e029418f991305e613f4af9846da5fa088c20cc2591ab63dfc5a882a918a107562ce802d004a00ac005804b2a9a11b425088e702f2327c76683a9046e075403f910a83ab4d8497e91f3077a00ac0ea8419063e4efa473d54d11ce05cc1dc48e788da12848e5859d004a55342e48635076a0ee49df872307ba36dc03f8db3087d11b602584dd022a49840b9846c90e7256464f47e587925c423c2c35725b5113e22788e723751d5e08192dc8eab12fc05144b18962028a108d313042118c68dd85c68c37156c07845098a121f922bec1df0f0a1cba2a4c3e92c89140e38f959326aa1c5a23cc71f2541116ec94951d0c5a3932222c9bf0f850f2e6f697470d6e58ca1e0cd9904f10e861f08323063602cc557431381660c8a188d6b9081d098605a848b0a5d097638388bb0c5a0f0212acb2b14662b2409e8bf8843b433483c9074833329a458a813d13a504de64f83a081cb) (q (ReplayFast.packedGroup 6 0x1c7caa340f597c20a6455a85ad1926074c0198c732fae1e7c2ec8a1f282a2ccc14d8b8b105a03d43c683af02ee32723cfc1d300662ad40a282990f3e2ad42d68c9303a600cc0a2886116660a6c5c588071e6e1bec052870b0c063222403c1d3006605146398c7d08ce201a430c1d3108b324433381b48f3f1e7c23086868f3f074c40380328b5b074c0199701273a2f82289c29906f1097eafe90c483a7097c49a81d31911097e12f8c930a262f842c88a1f126a2ccc4228815191d144e5f0825f19262cccc118c8f1866361c5c58a2d04be324cc118c7d18e616142b48b331866323c1548f0f1ab90b3e2c8802d0aea05cc3778a092f65097ec74805b05324a0c5f040f5814a319cc118359059e1c7c0348fd1191100e649a86f10dea218441c8c8f0f7656e45c58fc301ea088c3cf803921a6330464440f58de2218464786f510721e943dd95b917163f0c33287f501ea287c12f962d0aa1097e63980332e0256f455a825f2d7e31f42b484670b5a3224289813b174503d664986f510721eecadc8b8b10c2323c49a817f29a20ee455a96bf18fa00e414c82a1053e0df409d814101ea5e0c5e6980318e6161433e97b890c3324c3448c91109358b41c3481598660aa4344817f102a0ee464895fd1ab520560bf8c3305521a244248c33055259fc6398075102a00cc0a085d92b320a644038461105b63446484815acfe05fc416859127fa5d7c40a42db85b6140a42ecb33143e01d450f803317c205046d7815d00aa5144034931c8f3f0a641bc8be0859f31f40198c8f18660aa425684670ad260842c2882910561fd43cf851305960b3c04e829900de3244191807b31a2199c429d31f201920b6225817f2a0e2ccc6398075244e164440ad81d18fa30cc599844b18e624d44228c8f0b0a0aa42b4979d1bf91f9e1de89888d5b07ac9e24639937a2a3a318cdeb16160fa22dec5b50b7a1bb42ca89292f251866b708ace8aa34fcc02d44eb8aae339217bc9f3088a0bdc39186312a1911162228a0505ee141430c86390df2210c3ed89f509d615444e74445acfe0bdcc7489f713ea0bdc4e78359105a27fc4f996790ade195423c89b685ef0bdc502954d05ee28144fc86b1139e28044f98445054a0aa44f883c50cce06aa222c6b70d621ab471886cd25b21854b4689f70ad228044e7871f088a42144ee83550dca20ac418879f102a2034167869309724db46e089fe888b1adc35886ad1c624b644fb89cf13ea0d643f3882b0f3e0b3c42488532dda52341a484452b3e05c4330485386da38c496c968d0d620f141d486670cee171455b93ac90930ecc7878d5a8d5b28044e783f107fe27c41d98f0f1ad50f1638f94ff07fe0db4ab442f7905a0bda1dbc7232a910bde1e283b713f227fc2b6885d0d5a075c37c88c905ee25b2422c6b12bb6199437e867f0e4e123423d8e2b07650f161e286ac89d713ac4e7482d8f7227f23f3c56905ee1b9a3c7d72925dd04ce1fc81328e83473c3338591104e542c2c191ef0b711cfe3339099206a0a7c17093c71c091ab602d88610d5a06ac4fe833b13e51ab64fc89b700b64ebc4ee809f13f227fc2b681ab1a6e27f43338585099221f21e2c3c50c1e62144fb43c5878a20fc39c86ac878b12b437c888927220f12356c9f90ad21b9c17b89f5095a075c42e840b24ae0f144ff896d0df118e6c74888889d701a44ee8355119227dc2b789ff0df220fc39c84eb2cad18664fc86190de620fc39c89cf03560d9431c806913ba595c6a286cd0aba5c9cbc8463993f211fc0d58f7d13f918c630189fc8c3321849a58b39076d15f611d896e8aa320ec4b783e526da290a29fd7d5247a0c6a099d2d10c464db429f8541251604cc01687950b8d15062e697bf0d32246229fc7252d32482c29f453d88ce56ea29ac027002e534c151452987220ee2283c1810af913f652a8d090bb2337a26bd7210d0113360a28f2a88d70db4a97445988b248e49c04459a70246d422c8684888b0afca4694e8886748e495c88de87df0fbc44543fb80d24a84390844487d3306497b439f827e04f45e743178e461b3cb31831710390e1e378869f00b50d96c27805a867b326cb26433b8cce638414f82a130e213e4018432f80d2111492b822306da0fec49e404987560122194d30b01764c4429441f1809e04a40f88158862f60e450b899685ef0d644e742f38dd219ec2dd405fa5a6017a156d0ad0c61087630492888067320c07a83ff00662ec407a836d0d5a34320d2c1a501e908661d686d281eb03d46094137b1e63ca207acd0d01ea04dc393941d01ea04dc5aa8c5504325c5cafe8d5b0762291c6688075043a0ab4158d75f31e66342156cceb19a216142b48dfc843b03d409b8b5518aa0864b8b95fd1ab60ec45238cd100ea199c0198bb1131640d456e815d010e04f46ce421981ea04dc0198bb1043234a46814219843203d486c97d7222201649974219826e575c07a413798aa2d546578359026e304c07a93350532103cbeb87d52e2e1f1c1c3413796aa03d41f2871f026e1c5a07acc131a1e00cc5d88d0d190658b484c4033806603d465781a59a1a07bc64140339826315468680f5195e320c0198d0f1722342c6c38b54806703d465787231906340c60992830532218c01940f596aa0d4c0d2840b01ea0bd41da80d2834b2d5407a8c55026e) (ReplayFast.packedGroup 6 0xe0404b9019012a3b540ee877485630ac407a87b914390ac651180372a9a273c01b86b7056218dc01b86b70a0a1614051856f116e1ac4510886713761c7c37f961d142a0eb450392310552275e4e099672019273e50c99291439219e43389cf123a28724e7d67f006d219ec118037944a532451282f7139e275c43380f5006e286c9d089bb217601a41118aff143900de01b956c90cf219c59c49d785ee28944e9d62d00b5273e4158a1d139e286451a8a150f7203d45a488b6939f2874c948a22939b0f749a949b78cce56ac72549b38bbe17640194199833204fc0a08a6093633dbc4d6cdeb116d060e71b8fb503063d6a4d5c29900b526a69fa87050dfd267636b8e40932f182c8d648b788b61ee44ea445b932e22dcb3f954d0d62267422d89d4933b275c051856f13a61744cac4997916e553438f8ba513a922de45b899716c6028c9ff813b13b6525c17b499793b622dc17b92b713135a6c02d48b793b63f0445b805b0532276c6cb82f6916f276c7e089d313ae0bdc9d089b3217601a41de8363100e43ba213c677084d22b6ac698af2b2504ce0998e6e902b1c8c4564757a9be2052356c2250d590cbe4df832e8d5708543ab432580320c92130c61104c11526c8e85488b2b120474d44738b2a11ca2e7c2290b9d19ce336867281df03b4077469d8e521a72338c6710d5510e621c88b692ff3d04cb646a789021a9a4b6c17f2b012556bab9748927b1bb4ab444d989b228e249ad4cb0a0124a62cd9444923f176448f46a58e461a923f4d96d32e11aa63f486a882cf0e3cb2e40ef81de059a48cd37d147514e630185388d3b036434e46838d06085a48bc6b12c852416393860b20a923c6c4694e10111239e3828f0882675eb49b692b328060ff409948dfa4823812464d3f50e0a1bf2247c48f0065091621084131bb237fc0c781891b3a4afc6da42198432237c611421980ce091448288e7184e08644738c272cfe239c61382450356019c34495fd16322f4c1548d5b0762232417b8b1917fa01d40d5866700ce30242c2976d218a37f4b3c9033010d239e473883f0de9239e07a88df18461c0c5e9880b0356019ccb986cd2d1e2c6246fc1ab00ce0d9c07a48c99a52306a456c3f11cf5091607a82451846019c1b381aa85b71b3cc1c836705b521e60d5824510f2308a43dd86b090e35e43e5424581ea019c43d8689115a3024bb68245184e1d045e981ab32e61b34c938b18915b019c482873f035521eeb3f8c2701ea09165f7806716320d64122993e906f1b34cb947418e3e2c02381c06703562b5407a40678356199c0338bfd10f659fc613406780ce1c0c86f88c9184621ec613871f2d322f4c58c83631e1e0aa46ac4703895a019c3a096790e051d06033887b184e06ac48288bd2dca1d042c195ce8e070bdc25690df035600cc381846131a22c641b198f300ea3842381c87b184e1c7c5f78b7509aa20a460d88372cb5019e58c806717fa21ecab38c2680cf2dd41aa88c9184606ac43d8c27095a019c46698d1263e1c0c1d683b117a648c417b975f055201d46fa8dff23b64222381c1ab00ce23344648703246247141b7950507ea24ca381cd5b119221ec6138c230552489c5e94067895a232461181ab10f6309c91c8e4b17e6237c8ed92fb00ce356c1548bd3217e1c0a033c4ad11be4bec8ed88c9035648e47258c2310f6309c1d683b117a60bdc15488ad0cfa019a46fc4ad16ea0d544648c2310f6309c46f83ad07622f4c17b98f3055201d46fa48df91922dd41aa8c2310f6309c91390a117a5232643d9823184d22b62568075230e380243dc1ab10f62a645ba86f510721eb460d99291812016c04f82992c0a0c1a454c3b51ad5222637a8839107e1eb439c868da3321a34b2d487b8356199c60d80f5137e016c4828c1b01ea18142fd81c707b658e48fc99092aad21e67b58c1a862f1b3c77a831690c711d4a7546db87be1c8ca70843f04561b6a430c667003a123481992e931a251a4ac880ef09f52176a3893ba90b361d4c7548458cc261a2416d09907b24d4c416848d232a0b64454482d87b2603c6f69217269e0fb4235481586764262403cdb113991e7e97689a88e030d5414d92732b7113c6b3f8ce081eb03d401c967f192500e60e9803917c113360a2803283a7074c649967f01e9074e0e98be1099a00cca3e8a1f1f363222266c13b280a32220e9d49717c103d60e980f5099a324cb808d9717c100e601c8b32899b03d40e9803318e62ccc2668b8b06aa13c450f807505a21e743dd965317c113c6c118c8f099a2e2c599835501ea50541b188071ac11336c1184cd18ce50542668c6717c2323c5998935143e086440a44cd966603d46398359099a287c03a82d10f461e8441987d715a22ad4034982118f9133659983590816323c07a81d3006631cc40384cd20fa6674845856918fa01a455a8be1028a211478c44cd81ea2ccc6478359100e1c0420581d3006624d433e867917c232445f98d5b055230cc873906709e21614cce8069156a216426644f198e61e7c876901d0ad24b9c63e84f11ced1e7e97d8309103650449a0470196660d6464780f50f3e1c04403c3af17c230cc8cb83788f3f2ccc1ac840b01ea074c6398a1f230e01d47098df3333a21745668e3881eb2f8407a8b3305320a6c5c5806907c2016c6498c890b5b)))) (q (q (ReplayFast.packedGroup 6 0x8c444581cf023607042c6458991b63c2c1e144f1a44e52641d88313138e0ac41eb80a3270212acb848a0901da1724cbc91a307a60f3c20f874d1c1e4aec1638d7c8983391c2958a0a897304341e78de714120c2c9d443138e4e659a021c0bf29320ec40218313236a113425c882f1f8d12e6a4c83b12ebe36747928f23079713040514313a9320ec4baf9227060636747928f21050712e40514043817e52641d882830086133405143038eea0572021d88d2a4e541cc798c4b1e3a34bc02182fd1e290a0e14182bd8112021c06e98a68507028c4e093811d523c7c6ce84bf1e49099e33b86ee84673c8c79284bb1e3d02fe08780be834b26cc051418b80ea028a0c3c7e3031e1d320b6c1312161057e0c587e2826f4b2c1f740bf817e559c9139499076242344c5815f030e05b4ab3922729320ec48468187131616140af83df157629440d28cd319da15b403a85df1c6e1c0409b8bb2834b52641d885d50282069466580750ade0a0a0d2c5d529320ec42b6828300ea336a0c3d567026505b6a4c83b119f613c42c28a57034a15a403a814113660a0a0afd499021e489c1d8872707be507417b8bff00ea423460a85d92352302c2b48467098e13543f5410f8e4e364a05fd5670e621a24a4c83b1244e4234119810f0536057c4c580bf2552428c2c49709262a172205fc72707be551c31092270d125e7405f816d22fe172c2e486ef2e12113491c987531a21f0a0b6d4990e4e0ec4913971f040a4bf40c3816d20924a2c9df874d0d5a063c3f1416da596043448e40bfa932489c344979d07621c9c84684210862094c13188f1030e05b40be896b003247ec9df80bf31a21d343f1903f032236220b6c26304a65264210922722fe172c2e486ef26ae5c24b9b87c330e9057e39895670466043c913868929320ec4393908d07be1ba42ce859923520c4c1e5816d084210c413392f311e2057c18182bd128658cc3424303830e0d54073415f8d123b7c0af968300360af41788949030d05b634494990e4e0f7c8d486ed0dd2489c1d8908d0606489c39394990d121b442cd858907960c4c1ef91a90b3216741d8862102d91b4620996aa82db05b497e8c2d030d18861ef96d28b131c9c07692cb09564ed21e5c59d29320ec439392270b8605f496593b48627526434487270dfa0f7c8d485990b3a1bb4374922707624234afe9257136e0c0c1e58313010e4e140c398d1185a4b3421943cb87be1c9c8d485990b361ba4a4c922704a6098c87f97c12e6e1b0a189c3130d0a4044bae86d1030d0c4e0258051030e40dc61643039dbe513c3424233a9320ec41ef82330862107c9bf899d04660d74a4c841f0e4e1a247e942338d1252640349227076242341e583df29a60914119866719ea1bbcc3a83771c9604c4bd942458b3616748338313006108cea4c86890e4e1bf418191ad244e0ec4846806907960af41ef81370fe6061c12285c90b12094c11990488b134c540be81310dde19e419187e30e9a07fc0c7901a848b52641ef94d30d121c9c8d680690762489c84683cb0c6642144d296b7301a36cc51b41878b0a061c1548a0e830f028c34489d6821f489c344949907621c9c37e908d07be028c08789e713be0aa409989eb0ade10548d489e50b0a4314b5d96330579043e05192270d1252641d887270dfa423403a810f16fe0aa40c381332929061e913949907621c9c84683df23522ea42b481870b0a431471b841311e1061e39386fd29320ec4913860b1eb20914482410f80ea489ca4c83b10e4e1bf484683df0bb205048d489bb0c16099c48885b10c423d64482939f0e9e162408797430826061a4ddc5851e020a0a021cf231a5e3c840218f1e935b581ca49499d8e4e60649ab968d13392476b8f931502fa4574102482f824e65fc98747318d1216e4393949907620f7c913873080bf107c02f80db1fa51cc613282190d1259fc8d4908d123a1614b3c9615218a0aa45e846d1ae3e30b22dcd2271e1d165e8ba918d0d1643122c0cdc72cad13367b28df9097e12e485c4329899a2bb2176cc391e65054e1de8da11359035e516815301ad09ae13585812fc5035e30680d70e62121c0aa9419065109ee81885b90dda165cb98906705da1b44143949e81cf039cab88e1081cf039c13d419382020464616418b8e9a062c417818503251d363a68d9b05920b1c78a48678076373c1618dca905f062cab8433f867e3c4a3f8cf850d163eaa3d3c56d06b22d24124883310621f6c4068b8511951e5e3d188328eeb16448514769af6600c239bce55207a3e540c08f308e6b594458346ada04a375c0c88f02875b514cc5a4397872e26d44f0824713d50e5ea8a953714f50cc6808950727f90a0e71b95071eb50a060a090da84e30d4c03a824905a21cdc95541eb83864f1c950882f1b721c3c36241dda4fa0dea092c6ad03d609c2091d13b0702025c04c80952032439476a81251f7a0e548ac81dd02463d820eed13b024a3ef41c8809921ca0e5c1ca953f02ee025476a8025070207749b594510c1e1644a85867b0b690776865909b26c61e5c1404125812a3b5404c90e5012e4064012913b070238cc09287630f4e1dcc0ee8f6105060e4c8ac935106620a040eb81db213647448344283812e406471987690e6a1d8c3d3809921ca009c86587f126c6207c17a828283bb) (q (ReplayFast.packedGroup 6 0x10c09d85b9007663cc33e93fd1492095403182a9138213342a59381214a421491c4063b0c60e7c5518141151500ee393949900c600ec05280bb083e04341ae80e531a23f4a072d997284102ee031813b0e4e1bf4a4c83b1244e02ec07293f527fa665c06c817d02bf04c40c440e5817616e4a4c83b100c64bf43f1803b244e292412a80e530c617641cf8aa281cb059439386fd29320ec497e80a5244e0aa4072843f07ca4a2c1c2859d02621f24377880b0d2219dc24884cc81cb029408592f92f2e006410e80bc817752641d8813b00be2924913806325fa16e40af82f7141a0aa412a917f0d0a148c4299296807752641d8806325fa16e409d922701761f8c0c38a492db200ec0af82f71b0e283201dc0e50076406a0c3d3fd2ada53d201dca4900765b62072d47700324be201dd71f02ca063c17b829b007607641c589b8817752641d89227021a02ec15380191f224b2c0be4063827652641d8806308626234072822700be30b40c382d30562526420f842b07a2660c09a97bf0462147c0e7422781ca5264031841f08560ec4913971f044e0f441e786ed02625ac40e0946a844f526403183b1244e039407394990762623409d87270dfa489c96592d302fa00b42ce81890956095437786772bb2243c08d98ce81cb5264031841f085616e439383b1244e4414072822704ce093c00c956484cf526439383b1244e00acab2424fa932489c20f842b135a38a42bb8667263e5b5caf48030844f5c7c16e83cf0dda1bac09896b10d0a12e483640e5a9321c9c1ae841f20e252641d8813b00be44141ae835f083e10ac4d680e5044e0a4c9b49296844f52648bf8685244e107c21589ad1c524c7cb6b876881cb489c00d80191c520ddc4db8f4d0b99018e1a685b9027652641d8806305a6039402f818702be0224043968701b6006c1db82ea830f5b6417b829b0cb10396031872729320ec491380e5030e4be4945888a830f489c39394990762018c07283d72e3e02640158019005a04c4aaf86671c09039607395650056167417886670ddd018e2dc94990762489c031971f01ca061a0c4c59d04ce4ff20c3d71f02760ac40c38019010e1f8c0c888671b1229e46c24187a5f205f406c8089030e406a073c6ed026261d425296b081cb0f5c1e9897107a1018e09d94990762017cb6c8e991ca209540c282f705360ac403186ed2f7e172cb84801d010e36241aa80e480c7526439383d72a4a0fbc1e9892932fe1bbc2cc91a280bf16449fe85cb21221722021d2271e1e1c9c37e80bf29320ec4913804300c60c0c0c4805f01ce093cb5882270b95093e028927f244e52641d883030e4e1bf42ce867d04e60f74c6e824e84e7489ca4c83b10e4e508413992f9251610fa139d22729320ec418185cd0c96093e3d480a281cf017c913949907620c0c0c4874d01ce5ac4374874d293210ac393810d0e16665c34240e7821a025400c859d0176171c1ae8f4c80bf489ca4c83b1060606240738273083e10c4215872700be0d7419082bd3032093a15ec02b2f6604c4af4971f0cce632202fd22729320ec4181818901ce09cc215841f135a10c439392cb049e57a4333805e849f5ac40be8599234630b412789c684e7489ca4c842b083e26b421883b106064f4439386fd0cfa19e4af496b120ce1664965817d23460c4a073d22729320ec418181890e4e1bf43a680e7057a10b42e685c70dda09ca216d4990e4e1bf491383b1060619f421693bf2d624d9c3308312885b1c9c37e867929320ec491393d1014a534c18cd5e920cd0af6a4c83b1244e0af487f4313985a028c2c489c6857b10b48db42738e4e1bf4913949907624cec2ce956481cf0c0c3a680d901ce05f42ce822681cf03643a68d2f0b9616648d1867d01ce028c13989c681cf039c0c982c71b4a369c6d681491b5509ce3d481191ded0626c46975f2a4e022404398f31896036408880192d6205f42cc91a30312028c72489c683131cdc16181379e063c6c0c48edc80c702fca4c83b1244e030c15e806281873aa40ae84ab2e12164485e4063817e0c4ca4c922727fa018c2e185c5026e0294061922729321c9c37e81370762070425c971f282217f4139802b005a04c437786790aee1d3420f945c84e752641d88727244e05f497c80ed053a1c2c295865b0c2504de1d8872704e605f497c80ed095604dc8524273805a4efc25592d30e99070606c80dd25ea05f2061d22729320ec425c85c30626504439386fd03820c6405d80c331ba04349de82728973006400e84a5adea05f218cd22729320ec40e085c30b8a1c9c37e80a504e6107c96c42738e9a10fc945822782624cea0e0c431044e4be4085874d04e600649df80bd01f31824a844063817e0c4c9fe804300c61c9ca4c9227038230b421084311b461d34073832b058e36b46ca8383043e03e40289477209a0c6469486091366312207cd4111b52369469780f90082142c2529239270214ac6d584bb1889129617a884b314614cc6d581190539070605f83132822010ca4c83b1244e0bdc4e381c108621d3414c837f0f821e0425284c12702152c08c829d2471129611d9422838352641d882f7244e02fc02189c70626504415884f1005a166c25293890b920dec3e08781038202749a483b707ae107c25c41c1a44e52641d889c701461c9c2608589078e) (ReplayFast.packedGroup 6 0x8740c8821b253203c403f8225835e08ec5ef87bd18c9086e082807903060644333821d29d61014a4291cf02be101c1ff83f52cfe0ef410d88bb1172089438987112f221c2cbf4861308e2419a0c8c667043a101c20283ff07364d0c32785c300962b4c0c8422587ea5efc3f3421b830601e4203840507fe086c02881910af2264210dc0790306473c94380310dda0e6c10d4191803a0a8417592e8830759fc0af807907ea0ffc0c18191191608762cc862d2686172210dc49f0b9507b61ff8c8a830701e41ff82d48297057c03c8407080a0ffc1fa810500aa3bbc0c1817727ce604428f8f4d093e01fc64f8a9d0dde052c33c84e50af21c4445d83608307057c03c83f52cfe0644b72945082bf01e41fa967f020a4ffcae7859100aa47540af8cef23de54a40bc87e680f3041403c86e90dd61994334866703064df49ff8705153a05e493a4183830601e433c86670cca1bac082967f03221c8ca8292750b8a01f427041918cce0a640c881ab03da1f0c13a815d0eb6306419a8d3883db325c4b98d968323199433582a1077a38b20c1c0790cce199433586eb02ee58dc28f948d2dda187c6454079820a060c00d82a1009601549fe80790e461a5ca828a3504721854366967f0532057cb76893d0dde0db464681890df220e442087bb101a0de417b82190c8608ec8c9839118590626bdd95d11f8101e602a93fd0542006cb7282992cfe12b40af807903220ef40f6836d12e606220f6d72f12665bb438e4191895a59fcb7282a100aa4ff40af807900963e6c0bb81af03da06420ffc6f9107221043dd880d06f2190c10c41edae8a08940f6916a8323012c02a8177035e3e6c0af829903220ea41b681d9a5062f7a0c8c01b290a5bb40ec8fb680f30d8c02a804b00a2006c05381911f3605dc0d780792c6e5214a4696ed01d63edc00781d98e2e067e3828707321101e60bb817f07021bb41b693e71dc6321c0cf8e111d4e3e5403c8ffa833f076479685a5033d07666978ee11de6367c03cd2ff00f1067e7fa8e0b1d3e3e3c10d924d00f106461de90ef21d23cac70485a5032229320c4c6ed0df220e441f87bb0e72062431681c106f21c749f482190d9a1b8cb0680df16dd06261b6837917bd060eb3f81832b5606244319485073a0e3c52c4189acfe060c082849f08be166ca36802f29e206240cf85c683830de40d5419fa9e25b94082849f08be48e426780a50b3651b4ad5836d2cfe18543168ee330221d0c1de93fd033e1c14386967d04ea13440ec92fd09b65cb4c5c856b0382270c17c859683b3137c2ae94170ad607044e1919323fa27120e0cc1930823cda0cfc7170e162204b9684df282e39acc0641898d2e22041518187a202541439183dd1b6e0c7c7f9843f021641ea0c1d6e5193e00c437782852e5e0ea42e09504820b59fc23a8485193e0624082867b2496060a082c48508ea04143358cd5030d04162428475193e04143274187acfe11fc0c481870671064e55687c2830f121423a8c9f08fe59fc3338cd50dde193c9748625051a1b3cb979637030d06262428475193e59fc23f83ff03123354327819f25d20a1c0c9419f87fe0624242847519aa322a0c9c05b1919062633d81058cee04120c3c7230d2e440449a893d06923e8c36e4183890a11d464f867d0cf62f04377828500220ef439183f51279057e25186830d6646941928475090a19c403e91d718ea250406a858a8293016402584de826f151c6ed834b0dae3d32099cd093262321a087c1ff1df90396115861a80df269418f406381b64b0a021c5df026d00eea4c83b1007622dc39392270dfa010c031810f01ca55b40cc86b7014601bc534837b0f8220340998033136604de2b793e081cb0574181859126961f2c24480e50185043e09b86370e4e1bf4a4c83b1116e489c35b86b1014616142ef856f0292030c9fe9967021d030e0618302829322dc0ae81991eb504de39386fd0d6e04cc39386fd00de00cc5d28b5a82034db4a0183f907ee15ea037d4990b460ec40ae88b702821c9c37e86b7014617646a140638076018c3108abb16b5018eab3863729320ec401d88b70146177c4c585851c8635da021c03b00862aec58b40438e4e1bf435b94990e4e1bf41d8922700860c0c061869502922c5a021d4990146018c53087270dfa0ec445b922700de010c0808b15033217646d68f5b0c3a62bc7b1813729321c9c2b786df04323cc4218906a826f028c2b48b128203028cab694cd162608642b382430bbe060c832815f25f1010e03785232932028c53087270dfa0ec445b92270202010c0878b150bb20f0c8e390fe821f1644b58815f0b95040635891b480df526405180630e4e1bf41d888b7244e4ff458a81990bb236b47a584bd09663d6c7a886b10a96116414e81c10325018e39386fd29320ec4913806f29320ec439386fd0202404497e8a61244e22dc269804306064ff40cc8d2f00c6067c2e58599162d01be080901125fa01bc53088b7014662340449507010e63cc198968701b6036400d8019162a066415c817d0bb2247c697813704663cc413f803e8077043c01d4149a61e280a072c6952fe502fe33693c30b2255b4949860d300e435c9878c9b06ed00eeab3803a81774e4c8cd86c480c737a41e188db02920a3a021d71f3286173201dc0bf29320ec439392270dfa))) (q (ReplayFast.packedGroup 6 0x1ce03f80810b95016624095b32696127c9fe8f3d08e64df40a68591328e004426f820328fe6644c3a8864809305cc8c4803119ae0122014c6750051013604b809b00933ff4a49402985be03fa00bc60d22ad0046014950b002e013400880a5283601640bc858300910166014950b002e45fa024c04925ad01360bb917e802300a4a85867b002e004433485912962012402680a5077a01cc02c85bb05561c14071906701c24ec4a6940e3825e1fa413640738cf6183c060807329a5016600880170052542c9b5917e802f1644240941f00f10046014950b0cd61644a588049009a029400b934b27fe1204a0f80e92b9e29f49168011308e05e48f481590cf20aec02783f30d46085a00bc0292a1619a43358591296201240528a7d245a05e402c86070c1a005c6fd8874802f005c06a80e30802506c61285870cf60d0202cc0290b2252c453e81792a16029402c85bb05e6506c2c14059814a00a42c894b12a1619ac33480491bf6016443a950912b101660148591296229f40bc950b0cd648b43348049014a37ec8f1821c8093012401480a50b22542ca58867b28361a9a029c71f0e150126014804d014a16449be95cf0f964ff4a0c87050dfe1bf4b4c950b21ae19e46aa83f3014a52c4223921732fe4afc23540298dd60dc4024903300524df4ae7870527fa5a640ac4029820a1bac024867f0d0a0a6481980592b660dc41b7836d009a029401480870b0a1ae409283bd12b2226c253815b1036058c30082ab123204ec31697c700a607c43668fc9063e0d3c371882910561eec3ff837d1805049640b812482c759a427f855500a50496024802900b20db402681628053041437580490cfe40cc0149813014a1ae42538c9f01aa25641d582cc820b1bac819804906e20dbc9ff95cf02b20494677405980920dc41b7836d009a041402c417b83b62bda082c60d2eae026423b95e50062056422a96ca80b3604c024802906e20dbc1b686eb009a1644306975701325794018815908be418c277822680930dc402480950b05012602c802906e20dbc1b6804d014a16440828ee5299a07a47d7815918f2035407080491dd9049607080d5009a02942c881770c2e534c1b4872304ad04161b8836f06da013405285830902540ca6094d30cfa048c4ac9227020a5d843b0410590da266a02cc36f06da013402c402986de0db4026802900b3016404cc0a50b2202dc2b180552a05016600e8017014a1644c03860f20121d7c9fe91ef07e500a69c8802880a70dbc1b88031094e19bc16b8a408053016402980a500524d4c1b6804d306a09d47db917b30165bbc6368d3480b3014c052802926a60dc41b686eb009a60d42c18685209a01641d584311c32041202cc6d300a753041b68930805302942c880292b661ca432985c7089a21ca014c0a50052327ca69843700b100a638291e30e0a0dbc014831d00a60dc41b686eb009a029413a8099044a07ec09280eb02f608ac11496ef074e10744e842258e0a0dbc014831d04ea014c1b6804d014a1644a3784570466173c1f3812584f242a406d810481331c141b78029063a09d41b6804d014a164404c405386e20dbc052843500b2014c0184099aa061d4c8bc812508ae08ca02cd5fb294d014e01483710b062292026c5912ee20dbc1b8804d00a6016404d8cd700621154c09952880b35dc4375836f06e2013402980a50b221b0c3648099006201642d9844d0e161c342e3405980a65dc41b783710dd61b2404c803108be59b4253805911ce5a64b17405980a65dc41b8804d0b2254a2029c04d2ee21baca8c404da80a0134bb8836d044a1bac2c8856323761b0c9fe8059315e016c4648c8c809b0894026805927f90136112804d00a64ff207fd2e30d8901362c882250ac65dc402d940501fe02947c4832327fa005c2c88483009a337c2e385cb02f60e445ec8c56846759f490f95ee844f0dc41b68ee3243e48da07fc5912df626a2041d52701fe020a112d4df2ee20dbc3db8f26843b00c4b018158843708642228a4304862a3a10bc05b04ea0ef40e68d5b2082407c6ee90451cf20b142858b5083db306478341cd9986296a0c1cba72475057e31691271189056e334845e82975c74bd581cc820b5bbc18f4079801e5244c3c8930801f003c51a810500f263441fa82170e463f4c6e294291915003e0828079042e6344b3f814b077a056c0af818306da1f0cabb8d7f07461c2412e948d318605e40bd800e8307041403c8685020a01e4c688217029659fc1de815b0cd65e7cb76871d0c5a322a0afc0a50d0a21bcbcf415b8296041403c98d12cfe0ffc0ad8ded2e22057a0adc3bd06c631a40ad8d6082bf02947b6414b820a01e410b814b03061c1c8b5815e8307041403c821702963e6cc6898190fde057e08280791f366344645414b820a01e47cd98d103d901e603c83ff029600ac00d828b005e3354b8e83f5020a37b48ea815f080e10140c181772516170ca28821b04ea2acc2b592fd31ba137a10dc21b09be4bf49488204843715e4b38940b0409060e0a5807907fe041400d828b005e33541438407080a4a64078818313c606469748c8a830701e41fa814b2cfe0dbc14283a5077a1014203929901e201fc1ff801b051600bc66a91d502be0f9414c999b0449052e03c83f5080e10141ff83e5053204140a581830cce) (q (ReplayFast.packedGroup 6 0x30c9d9812b00be02fc8dd40c3b0721b3cc19405f806205ec3af404f814a041402494d3002204bc42c85912a7a017c0b9804f03d25e4a02fc12f020a0044026805e809300440978105009a05b4024805f8186017c33380e72a1501262c880a5020a05e4097816d2a7a07a40b1801110b20134027882f009107a68ea86752501012642c8377009219cc377404f82c60044082812f009a02942c8933715ae537c027416d82f2058c0a68011020a04bc42c807b2722013405286cf30721b2c9d9866d33260c24018816d261e020c0bdc477089e57a2041c3bb04ea020caae82b082f3058c008812f020a053442c807b2722013405286672a1605cc36798390d96664c184830b00621d7c041816d026a4c3c1dd82752aba57942b5805b139505ce008804d020a04bc42c86672a16058c05285912b524ff456b882f06ed058e0828011025e006c00c83772ee10536082812f014a1c8c9a9980f10c20044082812f10b20294391980f26a64ba40a68105014a537c3919353301e01642a384fb00624fb42c887130d7a04c4be6414d820a0294a6f81370e46151c03d8011303236dc22888d8825f041417083672722013400880a50b2204bc30693533252257c9e391d52a2636e4b8394ab08ee328c388814d22b504be0828cf5025d0536170918927de0f441ba840302f904be2c881050836475409786012f8e31dc92c412f820a0b842c881290e0a562c2da412985c252cc237956b08061c4cb8282ad1ff901ee08280a50e3e01ec9a994b3306a603c09482e108de1c4cab54129814a041438f9353301e0164008803b05b601344ac88bd10c2013e167804e820b00440528591002e00ec38f935300f618d409281050c1e029438f96731b2655fc06d91ab25be36ea082c0172a9a00ec0528959084e04149fe4125814a1c2a082c011002e4b4405481a9009a4e4405280170e3e4d4caa68ba50b0a028caea8cc91ae212fc69540a9807622f203dd54d25a2164445692d90b924afc9fe4017809a0044052801704461c8c9a980a900f618b48a5887680f7005c0088223014a01eca4983f12c0d01ee0088591014a005c111872326a602a403d930700b64e4402682a1010e0ee435188d92ce60fe4712858508860d7cc368db7069651542ac86b9225a44dc8998c350a123ad203dc0b700f502a6008801704461c8cc1a40178022164400b92191a3a433c748889d0ea6475429c4017802e530468e4017802e325c054847732b6347205bc0a50e46452c1f8862d0c6a18ccb038e2f1b6e3d3413483b681531644acf407b809a00442c887232ce6478c03d9105301a47540548155029a524c02740a9a5f616448ea93fd0cf6542c1bb8e53004a3e340d7407b814a1c8c9a9807b06be4bac76d93fc80f702943919353109e025400885911a6a46ac18d80a923aa013c0b9814d035d013e018837724f5005e9c8804d014a005c39193530b0a004405280170e464d4c02680b700f64e4402783b9199a3cd457b812f14b9013e00d80a500ae01540278576816f005c008934e80f700441dc807a813336e447e83d080f7029400b872326a64e4402685910d4659cc43b955b00f633342c2844330da4004082817b1d6101ee05297b70ea234d200bd391009a00441dd8275039a041400883bb272209d40e6801700f602640ac956c813304a4ab6407ba72201342c8801b00320074082860d0912026405b85312a26198c4594017a722073413a801107765f1c03d8017024904be09e8be6802f4e4402680170209049603d9391039a09d400883bb009a16442b1810480f74e44008804d039a09d41dd807b19ce021caa18b66820b1614666904681c3088c68e409ba9263d32040d2c106450136240804c80e7009c012821c809b02049fe807300aa5064ae7804d269600442c88ea92a52049c04d80e101c746ecb8c40e1a7fa573c8f780e109ca19e4a8540e1a876250c9fe937d0e0a515c1dd95cf23de4d2cbb8846c8137573c026807327fa164402a9529024e0204008937d0e0a515c1dd95b304ea026c03d8f6f022a4c6a04dd3fd2b9e013403991ef2ee1020601d80812b9e01349fe807323de4df438280110b2202941dc8efd256220f408c933b09c902069fe80732b9e01348f785912b664d2c8f9808106be4cec04d4081ab9e4ff4a0c804d00e60c248f9805526fa1c1400885912b664d2c13a945707763aa4a94990d024e3dbc9a0807b84462972039d37d0e0a0134008807b28ae0044026943b26964ff4ae7807325d644148cd95b300f6506475480e123765f0427d808132190386975805b01c6085c08d924680f701ccae7934b26fa1c14008804d28764ff4052803b06be63f403d409b947e138203dcded105a15da039c0a526fa573c9a593fd0e0a0044026943b06360c8c8cd884f31fa45e406c9315136201cc01d83b9136101cea2b83ba809b4d2c052848127fa5064026809b00e6534c03d8ded0ebd01ee24f815a80e701cc25184a1009a01ec1af8ab705120d2a03dc591328e4d2c90c986d09020044052807b01c201cc25193fd2832013404d82232cfe038e1da841880e701cc070d34b090256cca3f92070a9e153492940738b2212049fe807309bd026ea3991bb2cd213fc26f80818b9a03740404059805e00a2026c04d090250649a5859100b200a4126405989024ff42c8849f00b2) (ReplayFast.packedGroup 6 0x19e033977f05ed032602b8001011a0244443888d0192220c14d98e681930004073889300ae221c1a9888280af011c03d8056818b023c04680c481674f2c12387810fb225ba02bc0b30efa483402b800111322404ade89808167015c000808f011a226448093db1301015e02b80470002039c3dc888d11ee08649e582470f021f64483885e80af011c073808f011a015c38f80b3124e0f64c078945018b4f6c0a294fa8167015c05980470e3e039c04780932796091c3be8781241a1f641bd83792b7a105c208813b05320d3c1f292d9280a24b41ec93d90646179c2f28ed31f9902ce3dc8057011e023405987c10f024f6c019957b03c902ce3dc837b2b7a55ec0194057808e0004448871f07b2015c44793d92b86179c9ac4057808e1c7c000885f0c5a619437e83e532f21b3443e888302ca124434c851105520e2439e869280a71d5c49540479332039c4ae800111420234048804711de4f2402987b2808f26bc4cc8093011a011c3bf87f7127e126c3dc897d279a269a023c99901ce257400080471141014e3c08047a7961ee44d340098c0e5f8c3a288550a4646c432e8661023d00060008913000200244778001135e000449f910f1331002600080e712ba02340488105026a1efa000c0e7012604fc05980010192002438f8479131e239448d890112ea4e3c4c0880312ce48bc4618d870a21002605980010f86052c02383c900121afc71840098296000402383c9037e015c06580b3012602340298d2f1d5e3aec1d780c51cfe5f3c8548d911d463b3c00440c5812602340b640538002011c1ed81f900a5011e02b814b00020db41c080c5019a023c0498df7008e3bec08f8fff075e0e4c1ca92bb25fa3f847b48fdb2b7e374a023c05700020db406483db011e0234023820d1cca081430883af2da23d0a023c15700020db4a9080c901661f0c0a582e9011600c46fb8057008e02d4c0096010e0a1bfc1ca80e282af015c00081c304d9015e05980010f86052c174836d0116015c0fa815709e9015e05980010f86052c064805702c60ebc0658093011a05a408f83c922be3aec73f816d881a0d8c751416984a25a0a0b1c08f012602347ff8eaf037e421a02bc0b300021f0c0a582e901160db4a9086c1261e00c402b805531a1038ea9080e2829705c400040cf828200ca064c0c90001032e000894b01931c7c60640b981221eb49e4400d853622d2004c85b06ae21a2000c0b30116023c048871f001a583c05c800125b2564c9eb845d01923fc40048f9d01f639747e294791cc6023c04894170c4e3fb47f1863d12a20d5c4744009880e0022064c6bf2b05002604580f10702023c0488e631fca30c4084810d072a0e4c4124001801238c405c80b3001a0324731960f0e3e022c047809110be60642f795cf02d23f1400080cb226261d48e940cbadc2216405784fa800302440478e632c1e217c2f78fe71c621c7cb4c92fd1b9a000435d86272dca3f8cb418807031a3bc2000c091011e3f9473180c5019e032c066913131b647b48e983911fd2248c9548ed90001002605c80b3001a0324731960f011608dc004862d2c22448c8e980af221661d2004c00d016602e438980c91cc6583c38f81d70012032c04780910c5a17bc7f381692ad63f14308870b0a3208047f68ef124923fba064d60f0e3e023c0468e212b061b0435f8e31046e5fa463080c9015e398473885bf0d5e261473440b9801a1c7c05980b92b061afcac98e3131ea5fa205cc14b011a0244698400d8e3e02cc00680b902c602cc38f808f012602447f5958306864524049808f01223fac0598163240a0a1c7ed82951c423f8438f9583001a1c4c80a81690c4e3f347fc82c3202618ec46341638166003438f808f0126024471881631fd6401c710958320e638d47f0828702d2189c7ed8fcd1ff20b0c20688b482c702cc006814b8e3e02e60fb81f90e15003638f8093011a024474b811f2b0602e496c8e31001a38d42f840b9811a024c0488e97023e4814117802b029502ce05c892f08f202cc046809302c6024474b82dd05c2047c3f282d90e3e364c7e941638172058c2a98cf502d9058e67a84fe81730f842d640b387c21c7caa3892f0e3e058c05680b301720f84045808f012605cc60696111a9105ce9f782e106ea0f44201861882c71c7c0b1416d9c4e14020b1c1f92359053e04680910ad24f241ab940d0dcd04fe045932a826b1ec49e4412b827e0bda073c0e700762662082d5b9119d039e01d9931127d030e34d96ec817f0f8430283a1251e01b202fc6e12d421902027c1ab17be07bc5be8bec809b180c8f1404995b232ac1238cfe8053013400880a52722041409788590092183c90c8817009e00a4b8f805f19ba02e41858667307249c407f405f8052029402492192722183c08288172bee004409788590b22055c0a781f1043a2a7416f91048053029402492192722183c08288172bee004409788590b221274be3805f029e087454e8a310051017e90c860f272202fa027c0a5009248649c8860f020a205cafb8011025e21642c8804f00be1274be380590062053c05fcf552cfa5f3202fc0a5009248649c8860f020a205cafb8011025e2164333950b026a0ddc83382df0635013e0348049820a013c9498163002201340978859014a0124a69866d0d9e664c01881352f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x32320b9c1571a3900860278157004205cc65e81a71a3a2ef4bc882d302f50736333936108d206f20d3cbbd197a1b340d387bb2b722d7a0d3c8292cb505eeb248d8d233105ce0b9804f01464a0c14c829b06ca2d720bcc2d3220505ce0278ba1177658b41b24021809e055c05181730042274c85d81a725060a6414d8365166900860b983d7004265044e9402187e205cc0bc872302f642ec35187c3020e016c1dc8667069e4b4c8e1935708661b3426b81cd2ba22ee45d58415004107365ad823d169905ee1f883d70e4605ec0d399232ba1069e5409283292e051414c813b175e11f402d417b96b629ac9d092831b162d4a0bcc1050d2e1b340b98b312ba22e220b9c10102d33234082cf67116218aa080c0b904b20c5c68e404f82ae2fec011cc21162e008c5f68359009e301c08082190e421bd441c88430f5a1f6c082805b152e0a647a7883b17be307c5b983e508dd0416481932a82032fb41ac823c809f008c6108b17009e2a5c08081050df2174c9a58c10820b2fb46108b17120620fc39c81050476092417b968918221e0c5b9965b03561b34333874b17bd041642187db12de2fb2080cc21162e008c5f686f510861f6c2be80230f2621e2027cbed06b2658c43c87210dea210c3ed8417047630a2011cc21162e008c08082f727d642ec10c804f035620545ef404f952e30845b99081234a30740d5804f06ca2f4414c82a9020904060808c112176434454b41018e461834a868bde80473084603810102d205cc10c85e10df220fc4208739101a008a0b9d391020105a66038b1712060bdc37a805b107e12048e1873917be0f5c0b48607310e1654a0f85bd28ea640c37691f682d30f5c10c960d32960adc366834f16e665cc1db982f034e09ea080cc21182205a417b8c0712061bd40b682190202363a0b6c841101a20fc39c87ec82d330446038c210bb605b40b48bd082db308437c8841101a20fc39c95050046188c381416982fe0e041dc86a317bd058e1548359089235646ae86cd1ba9055eb3f80a2829f59acb338b9482970514914413f8ade5a5a07dc0fb09f504d602d90af0ffa154208fc1412ae904161aa92af0de9039e1a286bf3059038e25a80a28143000410981210e5e49443b187650e921e240508351049503361fc835f29be36ccb70945b0d8d032e34089d90d71032635c867d09bd03165558a731b0e2a2205ccc5d16be361c5de40b396b22c6a049d04300b502461ee8320811b075c67c9915171e027c1f4408b83a2073c00c8098801b2974158800d145e0bdc0f78a13102a27bc18b82591b0e276a01bc3f107be1c8c19682e10e32253c05683d104625b82006ca5514ba1ee401b840b0cce022cb26836d07763a44006408b806e199c43f86010b26248419e86012e6617ec754400d82ba09d40e681ec8013303c54f809f16f1000600094af011600343d68009011a02449e488d0801b0034000805b0f76144a006c7bb0a260032047c4ed13421b0a006c00d0f760dec09d95e6811700a400640538a264262023c75726710036023808f001a022c333805300d240d40494053801a014c4ba40938e7e2174497408f81660a6405c8093011d02e63d68009011a024447082ff06a622fa047c8dd11a2023c472877b001a02349ed88d3137e221a059c77b0002023c046805b0196024e04680b90011011e0008505008e016c3dd87ad0532032406240478a0a024c14c80468127016c00040478a0a1eec1bc800d0116240419d88f4801b24e402388390fea1eb43bd8009011a02449e488ed07b2024c1ad89a327964f3c44f806912f5002600086f510721fd400480b323c6024c40a8667001a033447a40938fea024c04689930f72180c4d193cd12f503363dd877b0002023c046889106f24f6c14c8551125903260468091060902ce00088390f761eb40468091016623b40d5837b060a04ec14c805b0192579c4c340c9811e264c3bd8001011a06ac49c93db065e227a059c08f000220e43bd808d0166199c064805b0aa2032e46888e127b6234c443832f11c9032641c87bb053203161bc88d08167000441c87ad011a0244182829900cf0c5c1c340579aa61352006c06924ae24ac9e780f4801323dc00488d7011a024402388390f5a003418240478dea0002004c009124e2b544ab400991ee0004111808f011a024400488d70cce53243be87af060a249c14c805b0aa225149ed889307f6252a004c0010446022c00489271f961d5c4a5400999ea249a000c00101ce22d400080e711ee015c46b808d16d9000602b800111a2015c00088a30192015c0008009016623a2004c0010192015c062939111c10006064808d0122019c065823b048e231c00081350efd0006064808f011a000445f93db11550006023872501920004047808d0f72553c00440cb86ae0324ada808f011a1dec0f140678192023c046806703c61e043ec92aa80cf032c14d80c9048e0864065829b019209040738445008e1c9403380cb05320a6c479835300ae039c049808d2fae507428888f906c60aa40a788fb03563c3c57998d1214e502474640cb819603241a9808d01220bfc3d98781279608643dc890080cf032402b8047011a02441ab93c90f661ec43c087d72796105c12080cd01c6032c03340e380ae011c14d8066819b231cbbf885681970d5c046809131cd) (q (ReplayFast.packedGroup 6 0x1a1a12ac255161d0a2e5ea82a91635054e0d78152817b136471d8e5e810346ac7e4801b017a0202144c5dd0ba23422074c21916ee06ac60e8be305121bcc41c883f0f4a1ce40748c150b4e1184c688299111264c45f840e996ee03a45ff92332be218548a58bf0851308642ee93d3283212045ff427fab7250ac9554237846e19941b68e750452193a13ccc6302520a2c13c427b85325f5a13ccb9304f2318c65a8129039e3d9c112803284f309e4c118cb084f304a413c86cd04fe09ec65a427f84f22fac3668cb32c5a016c5fb8cac846b199c11a427984f209fc65a42798d1204a459d896504f22fac09496570536160441489bd0f5a440c169817118c509fec9f827f051204a2145cad519650a266598ad518c509ee71883ff18c509e66318741172504a613c828904ba32d413d8cb118761c7c5f58b3b1b0e2e4c14587f3051a5f943dc936d0c463d240949318851b097465a82790c460684959428b84f632c461d8b3b0552097465a8f0f04f232641448ca50ad216146ae428984f632c41448b9318762cec6c38bea851301a412e8cb5128e090c59c803284bb2fac13c827b19621bc412e428587b624ea13fd66f172509eec118cb50dea20e43dd822317d6318c1b38b932b722cea13cc2792cfe32d213cc22306ca0a649418bea84e763449f691cf00b6122c66b4267806a0eca12ec689196a1ae437a88390f760de414c88cd1965090e31b954d04ba289c12186b719310976aa692d117d60ebc59d8c3b2cfe32642b786b11962361c6598b9304ae1b34c9342578cce23aca7e8502848700cc55e8beb02fe47fc4d9824302ba09d47884255a9c62f2a0fbc21506561aac3c581f684a311ec317424fa5f66244343424b89ae4ae211ed4e500b508e61ff95a0846f0a7c217423587b20b84cca98e10e7e512c7a14233b1e65d7c34242318d9e19941b683ff0c4a52c2117d62d131108ae2ee803284530a8481a805a83e31f340f842278d6601f20bcd5d11b021b343d78178844b089c112962d06ca028a112c5dd0ade089437c8d4506ae20fc4208739101a1b84366869716520ffc02f4227844e17742b782250df235141ab883f0e721b8436686971685089e31b8079014508962ee95b6839f037c11282190dea20e441f87ad0e721b9c2b781ab039e028c169836505320c02112c721044a480c37a42258f722fb20e7c1ab31ca64fa099c133190e3a4468441338266073c0198cb515c6091c68982250266073c65a84110fae1ce401983571a1264a4ca58cf0844b04cc65a81cf00662b8c12382f507ca1e1c3e98d090ef61eb4c9493d519e22ed4383953b1e0a4f220e7c7b91a11022e39183d72296483c1f899310f8638bc31a81cf28f6022a0f7d931253d0396beb86650d0a1a043848723274a089c112805b01ca1c5c9298697083e08a42d985af03de17141cc4229836a47ec11a81ee81cb1c243328681044e089402d8685274a1c8caad97d70d32662c11481b501c908a638486650d02089c34293a52fae16cc072c0e51571089e3918425022e3ccc38b941b26b9089633286850a36657c64540e59c2e028a002c03b000a03920bdd1fb2c660dda072c6eb11fd00161ee941b0dd61a1434087230dda004cbeb84d9000a0fd4369950506da0dc41b78ba71fe6479c1c8967300b60034b6a831b030e3e34314896c800b5f5c37586850026598c1ee941b0e461bb40028225044e1ed42a286a322960ee40bd888b04d203920bdc6eb0e461a1400982270f6a452cb3183dd283605ea113c6eb0d0a004c3769663000a089436c83dd28360c6c1af96a2844b0f74a0d87230dd61c5c35792530a8a0fe42ab84ca8027478c391995f29aa52cc28d81bc80030004009421d8002629210bc00126590836000998c83fb00040fe4203800249b2100c00124d507ee000925083f3000439541f780024b920fac0010fb907c6000875883df55740d6800c83db3dfc67c417982f25e420f4cd7916e216da0f2cded31a25c420f1c359105260820b9c9d50bbe2d6a0b6c71f0759052e0a58243048232da0a5ca29048e293a027c22f04624b6201ace6f26da188c95997ad072a15040d04021809e00840b989d302da0f6401a8069029646944ac873f04460ffcae0948d08d5052e0278069029625a466c8acb274221ec667416d829600d402781e300d205b466c8acb274200a466741e3806a052c37a883f0e7203d46328b31169231ea0b6c6f510721eec0b6851306c905b603c82228297013c390816d18e2265c0f182991916537c2ca814a83c71c841b2809300b61bac334890b22624bc20d3cf67044505b639093d92c5a01da01ac1a7006a013c07a816d274200a4640416d8e462accc1a8069190231ec2e9816d0df1069e01a804f0146322c9b2925706ca0a640a5cab30296320201ac3fd02ae028c01a83f11c0600dc1ee87231c5e3f4c03c8fc282f70d7c7a6403587e2380c1ee872322961c5c2ad91af006a598c36d8e4104625d8c02d4035a2960fc439187170ab6380c0d38037006905ce010815702f605ca0d3c36d12f105ee68e899b191a00de1f88037223d05ce0ab8cdf133600840278cbd02e62d7c0bd829f0542069c2ca8d19101233e45a48c8d105207463dd8052834f199c68481a7191a0f641708cf530e257045759999076a051469f41a793361cfc646417ba132) (ReplayFast.packedGroup 6 0x3e49848037053e265c1bb802505560ab4c064037b0fa001200ac013057a000c8f180050c0e03e40f786f10d7200541fa80371e925de201bd3f70cce4d84a03958b02f6057a00ad36d0009004e00191e3000a01dc1508723132e0f740f783f1248600dc15b888b1ef60d7c24b8098801f000c3918005132e03e48f183dd0c9a09bca8283fd25664db4a338080801709bc09b40058006002c00780050072089c03e949309a60054333801310b20c6201cc005001e1c8c00183dd0de238ec01c80550d725d1c127806e80ab00e400180051c76003c1ee96630cca08a4042835f12ee0c8a01cc003001600e400781ef0cce537c009885920ce01542ce80f50b921be430a8841101a19042b78020807300e4a6f8005001e002c00183dd0de21c8c014813706be0444221807f2e01004e00183870026634201cc005001e002c00183dd00ce00547e180bd2b2d0056007800300ce016c70d83dd28361c8c01c86e90cd659cc18d835d002a3f4a033c005001e002c391800323c60a7c15089a500ce01f426994930cf257a41bb95ab0061019e71d92fb301900561af83f907ee36dc7a684eb20510016001800f00ce00541af8005092e03340a8400580ce002c007801500060fe41ee941b1b6e03bc275872303de016c85d955b000a1bc426f92d6800b016c85d800306be478c0f7999708fe0244072800500720e1c335973e802b019c007800323c60f7400a805b06360c8c29381e4802b000c1ee94d30e46478c0f786f1002a025c04d80ad0c2604dc5a385210afe370cb8a9360815b0534001409b812e000c1ee829f29a6019c00791e303de5c4418f809b1b6602c40a686128137000c1ee829f0542534c04d40978de2002c391800307ba005422183b905420a7c033853f29a60fe41fb800f012e5c4416796b701e213ac06180ad2e1a394c06484e30dde15d414640ada382534c12240978e46000c85d86f100160f7400a844307720a8414f806729a60fe400781ef0cce025c6d980ad1f02161426480fb01ce00c463a815a81cf0714cbd40978daa1cccabe954a802b000c14f83dd29a6019c1fc83f7001e478c3918421002a043c13186a5301a0bec69689a4802b003c0338003053e0f74a6983f907ee0054b88831f186213ac04b40c38db2493a04bc2a1053e025a00ac0c30e4607bc007955b00ce08ec001829907ba534c1fc83f70016478c333801523be195c0ff8c31301a18540148859103a494c30990670f2214ac2ce805508fe1e6a00ac66707ee1c8c1348d75002a1c52061c06700060a641ee94d30186000c014813704d227ea061c00305420a7c1ee94d307f20fdc0079711063e30c404dc4eb012f18cc8144067801e002c00191e30e460f740f786f10e2e019c220843f077235d4645406780060d7c1ae87230e32026c007c00b001d00e637896f900b5003e1f892430e46000c37898190d460b346db83b9020e02da005c00307ba1c8c1fa800b06da578c11b907080171c8c001800b00b60a7c00789a52a0a18541fa91e303de0044c0c8613030e194404b80250071003e005869707ea440400191e303de1c8ca6f86d700226064932400b8e4607bc85d955b0006273428286f100f2002c0ae800f04da537cc1286b90f3d002e37a883f0f421a5c1fa872300060f7417a817f075648d4b208ff32dba10ec0028095054a030c005834f05320b2c410400f87ea1c8cc0c8079000627341ee8e45001e061ca0d934d0cfa048a007d6731fb224f2001c1ef0006003c64540559ca65bfa007c00301fe42ec0f7872307ae0fc48a5920f12fe1c5a001c0030d2e1b5c18b86f101fe1a7ca42950507ea537c333872d001e1ae433f84d72d0249e40c14003862e537c07f90bb03de1bc4391800307ae0fc48a5871712fe3a1c1e886ed01ce04dc8c1869f257619f435c857f0a55000e033872300061c6407f81ef0cce0c5cac886f10042199c25686b90cfe146c2118d6c800703fca6f805503de05243968667062e42ec0da82872f22564414c87232ab61bc43898021095a1ae433f851b0a3a35b4aec800325063eea0a4d3a300ab03fca6f81910292121c5e680552bc9052633380ff217606d40c883170e460b04ac8902703de556ca6f86f10e5a04dc2ce95c501b6036473980312f2219fc028804b0d9a1ae42bc81490b86062413481ae83131bc41dc8da11ab6062422d948f138d064633393c10ddd05460f78c8a81ff07bc02d80ff2b8a48e40c8403980b61bc4a28803904760a7418a8204807325cc2c7803881ff1c8c02d83fd049a1f0c44b83170cce1bc41f882cd22961a8c08281ef2472041c1dc843301fe10c418a92cb1ba2054426b82050d721d742df8148849b016c1fe872307e21c5c8a586a3248604141eb81ef0de225fc74391f90dda0dd4a8686131b7e0ee491c824c8417082ca88820e859f0fdc077925f2d6e36ca166c7190ab61c5a03fc07f07710af60f782bb895a008215cc4532b4d0ade984966307e2452c921869d23b10aae6db835f05550ab69999778855718a46ed429d87be1c8c7bb41ef8e4628d4c9898650a3e18b489381ef00b65104729964c83df42ec0f7415f8d7a4fb2026c72327aa0fdc2cc862d30ca64c451a804d1f860a7433394410dba12840af42a78cf20a7682885c8852b199c821828f85321a32146c6690cce5d1c83380312012))) (q (ReplayFast.packedGroup 6 0x1bc402686b900ae0134bbb86f10046000c333809305320ed46ad805f0cce024cbc894df0072008c7e5823506760f64309870b0e1e1c341e891892f7d015e00182e1009a5ddc37880230cce015c0498299076a356c02fd28301d209544448b6905522be202bc04d05c2199c37883870d72092a026c66500ae1b3c365983927da019c02f806d3066115402682e91c0a58b411e404d80ae1b3cc1c806d3066019c02680390cca06d401180030de238841b183b500de48141758fb11f6e17140d88233147610e2037c01b2f420a4cabc82871f62170cc828f9d010a054a036c04d00ae019c01c86cf00be60e433280230dea20e43d2806d13a601bc03b82870d0a1184b8085a680ef1bd441c87bb0a2609ca036c6cf0472497438388452b85013602b86cf0cca4fb436599730452664c03690dd04e613e4026406d80ae1b3ccc98665045265cc03380030072017c3788023036a4fb43658859076a25840528f47006204c4941829900b61a1405e851d069a20d40d6808280cf1b3c908405f8de2015c0118219000600e433281b50d9e60e47dd805f3066124403386f9108220340368be90ade48cc3e786490c2a118411d96e731a20ed495d856a80db091ca8b871b0b1d019e0118057043200e40018a95151e2a4437b856f107e2a3439c8367233a29d202fc21900061b3c37a8841108620343ed80a30ade192432086151f6249741f28bd7048e20ec53040578356008c01280790146008c0338003004a1bd4420880d00f200e402b80670dea2104406883915c22bbc08f856f1392192411d8ac502ee2b849cc813b0ade1bd441f87390cca57c449b822914e20d64cb44057891e4e84970827880a32f94bfe837a807300e4011805100ae0f6c012800306c6537c02f923105ce01b44df92a100ee070c0df807d03d60ba41e492b919c501f63088261091642bc05a900f251e13b44aa916c80ef00944df805f07b601dc0cf90ae80ef009491894df0cce4ca4411809321a63812036c039004a014402b94df07b6016c91c93bf00da18140e391f9321200c2036c03900a2015c378802500be48c435482bb0d71017ea6f866707b64d8446684d723065bdc9df92b91f0e0f4ca2586d503d606f202bccf50049014602b86f100720094333805f00a213cc7b595910d3d014602b8039004a199c02f805b2b2213dc0018051215a4752028d3bf103e0a8c1bb80510dde17b42f9819f1eb9017e012866700d208a402d829f0c5a01b202bc05700d2008c02f805b0532365c5ef40578046015c02fc0670041015e02b802301e9015e37c883f0e72000c01c805704ba0084af88bae80af00e4012866700ae1a14230873a80af000c0128299250600da01cc057007205c401197a506da0ffc00186f100be016c11894852e5d017e333817105d20f6cae181c306da5abcc3c83ff0c2242cc742808f01e202bcb0c82b92e86191c142405780721bd441c805f00d2199c037807701261a14230805680ef017c01c80690cce0a64ac884f303b101be0018279004600cc37a883f0e7220e43d68b872be20a54637405f804601bc02d829901ea174c02f8d9717b5017e037802300b603d42e980390dea2104406883f0e7215b46e08e4f2c1a652c02f861504761b341a78405080e5e4438a9469061a0a1c1878705017e082a037c6f510721eec5ee89ab06f100e601c806900b60a6437a88390f760702033c5d7045501562b7805e8073008c3e18be5171a08940e940238046182c01c83e112b6182ca5194dc8073008c00186f500aa1c843dc803880ab1ee403580030dea2e2441c87bb0f721c8490189ec807322545f640238006008c01c80551ece0f8cca04055804a249401cc05b0532000c01187b913a600e401b802480731ee402d82991ece0762011c039124a008c01c8ad50f72016c026c29903b100e63dc8c8b0006069a011c003004a21c41c382992506000c01288710de20ed43dc86f11ada008c35c403797da22245b940258006088a00ac7bb0f4a169c8c28378800b00ec00183f1000a1c8c9ea8d1c8027390c05140058076001439186cf0e2e0fc400198651919003e3f88fb880170b947c340058076001400585850cce000c3918259199a1ae4466867f17e6659c0ea86d51aea003c009825304c65cda009c003029a33f2007c66709ae23348c1964d0865002e00280030016036c088826904c6045c085800f0d2e5e44afe80150772004c012982f28d1004e1ee8323029a004a00ace310842663a007c00b0232042c08b826304d203640028723001e0f7418f83231102005421e941d00f20ee200ad1e300061084cc780130c0212040f64013a3c60134309400f8016042c08b826304d2044406e86670006003c1f883f50852104c2108713331e004c0129591002a0a9a012cfcf0c61005637685e91e85004e33391832dee1bbc2f481cc801f199c00786b725b2460c06896f6801f001403c800b04d2098ca5b800304b2045cafe83b9305e356c220828b018a18b4c42808c8017537c09b4005a9be002a001c7230de2000c8f1800501f2181c15e80130c9a096c137800f2e6e199c40e88c127d9004e00191e3000a01dc14f80f90e460f740f78015006e37c435480150006478c002866526120af403b82a1053e004c3118eeb01aa633c32d40138006478c391800500ee004c00a966324be) (q (ReplayFast.packedGroup 6 0x8c00a8021095a002c0358d190b0a0ed4b544023802a33e40108569095a002c011806b0462161435c8d7a8047504c0054015801600540348bbc802b00840058c8d00461c8468c856f0e4632f400a8c2113360d5c24380c12be25a5496d868510520f9411d82990f5a1eec6de8056802b002c0348037191a002c3e186670042346414480230e4632f45de83570ade342461086e7002a20a201bc00b13364caa011d2a10017008c01b806f01222bac4cd800b1a1256ec010846712b6182467c400b812e024401b899b009a008c0058097012200dc02c899b15d60134011809319f201545de87df013e023a04bc0370122347202cc0370122266c0118b39006e02445af8021006e024467c806f00b20d64c1088291a3a32343dd95b915aa2ef2048c02300de016401084ad26da188c95983e503421b342ae96932d2a1b841ac807b10525bcc535406f80b2008c58b835926da4acc1f286cd2d2501660108093095a253455f8bed00464e4459c8279194e56ea026c04d0046024c02c82b11ece0eca02cc04d006e008c737800c806f00940118093009a08bc5f682f7188e0a6437a8839107e1eb439c803701ae28b43468b72806f024c011822f009a0bdc6238299120606ac01b805580b201ba026c02100aa0134049809b197a0904048813d012e0a64110837e812f024c026809b0046015465e8241012204f404b8607013a33e4a7d8c8d03ce027c5de872127b102762568c048137015404885e32ee9024604b8091027653340114091809a30842f1809317da1bcc420876f00aa09040488196812f013404b80251841025e0bf80550cbe01342568093004a32f427e8d090482047c3b6977c80ab013454b8aeb0bc6015404b899f15b50156011804d15d6178c37988390f76430c54b404d804639bc04984ad02fe099a011c02301263194011804d00aa2aca04cc5df027d0156010856f00a901ee5a9807b16090156b0e8b30809b008c07a404380e234645ad835900a24cd413d8d148047008c0218b5b043201341bc95b905322ee484c8d16809b024c65b83590f7e1eec39c87d32b4a20ea021c02300aa024c010804d17da010c12195bd028a17443e088050b51010e0498023009a2cf45f680432a9a1ac465c8d87025e2e52026c0550042008c04c824700a61eec1bc82992b7a013404d8a5316ba341c1ac8af331ee33da04dc0550042008c04c824700a61eec1bc82990ade024c84c814f25b502662b7961d162d014e3e9880f08220f9401092d90ade53ba021c02300aa010c0498bd1187a316459199570fa61f5c3dd87a50e72316c0298c53028a0dfc62f85aa80a7112c02980a32be22e02011c09b0132015404e80ad00460862056c6f510861f6c049802332ae2fb204ec09b0132024c02a8cbd18423464123995704fe1f4c0e88bbc8137024c02180e081330154021809301322fb465e8cb7274208bc09440998042026461082190dea091c2b782ae81332d7c038c22f004901560218093152e01545758223004708bc011405580862a945358ae9152e024c55f871f30462b9c6c3805115020f9473d404387fe01541b680930086026468c8ae50e3e38c496c86cd013601c45dc409b90d65a640a5409980aa010c010856f07fe026404d8247013a3474588878517790276010856f07fe0db40498e3125b2185432288190fb6105c0a7807180e21dac23587410d42211204dc7bb07fe2a5c5748b11114d0266010856f07fe1f4c40788290132026c1238aeb150238c41ab9828813700842b787870c8a59645de4099901e00842b783ff00e22b542359189013229ac12386450c2a497424c85cc813320a42b78952808700841ff8093197a2afc65b8b3d0132203c0218965145102660498bed0f7632ec58895b917290156012801107fe008437a8841101a024c02a8b951772572c540405580421bd4420880d107e1ce404c8cb70bba015204cc0210dea210c3ed883f0e720e048ce965b0f0e57acaf8853b0ae60cdc10a83eb131a07c2049c03b0006024a04bc13d02822b6a049cc8d012e024c1b683ed27562c448c487232a0a49d433094b0812f05a4049c03b00063084080803b0006024c67c802118422bac0a6853d1a11024e01d800318422bac07c8d190042013400680b71919024603a8b16801711dc33a802b00361824390947504d6258cb70800b01e1023e1b180a7076a3a72046c03320160862041c1152d8d020639793b7018d01fe25d80a280fb00940594077822e09da037c60703d101b607e818d042d019e14d817880bf00a4012405787b618441078209223a02740e193c9060e0b4c14c98150799014641d87d124290136a688811008500960118025009a000c378805107fe0db4b97948d2b82187c38383492d15014601c80230dea20e43dd80508047008c02688488047015c37a88430fb600e401180030432073c02f8ad517ae00e400180570dea210c3ed80230432073c02f8ad5161a00e400180570dea210c3ed80230432073c02f8ad50cce08a441f873929be2d244b782471526217454b405f95f22daccab8a7480af1bc40118003009a015c1da83872bfa356c14c805f1b2e2f2202fc38705321bd441c87bb01ea174c1bc8bdc80af015c00194df06e608d4011804d0de2199c05d83b5070e356c14c805e80af199ca6f80572682019c26b88de80cf) (ReplayFast.packedGroup 6 0x18b400140ff8ace028a012c025309103f601281328013009400440c5804a0312006c02500190126012804881f7009412c40f9804a3332053c025014d03c601298aa81d3009448a40e7804a31aa072c025181d03860128caa81af009453940d5804a2b62069c02515e103460128a88819b00945fa40c9804a2f9a061c025188503060128bb6817f00945e140bd804a2e7205dc02518fd02e60128b8e816f009461b40b5804a321a059c025158d02c60128ab8815b009459b409d804a2de204dc025153d022e0128b1a804700945a24017804a005c6638023192e022c012809d002e331c64b86a3013613a41dc409d804a005c6638c97013602da011c0250045005e01280171a46008e3dc8d1c802f00940d5809b15ee005c68995bd0f761f4ccab8b66802f00949c88d23002e009404d8af7048e102c68e957b0045026e0128c97004a3a4468e4099820607da04bc35506b22e62049c35916f5024666a8002804b00940148003004a30044c4408faf8e000a03dc035043101d6a02800280e30f6cc84932880df0c6c3c7832080db17d4001406b909a000a033c4670145017ec98800280b73a4400140598372078202bd6b9107501560d49506809b0d54023ca8514ed010e0cc90b4806f243c26f80a2806b1ee4001402383562f1cad88cc680430db40234015adf61bba005c6030005001624d87568007008c00180050069000e0118015000a000c01b8cb68007008c00a800b0c6e0aec001858500d2008413c80a30ba266740a78d6680070aec05180030046005401082790ba215bc0028c3d167a462c3588cb90552097c65d40238076000a002c0030076005415d8bed01462cf40218a2900ea001465b85df004609e40a0856f023e1db43f5880f032a13143208165092258ea011c0150046253400586a72b9d010e4b280028047000c358965f0006005401182790576028c59e86650d622fb45148075028208cc6d7930f28a25b5448b402380060aec05186b124ce5eb42c295d51af500560018023081622f415d80a3002a000c011800b04ca08642b7871f17a2102c90c8c11162e364c2e88359183a3c3c15481ab21564314333996a80470054011836d17bd008e00a800300460ebc205800b162e0d64021806901a5010e00a800300460ebc15d977f04321614b544023802a06ac15d80a30816002c222802331a20a6458b835900ea0b443ce87a30f5a20cc3468b7300d260846034023802a06ac33386ef057604b401190112a16102c00a844501462c5c03a83590cce240c0058c110bb238441b192c72e524bbc9518069046a08148fd9236804700540d5866700061bbc15d800b2a164fdc23c8bde8043486400540158016008c90c8015070200dc001871f081601346c98f0f00aa0d8c0218995004215bc1ac800302c6015c6b340558702000c38f8d931e1e008401b804d095a102c00583e1194257542c2895900aa058c6bb80578ba2341202ac0212baa000c0b18d148087000c0218bb907ca41bc7188d170d9e3452026c021095a102c001800b16b615bc026814f06c62cc423c80538b0a3592026c02116a62d6c2e8856f0006008c0bf800b19422d3423390db09aa051c3f5882900a6130c263994b29ce08fc10640158816000c005801500422c8c1ac804d06c609946298c590ba2359a026cc530006002c65087f3189a316423398210ba2200201cc5df014500de0018265001500d645e80028047000c00a840b1179005600280150006102c38f815700462ee40a780992d3227a2011c0030e3e055c00580691f665a640118035147a3efc67440358006055c38f803500f61e9c52240358ba23efc23384d503c622da011c03319e6293c2338280802b0054001835700420bd42058363000a2d6c01188b702e604fa011c35700690056001835700420bd4205800b06c6001400a8023006b0ebc6b0402380420a6c1ab800b149e57c441487ad06020b4c0b882b0802b0a6c1ab82f504e201d4168879d0f46074c3d688330d1a1f0a002c021095a00d4001c023002a00dc002800304461bd442187db10721eb40058cbb1776322caf5919907b60db4a164037800a002c14c813500490056002801500e22c5a00ac005002a1bd441c87bb0006002c5f695b9172a33d40264015800a00540058039026a0a6401b928311124ab45b982a5055201a43548c1c806f002c0028039026a0a645e88d810f5e20ac3468b8107c201a4b628c4d1692316200ac00b006e33d400a804d8006319200acb3106b2001437a800b00d220fc39c804d002a301a026c9d3000900de00286f510861f6c41c87bb0006002c0a794df0cce00dc5ca8b73160a103c1f2804d00aa0a641b298d1119a08f434f90d3174e0a145d6972e80ab0de45b9404d800a1bd442187db00062e54207896f042a238c41f87390f4220e43dd800b03ae016c5d5829916921b9c371837f05a2158419b806c806f001437a883f0e7220e43d6804d006e0a3c02d4037800a1bd442187db0006053c026840f07ca00dc005404d800600145f68067167900de33394df0dea20fc39c88390f5a1a34b2d829505321b34c68823d21a65e445d382851c425cba011c05f0009000e0018005800a002c6468cf51a390056c108020800b323400a800b004230842568023006e0014cba890d009a1f0c18b80b904b101362d8800a806f)))) (q (q (ReplayFast.packedGroup 6 0x404053c13d0b91027e35b8002813b5534001409b800646fc06d86b1057d023eb3f800281170524092407d807229a203cc039154501de142819280eb00e454a407380125252037d2d1000501b62558009255101ae64d82dd0ed5019e0b9806701fe645c90e8eb280bf000c12383790f7a1f041f2880d32764b6202dc0e3008901660bc8654807300e4001967f0052000c13c83590e3e00d4019824732ae05e43eb87d90e72203437293dd0c8900e602c8b2100b622dc02180350052000c02d967f02ba09e4120803304ea00e4788405b800659fc1d781772bb61e341488e3c80b300a413c80350066091c0148003006a00cc13c83812cfe05e438f954d162a364c01084110d6a5a543de87d50fb2525414c87c7101a2d5c1c48645296642640b28615020e1732010c0030e3e0082024c00b27b100ee00180ef2d1900b60678218805300ec0014025abda1612011c3d907b60e5a00cd30f2da9005e001803b04ea353c1cb8355312900560b4852c8007040c00a8003002a02ec06480b9015a0d5414d803506f203d40a187be802b005c01a866729be005405d80c901ea0064017802d02b6657c9f680cb0d9a0a64b068d831051006601a801501ea02ec2b680ad29be199c01186c932be4fb416f80fb0d9a035c00c814b1c56649c05b4023802a00d407a80bb0ada02b4a6f8667004600640a58e2b026202dc01280e7076a0d646b492071ac1009606486670e46478c0a4814702a602d440e81b501f60aa469d402389ce02ec2b680ad29be419cc6884610a1e1fe44188b492c1a039c36687232f850056a6f8667026a63841b3987106e6056c06b40058cce04d400298e0801b378c6f080e31bbd00160ad8c9a8007016c00a800306da001400683ff1ece002407e80a72e5e01e4152802301e201f4012829b02f20b2c3cb919c80470d8c05390db08c24b5c9428d3c800b0014006c1050005001600480c101a2000c00a80bd1ece02fc08f805900063d9c05f83ff001203041b680152b8653a438387171f7e003400b96370d9e5232001c01500be00d4004800301a2030405f80bd014e424a001c01500be001401181010006005cb7380c501f5008e01a800901fa0514a7d813d0202000c0368017037205a49ed809f0091001602f800480430f940808718800b002c0028016802b017c0668101011500460bc8218801301d4014814700124df433d867d2306542a004c009004245fca85800902025efa004c00900b6002409381470022008c0aa937d08f60054a6f819b0061005600a80168047049cb8f9317262a03ac86b8159091a63441ea86eb0d090026093814700221644a498023014a0944004848715e653dcc68971f262a4d9c91f80ed319614ba004c01500e601bca998009033a14a2004c0230022049c004921903e64d9c0354009804601cc0089493024e1fec34280a50f32008400a93a7304e4e4404d80f9001202c480081db208d01ce01080151bdd01be00a9493024e00843fd88fe8047048c24380112926051c24681270ff6008c98a9629011d008e008879901b208b40ba97f300525402010c1473109005603a803b002222f42c892d1033a04042e4401182460084008844b0d621e342c8848d08f619dc44d80270ef200549684011804200ec00885912f5a597c37e88c90e0a1c1c8c1974b26fa601c03994b10d4d0086010801700221644ae388268043164400b8827028e544a004c0f90b0a3ac2002c005028e0082002c13f0292008c10c80e9000a1f7c04e800900ee0d5c6994023828e052409f802300de1c1405987150e321b341f2969306ae02fc8b180c08167052409f8f5280df1c1406980d501a215b41ab81010e2a1c6436683e50621008e33394df004661c484c98e102b6419a011c149027e199c3848705016203d40948247027a040438a871902d60f9435f953900dd00863338149036a02cc07880e101ce00843ef816f01790086333802111d60d9c2a480c301f622a401140b58162051405a41298e0a37940ab871931261bba037c66700dd03a6094821881cb150c3734095812a3f7a06bd067019502ae0c181f90e8d01f603e80d681371204627408b806a086404d8199000a091c064808b08160274074800b035605c40b4815102c601b41ab86e9029a1b24361834505d25b843e28031015614b2045c09b0432091c002809d01ca54ec3c087d90115066610c840b000a02740dc81ab06ae05c407280090ada01dc6b288851a6505c6005816902e1001600280c8800704f408080028147125405141978926028a0cac4630145064625780a2831b157c05141898966028a0c3c4b70145060e23280a282f7176405141798ade028a0b9c5d10145000e2fb800282e317e4001416b8bfa000a0b4c4f30005058e0e4800282bf17b4001415b89f2000a0abc5eb0005054e2f2800282a3072c001414f838e000a0a6c59f0005052e2d080028293181400141478c02000a09fc5ff000504f62cc8002826f4e2442340f781ee141a09ad4df046904ce01a83c08107136c0414131ac7e57f2000c061000104bea6f873e800b06ac002800281174aac045412db252000a094c56d01c901de92a809b00120334123834700ee59dc740404981ca038402495b082475064001411f81a2091c05e411786520862087c4dd02d5041e85284aa8207000cc9480168203) (q (ReplayFast.packedGroup 6 0x26c08d4017813a00240118109022601140799061207a3dd47418065032214dc195821f20b607d4b19867d0e8e14147c59024802b00ac004801b004600041f2802f004e00d403b816100d602740848113002a05e410c8033012205fc0a080171e6102460118113021200ac02281150002006c01a83e500ee00240b0809d002a02bc0c880f30182026c04840af9f5a3b247a8910700c206040ef840d0132159407f401580fe038c31f821507ca00ac00d8219006605ec03b8161015e0054096809b1e8901de0178027003601da00ac033042a04e2000c09d0012008c0848113008a03cc06c80db04fa00bc00d80e1006a01bc02a81750f2a6474043817f03460054000811d042a024403f80e30c7e08640198139815e04b47978f21081a0e0c05b412d842a03dc0a2984d1d424a9c35540af9f4a395c77396330a0a081a048c0911dd2396c7d680af1f290246030812d21563c9474a8091218104b610a8333070604b47648f512f2a063410e412d8a6e080a08ec11b20c240f47888f75205e14dc195821f02420e0c100411b80fe038c82b90391ee240ac3b3867d05864082000c0230036021c0bf8109022a0114079827d1a8204447b9902d1d02417c09c8121066600f40fd8197000104460118109022604540468e931da23a9472c8383081a03bc0b980b6811b008c08a8d410036021c0bf803d03be08540118113022a09f404685052c660434c26812100021d940ca87890d5643ea086cfb51f5612c47d3408d842a02041038fb51f2605cc20680ee802b008c04e802f01b605d43ca810701b203840048109022a0234b1980cf002a056a085c10b021a044482780e320a5044604082070c7e3e82086cf3f01c63cea085ceb901c63afa00ac00b002903068b38f4b22c243f482d8ec3015f0194048c53703be0262046c08d229e45540c89146811b02348a684b12289023603f80e32285015602a806e80470024011406d80da042c08e8e10804700ac013801b0ff6008c34280350222008c06e802f095600dc2c2800b004a05a401180dd005e044425580370b0a002c0128ded003605940af95c68047041c086802b01b603640228111012202bc04e867d0046023406083931305043601580db01b201140888091015e027433e8023011a006c01387fb0331023615f817d019226c2011c02b00360244b1992a102c2027433e80dd0222011406d81b7035e048cacf82bf0b82208c0b2400d835200340d08023028e0a6c1aa8179011a3c5a057c09d0122037401781110956046c08680370cfa032c1ec9534812300bc0158027003602bc3fd8090823b062488340af81b2036c0708111020e3f4c0578035025a1612057c10701b6036407081111fa604c4037801b004e00ac3fd802f01ba12ac0228037023a066c00485c12c66521c05786c902aa146c385411d81ba00bc08884ab006e0114015801b023a121c0578160823b00dc0049326815f01a405780cb0239061e080813082230274013802b00361eac08882b5030e01bc02d86af0e2644220c3c111056a006c0178027193e00ac3d583a90dde1704098411982e62f3a088c13d004e006c06c802f020e55e464d81010299042e25887551c1901b670590f9050643f2006c00d0796061c8304045813a033c022405b81ba036c0178027003601b43ca8175026a326c09b4045813a01bc01a810b0232044406e80db005e12ac01b867d008a048c06b80090381007e00f805b0fc5070600d802f004e327c083963300d2536c0e095f9072605a47e941c1806a05a417740458232044406e802f095600dc00480452c6502c601c8ade808b041c08c810b01ba036406d800b0a5a05a40b2815b3062567a00fd0eb008a0a0c00f40ad82620e34377401983260062036c699026a0494254838d026d006604780ad1a8200640378055006e01b42ab8559026900660568107016235040048018833b1ddc09a40198cee0062003c67d212e0b24162910d218a033c00340ad9a8201bc0ce80ac835334ac6bb82831ae5062e0d48d648053062c0d28e36804700a401141bf805218e2001c33f000506f60149654812700a404940978052025a0dcc0291ef106c60148257000506b60148254809f013c001416d82da000a0d4c0291605069e0148734834300a410d419f805245a206fc02901bd066e01498d883330f140014193b046000a0c1c479000504ce0018029026505de00180291ebd05d60148503000505c60148f9c82df00a4711416b80523e5a0b2ce4d0005058e01492c682b700a4abf41599e1e000a0abc0293339055601488ba82a700a44de4151ad32000a0a6c029321d052e0148850828f00a4c4a41438052625a09fc02926f502a60548002826b564c0014131a5b2000a094cd930005049e0149430824b38c40014123875e000a08fc6fb0005041e38f8002820b00a458f410380522a8207fc029158103f60148cbe81f700a456140f980523102078c02911a903be014827881db00a454740eb80522992074c02914f5039e014836881c300a420440d7805209d206ac0291455034e0148bf081a300a458740cf8d62000a066c02916f5032e0148362819300a41d940c580522cfa061c0291681030637f8002817f00a45b540bd80522e6205dc029172d02e60148b9a816f00a461f40b5805230ba059c029165102c637e8002815b) (ReplayFast.packedGroup 6 0x15b404f80528027027404f80350b0a004c01e405f819602745a781a7013e150c0294049806a027404f806100be01242c2801300cd01be0b9864080cf35dc0b98b608093017c04e804300922cd2032c04f0c2a01ba02fc09d000a0a6403080432132634423095bb00bd01860218009011601f202fc08b14c5016e0048035018a03bc04e809f02e6530c0a280eb001200d406280ef02e605e46bb80b303061612019c043024a1c64366861523e1001604e8043000a00cc07580b307b605243854033800a027400480ef01a2051401a80c500b6530a002c035000a0e0404e806100be08641bc87bf0e72019453680330dc21b340d88b608067017c04e8009006a00cc10c81452b76530c04f807e80bf018404e804300be019c0248b0c80cf0024030805f00d201f404e83790f7e1f0439c880d00ce01bc30a805b0c8101bec15813480bf027402f8067813e05e202fc00900de01f4030809d00ce2c4c533805f00e3023c0b9406780e2019c53083790f7e1ce453888372c19019e004807d048e4b6c1a7807700ce06aa03bc3d905c24264cc88d3526663532038cb0d001201f45318067813e019a037c06100d70274032c043011501860048035013a032c0008af9160e105402f8a5f0292355c57e814f00e100061ab8d671aa219f46b1809f0eaa000469340058012027400280cb006a00ac5928b21020a2bec1ab8d6700b7027c0b94005805622bc58e8b2721320a8400240558012005cb6c404f82f21902026c1310056041c1e3804f029900ee015803500761632025c03915c1002e005806e808b048c0374043823e01ba020c039156100fe01c8a7e807b05cc6bb403180de00ac064402f86d603ba016cdad1e620b1c792402b80de061c1ca8101239a01bc080813d0159009e001814a804b000c09f401f82f63cc200bc01f002e05741ab82f5019634f200fc01701de007c012803501a9009617b88b7011e0a6c1bf87c1100a05cc2d4401f81de005c0ae8025006a007c14d837f0f82201404781a52905007e01a80d702ba005c0778143003e0312012c03501ae08640d0801f8baa3c4200bc01700860d4c17a801f019600d406b802d0492352a00fc04305ee0a6c1a982f50196354494b806f032603243338bf303320ac200ec16f156d006e00480ee801f1844007401782a606fc09580ee802b025c58483570185000697394bd24724efc02580010061003e8da854b28220092005c00b025200540078151003a022406e84ab027a171a00ac0c90346029a006c14d33220592005c11f001a4b9c06e800b2bba043c33f86690955002e383811f049e002c00691870a6a068c33d97bf21623a12006c11f230e068c8bf86808017002c01781932e120672005c0010036021401b96330cd600ac083803500de0274094867d002a005c950800b02c2048c0cc8133001a059a00bc09d00de0004013801702ee0acc1c98f4d0261005e000801b010a00dcb198015013a19f400f8a11002a19f40838017004605e40b9818a804700d407a401780d205541a699970e15005600180e680170274000801b010a00dc33e963302b2041c335802f004e326c411829705c63f4c1df800b0e1500060118001003601bc007c123010d000604e80090046044c08a804504fa005400b80650002419482f903b09624164b19867d01361414811803f205900060328023022a002402a80151a82005c01e801b010e0364022806104fa02340ef800122aa65a47da832721c20a1c0939097202e1dc42b84001802e008c08a80090002015400a8d4103be019401e801b013a021c0bf80db01b2018408980dd001e043410981210e5e03dc3b181732679003e0ef806f023e00bc00d8027193600acb19867d01361fec06785052542208c14b80810dba0b740078f851f260134537401780de00bc04e80dd002e016c25540178046045400a8109008a3a04000800900aa350401580d9005e006c0138c9b006a3b440308e590e5e1d8c3b981bb1cda027476384b11d8219f404d87fb052e04440938ebc802b0364011810900120154030803500ca00540208d2f002e038c31f818f1cae0864019821330ae1cba032c001005e006c0138c9b013a03743ca813702690186015817d034601ba02ac05500450056020802b008a008c000802f0036009c64d80350012005400b863f006605ec071807f013a042403096330cfa1fec0678505010e026c0d98297023e4a840328ee71f06077cbec406584260844040810b024e3be2030cfa51e8a084c07b4041802e008c00d8109022603cc13e806500aa021c035817f03223eb47648f5100c201042868121018e02ac99f406b9f523b0c8b090fd0a6e3d2c01e81df03020282032c015002e00ac0118001005e006c0138c9b006a02740048109022603cc06e80db2c6619f43fd80cf0a0a026c41182970dba0b743e1816100ee01ac7648065212901de79890f71d4e3e540ef80c7024e1dc47fd406b8a6e01ac76b8e891d2a396c345821303f901ae03286df2139019617e81790379005e04e800900460424089804504fa005c830903d1d06064482d96330cfa026c2829025205e00fe161803e802f09f403f80e320ae40e473e96330cfa1414810809b007e0b0c8154015805601140118001003600d404e8009022609f41f2807702c2005400b807f01c6415c7b88f0d030a))) (q (ReplayFast.packedGroup 5 0x240eb8039028a1f0440287bf0e7216a42d5807f2d81003600481d70072051415495bd03ba1efc1f2880b024a1b3434740078006004c0048003000e003c00b80450019003e0158009000e00fc001800f01d2051404e80cd055202e43339231036a3c9420a80350175003e004808f013a032c0038689001e06e40088045008e2a1c9188035215610545414011801200fc065815d00aa007c4da400f80560024047809d006a0d640078b83082a0162007c68906b2032c15481591ab1001e01580050006001c006cd8700060274065835500120a6c01a800101de02dc0478022800f002401a809d019600140038b83012610546b3400780120014154868902b200d4065800701de02ec078808f020e1a240ac8035015205fc0eb817302f242ac86280630b0a003ccc492a12182053407080a3238e42dc04c902e800f0aa41ac8d58800700140478035004a00b4006809d019e0d644848043006608640088655221a006454d816f02c6032c00182ed027600ac0548027012a06bc00382050b8a01340b64025805a0d64019803502ae359a003c009013a00cc0148e37006e0bdc0228006801b01ec3448033005a18dc047809d001a1b341ac817903565e449f6948d2822165c2c281570a2e1454bee806c801b0034047803b008a02740218637006600b41ac81790dca20c4406804f0c2a04c40a6816b33124432006c08f00760114016803306b205e4372883310621f6c406804f0c9208ec30a802d0d1200cc0ac813107ca588400680cb2d0a2da2006c6150262100c09a809d0086023c31b868927b200f401285850a9e1494006403d8c2a04d43448159005a00cc32a90c52bfe0aa400e8cf5151500ee019802d05ee0d640bc8d6f119500ce0478009013a00d410c8107019e00ec019841502e6022c03a403b801200d410c8071182900ce00482f5019600d410c802d06b200ac34481591ab20aa40478118805b023c00480d1005a02fc077809d019e032c1aa80350056056410c81ad005f05cc855402d801200d410c802b020e0344077808f025205cc0bc80d302b206b4862802521560294004809d00860d3c34480ef013e00d401581590e1608640d6817302f243142c280690a4a03b40cf94591d2a40bc33c91c903be06d40164005800a0a64009802f15f22c3484c81aa805f004c04e82f50196002406f8b15013e00d410c802382e6359a009c02b00b6001404e80490026027c017803d0306008c0bc8173006605c401d8d76807b00d414c803d14da56ec23098d116c100f60bc81730066530c1f281452d2a297a017c00900fa060c5974013801201240658035013a017c009802f1696) (q (ReplayFast.packedGroup 4 0x1f5c008873915da03940348cfa8013011404e80cf0006004c002801702f2003c00c95b90012185402788190fb6005441d801b2b7a01ac07d4015800a20ec05e40098006004cadc809d019e001409a86cd003e002400a80570179002609a809d019e0564001801300d2161400490eb003a33d40b5401f800a000c00395bd01f60d6402b401982f21efc3e08739101a019200bc3e5001f02740988615024a1b3406781590006004c0bc804f101e204c3dd873906f21b9416182c9218a020c6ff400b813a033c002801b02e603f2004c009001500360048116800f00240584005820e001c00291ad029200160048689002e0e040ac8035000a023c154800f01de000c00680ff02e6357a00bc009001e03bc0038003011e005c0a28035005602dc0bc80190b0a03e409780b4802f003c0158102801f00240838005000e003c0188045011e005c00f8079006a0d64553817902e62aa40d886cd0dca20cc41887db101a20ecb1e804e803f00d43448031008a001c002800f002e0564047810700120aa4344835900a20f9409287190d9a185400f805d15de012c00e802e803f002407a804102f235bc037401780d6001a007c003001e0012008c00903ae5bcc01c400f8012075c01c8145001e1b3409283e52d2220ea007c009011e075c01c814506f6) (ReplayFast.packedGroup 2 0x4780350062027400180130012002c0068173000a01cc065829b0001001604e80cf000a01ac003400d8042003a004c09d019e000c0098005001203f41ac800f07ca049407a86cd0fc2001404e80cf0006004c3dd95b906f6347c5df8cf50019003e002809d019e000c00980fd06b25b3441d8bbf0fa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39216 : (runProg 6 (evenMask 217) (s39216,get4 s39216 0) p39216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h84 h90 h107 h108 h114 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s39216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R Z7357 u28 28),(R u1 Z4 1)⟩,⟨Z695,(R Z4794 u90 90),Z695,Z695⟩,⟨(R u127 Z1594 127),(R (R Z5359 u53 53) u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),(R Z6816 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4050 u84 84),Z7515,(R Z188 u84 84)⟩,⟨(R u1 Z817 1),(R Z4929 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1752 114),(R (R Z5543 u29 29) u45 45),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6941,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4283 u45 45) u90 90),Z7711,(R u7 Z341 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5062 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z5745,Z1922,Z1922⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7066 u52 52),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z547,(R Z4559 u45 45),(R Z7832 u52 52),Z547⟩,⟨Z1341,(R Z5214 u45 45),Z1341,Z1341⟩,⟨Z2071,Z6715,Z2071,Z2071⟩,⟨Z3456,Z7216,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7404,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),(R Z4821 u29 29),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5395 u45 45) u90 90),Z1638,Z1638⟩,⟨(R u107 Z2432 107),Z6849,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z268,Z4115,(R Z7578 u28 28),Z268⟩,⟨(R u114 Z909 114),Z4953,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u107 Z1796 107),(R Z5594 u53 53),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,Z6985,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z389 1),(R Z4354 u53 53),(R Z7743 u28 28),(R u1 Z389 1)⟩,⟨(R Z1127 u118 118),(R Z5092 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7100,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z578,(R Z4658 u53 53),Z578,Z578⟩,⟨(R Z1389 u123 123),(R Z5250 u45 45),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2128 121),(R Z6738 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3512,(R Z7261 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7445 u28 28),(R u1 Z42 1)⟩,⟨Z770,Z4854,Z770,Z770⟩,⟨Z1657,(R Z5439 u53 53),Z1657,Z1657⟩,⟨(R (R Z2475 u46 46) u64 64),Z6887,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4158 u45 45) u84 84),(R Z7614 u108 108),Z297⟩,⟨Z969,Z4984,Z969,Z969⟩,⟨Z1836,(R Z5634 u53 53),Z1836,Z1836⟩,⟨Z2764,Z7011,Z2764,Z2764⟩⟩,⟨⟨Z456,Z4422,(R (R Z7768 u28 28) u52 52),Z456⟩,⟨(R u71 Z1167 71),(R Z5122 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R u61 Z6151 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z7143 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z629,Z4740,Z629,Z629⟩,⟨Z1476,(R Z5294 u53 53),Z1476,Z1476⟩,⟨(R u107 Z2228 107),Z6759,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3988 u90 90),(R Z7470 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R (R Z4905 u84 84) u90 90),Z797,Z797⟩,⟨Z1712,(R Z5509 u29 29),Z1712,Z1712⟩,⟨(R Z2505 u108 108),Z6919,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4215,(R Z7678 u108 108),(R u71 Z325 71)⟩,⟨Z1058,(R Z5017 u53 53),Z1058,Z1058⟩,⟨(R Z1868 u108 108),Z5688,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7042,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4474,(R Z7799 u108 108),(R Z491 u90 90)⟩,⟨(R Z1229 u84 84),(R (R Z5174 u53 53) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2033 56),(R u61 (R Z6495 u28 28) 61),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3422,(R (R Z7168 u52 52) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4771,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5333 u29 29) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2261,Z6788,Z2261,Z2261⟩,⟨Z3642,Z7326,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z7370,(R u1 Z12 1)⟩,⟨Z701,Z4800,Z701,Z701⟩,⟨Z1600,(R Z5366 u90 90),Z1600,Z1600⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4057 u90 90),(R Z7524 u28 28),(R Z192 u84 84)⟩,⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R (R Z5559 u29 29) u45 45),Z1756,Z1756⟩,⟨Z2613,(R Z6955 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z361 71),(R Z4296 u90 90),(R Z7716 u52 52),(R u71 Z361 71)⟩,⟨Z1103,(R Z5068 u84 84),Z1103,Z1103⟩,⟨Z1928,(R Z5766 u45 45),Z1928,Z1928⟩,⟨(R u126 Z3209 126),Z7073,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,(R Z4576 u53 53),(R Z7843 u108 108),Z553⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5227 u29 29) u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2079 u120 120),Z6719,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3471,Z7227,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨(R u71 Z739 71),(R Z4830 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,(R (R Z5408 u53 53) u90 90),Z1642,Z1642⟩,⟨(R u127 Z2437 127),(R Z6859 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z285,(R (R Z4126 u84 84) u90 90),Z7583,Z285⟩,⟨Z926,(R Z4962 u53 53),Z926,Z926⟩,⟨(R u107 Z1808 107),(R Z5604 u53 53),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2661 u123 123),(R Z6990 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4376 u29 29),(R Z7749 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R (R Z5102 u29 29) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u118 118),(R u61 (R Z5991 u28 28) 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3306 126),(R Z7116 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z586,(R Z4695 u53 53),Z586,Z586⟩,⟨(R Z1393 u123 123),Z5258,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6742,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3521,(R Z7268 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7449 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z777,Z4863,Z777,Z777⟩,⟨(R u1 Z1666 1),(R Z5446 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6894,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R Z7627 u108 108),(R u7 Z305 7)⟩,⟨Z982,Z4992,Z982,Z982⟩,⟨Z1845,(R Z5655 u45 45),Z1845,Z1845⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7018 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z462,(R Z4438 u45 45),Z7775,Z462⟩,⟨(R u71 Z1174 71),(R (R Z5130 u45 45) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R u61 Z6271 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,Z7147,Z3373,Z3373⟩⟩,⟨⟨Z641,(R Z4747 u53 53),Z641,Z641⟩,⟨Z1487,(R (R Z5313 u29 29) u90 90),Z1487,Z1487⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6765,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3577,Z7299,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R (R Z7484 u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z801,(R Z4911 u84 84),Z801,Z801⟩,⟨Z1734,(R (R Z5517 u29 29) u53 53),Z1734,Z1734⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6925,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R Z7689 u28 28),(R u71 Z329 71)⟩,⟨Z1067,(R (R Z5032 u45 45) u53 53),Z1067,Z1067⟩,⟨(R Z1893 u45 45),(R Z5709 u45 45),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2961 121),(R Z7049 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4484 u45 45),(R Z7810 u52 52),(R Z515 u43 43)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5193 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R u61 (R Z6551 u28 28) 61),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3428,Z7182,Z3428,Z3428⟩⟩,⟨⟨Z679,(R Z4776 u45 45),Z679,Z679⟩,⟨(R Z1578 u63 63),(R Z5340 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2326,Z6795,Z2326,Z2326⟩,⟨Z3651,Z7336,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z7381 u52 52),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R Z4809 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5374 u45 45) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),(R Z6835 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4067 u29 29),Z7532,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),(R Z4940 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5568 u29 29) u53 53),Z1765,Z1765⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6964,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4300 u53 53) u90 90),(R Z7727 u108 108),(R u71 Z365 71)⟩,⟨Z1110,(R (R Z5076 u84 84) u90 90),Z1110,Z1110⟩,⟨(R (R Z1948 u46 46) u54 54),Z5781,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z3247 127),(R Z7078 u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z561,(R Z4631 u45 45),(R (R Z7849 u52 52) u108 108),Z561⟩,⟨Z1370,Z5235,Z1370,Z1370⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6725,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3491,Z7241,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7421 u52 52),(R u65 Z34 65)⟩,⟨(R u71 Z746 71),Z4838,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R Z5419 u29 29),Z1649,Z1649⟩,⟨(R u127 Z2441 127),Z6866,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z289,(R (R Z4134 u29 29) u84 84),(R Z7592 u28 28),Z289⟩,⟨Z942,(R Z4969 u29 29),Z942,Z942⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨(R u114 Z2694 114),(R Z6996 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4392 u29 29) u45 45),(R (R Z7755 u28 28) u108 108),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5107 u29 29) u45 45) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u118 118),(R u61 Z6055 61),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3322,(R Z7124 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z595 u108 108),(R Z4716 u53 53),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1439,Z5270,Z1439,Z1439⟩,⟨Z2171,Z6749,Z2171,Z2171⟩,⟨Z3531,(R Z7276 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,Z7456,(R u65 Z67 65)⟩,⟨Z785,(R Z4878 u45 45),Z785,Z785⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6903,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z316 7),(R Z4191 u90 90),(R Z7639 u108 108),(R u7 Z316 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5000,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1851,Z5665,Z1851,Z1851⟩,⟨Z2863,(R Z7027 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z477,Z4443,(R Z7780 u52 52),Z477⟩,⟨Z1184,(R Z5146 u84 84),Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R u61 Z6359 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,(R Z7154 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z649,(R Z4755 u84 84),Z649,Z649⟩,⟨(R Z1497 u125 125),(R (R Z5319 u45 45) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2253,Z6772,Z2253,Z2253⟩,⟨Z3614,(R Z7303 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z157,Z4010,Z7496,Z157⟩,⟨Z805,(R (R Z4917 u53 53) u84 84),Z805,Z805⟩,⟨Z1739,(R (R Z5524 u29 29) u45 45),Z1739,Z1739⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R (R Z7695 u28 28) u52 52),(R u71 Z333 71)⟩,⟨Z1074,Z5040,Z1074,Z1074⟩,⟨Z1903,Z5715,Z1903,Z1903⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4500 u53 53),(R Z7814 u108 108),Z522⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2048,(R u61 Z6611 61),Z2048,Z2048⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩,⟨⟨Z683,(R Z4784 u90 90),Z683,Z683⟩,⟨(R u127 Z1583 127),(R Z5347 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2336,(R Z6802 u108 108),Z2336,Z2336⟩,⟨Z3663,Z7340,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7393 u52 52) u108 108),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R Z4815 u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R Z5380 u90 90),Z1633,Z1633⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6843 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4091 u45 45),(R Z7561 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,(R Z4945 u90 90),Z864,Z864⟩,⟨Z1788,Z5588,Z1788,Z1788⟩,⟨Z2645,(R Z6978 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z369 71),Z4330,(R (R Z7737 u28 28) u108 108),(R u71 Z369 71)⟩,⟨Z1119,(R (R Z5081 u84 84) u90 90),Z1119,Z1119⟩,⟨Z1954,(R Z5821 u45 45),Z1954,Z1954⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7085 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z573,(R Z4643 u45 45),Z573,Z573⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6733,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3503,(R Z7250 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7437,(R u1 Z38 1)⟩,⟨Z754,(R Z4845 u53 53),Z754,Z754⟩,⟨Z1653,Z5431,Z1653,Z1653⟩,⟨Z2459,(R Z6876 u52 52),Z2459,Z2459⟩⟩,⟨⟨Z293,(R Z4146 u84 84),Z7605,Z293⟩,⟨(R Z964 u84 84),(R Z4977 u29 29),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R Z5627 u45 45),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),Z7002,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z436,(R (R Z4407 u29 29) u53 53),(R (R Z7763 u28 28) u108 108),Z436⟩,⟨(R u71 Z1158 71),(R Z5115 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),(R u61 Z6111 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,(R (R Z7135 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5285 u45 45),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6754 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3563,Z7286,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,Z7463,(R u65 Z71 65)⟩,⟨Z791,(R Z4885 u53 53),Z791,Z791⟩,⟨(R u65 Z1701 65),(R Z5481 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u108 108),Z6912,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z4206,Z7667,(R u71 Z320 71)⟩,⟨Z1051,Z5010,Z1051,Z1051⟩,⟨Z1860,(R Z5680 u45 45),Z1860,Z1860⟩,⟨(R u127 Z2868 127),Z7037,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4456 u53 53),(R (R Z7792 u52 52) u108 108),(R Z487 u90 90)⟩,⟨(R u56 Z1200 56),(R Z5155 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2022 71),(R u61 Z6407 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3388,Z7162,Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4764 u53 53) u84 84),Z653,Z653⟩,⟨(R u126 Z1535 126),(R (R Z5328 u29 29) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2257,Z6780,Z2257,Z2257⟩,⟨Z3618,Z7313,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z4030,(R Z7508 u108 108),Z163⟩,⟨Z809,(R Z4923 u29 29),Z809,Z809⟩,⟨(R u114 Z1744 114),(R Z5530 u29 29),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2590 114),(R Z6936 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4267 u90 90),Z7705,(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1914,(R Z5730 u45 45),Z1914,Z1914⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7061,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4535,(R Z7827 u108 108),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5206 u90 90),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2057,(R u61 Z6679 61),Z2057,Z2057⟩,⟨Z3447,Z7203,Z3447,Z3447⟩⟩,⟨⟨Z687,(R Z4788 u90 90),Z687,Z687⟩,⟨(R u127 Z1589 127),(R Z5353 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2345 u125 125),Z6810,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3677,Z7347,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R (R Z7358 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z696,(R (R Z4795 u53 53) u90 90),Z696,Z696⟩,⟨(R u127 Z1595 127),(R Z5361 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z6818,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z189,(R Z4051 u84 84),Z7517,Z189⟩,⟨(R u1 Z823 1),Z4930,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5544 u29 29),Z1753,Z1753⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6942 u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4284 u45 45) u90 90),Z7712,(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,(R Z5761 u45 45),Z1923,Z1923⟩,⟨(R (R Z3123 u108 108) u122 122),Z7068,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z548,Z4562,(R Z7835 u52 52),Z548⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨Z2074,Z6716,Z2074,Z2074⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,Z7406,(R u65 Z27 65)⟩,⟨(R u7 Z725 7),(R (R Z4822 u29 29) u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R Z5398 u90 90),Z1639,Z1639⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6852 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨Z269,(R Z4123 u84 84),Z7580,Z269⟩,⟨(R (R Z911 u84 84) u90 90),Z4956,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5596,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,Z6986,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),(R Z4355 u53 53),(R (R Z7744 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R Z1128 u118 118),(R (R Z5094 u45 45) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,(R Z5848 u53 53),Z1963,Z1963⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7102,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z580,(R Z4659 u53 53),Z580,Z580⟩,⟨(R Z1390 u123 123),Z5251,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨Z3515,(R Z7263 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7446 u28 28),(R u1 Z43 1)⟩,⟨Z771,(R Z4855 u53 53),Z771,Z771⟩,⟨Z1658,Z5441,Z1658,Z1658⟩,⟨(R (R Z2477 u46 46) u64 64),Z6888,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4159 u45 45) u84 84),(R Z7616 u52 52),Z298⟩,⟨Z971,Z4986,Z971,Z971⟩,⟨(R Z1839 u52 52),Z5636,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7012 u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z457,Z4430,Z7769,Z457⟩,⟨(R u71 Z1169 71),(R (R Z5123 u53 53) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R (R u61 Z6155 61) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7144,Z3353,Z3353⟩⟩,⟨⟨Z631,Z4741,Z631,Z631⟩,⟨Z1481,Z5296,Z1481,Z1481⟩,⟨(R u107 Z2230 107),(R Z6760 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3570,Z7294,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R Z7472 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z798,(R (R Z4907 u29 29) u84 84),Z798,Z798⟩,⟨Z1713,(R Z5511 u29 29),Z1713,Z1713⟩,⟨(R Z2506 u108 108),Z6920,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4221 u45 45),(R Z7680 u52 52),(R u71 Z326 71)⟩,⟨Z1060,Z5019,Z1060,Z1060⟩,⟨(R Z1869 u108 108),(R Z5689 u53 53),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7043 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4481 u45 45),Z7800,(R Z492 u90 90)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5176 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2036 56),(R u61 Z6503 61),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3424,(R Z7169 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4772,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),(R (R Z5335 u29 29) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2262,(R Z6789 u108 108),Z2262,Z2262⟩,⟨Z3644,Z7332,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7377,(R u1 Z14 1)⟩,⟨Z702,Z4802,Z702,Z702⟩,⟨Z1606,(R Z5368 u90 90),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6831,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z194,(R Z4058 u90 90),(R Z7526 u28 28),Z194⟩,⟨(R u65 Z847 65),(R Z4937 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1757 114),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2632,(R Z6957 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4297 u53 53) u90 90),(R Z7721 u52 52),(R u71 Z362 71)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7074,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z555,Z4582,(R (R Z7844 u52 52) u108 108),Z555⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5228 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R Z2080 u120 120),Z6720,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3472,Z7231,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,Z7416,(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4831,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z5410 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6863,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z286,(R (R Z4127 u84 84) u90 90),(R Z7584 u108 108),Z286⟩,⟨Z928,Z4964,Z928,Z928⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R Z2663 u123 123),(R Z6993 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4379 u29 29),(R (R Z7750 u28 28) u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R (R Z5103 u29 29) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R u61 Z6011 61),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3317,(R Z7118 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z589,(R Z4696 u53 53),Z589,Z589⟩,⟨Z1426,(R Z5260 u45 45),Z1426,Z1426⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6743,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7451 u28 28) u52 52),(R u65 Z64 65)⟩,⟨Z779,(R Z4864 u53 53),Z779,Z779⟩,⟨(R u1 Z1672 1),(R Z5450 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6895,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z308 7),(R Z4171 u84 84),(R (R Z7628 u52 52) u108 108),(R u7 Z308 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4994 u45 45),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R Z2771 u125 125),Z7019,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z467,(R Z4439 u45 45),Z7776,Z467⟩,⟨(R u71 Z1175 71),(R Z5138 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R u61 Z6307 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,(R Z7148 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z644,Z4749,Z644,Z644⟩,⟨Z1490,(R Z5314 u90 90),Z1490,Z1490⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6766,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3579,Z7300,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R Z7488 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,(R (R Z4913 u45 45) u84 84),Z802,Z802⟩,⟨(R Z1735 u50 50),(R Z5519 u29 29),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6926,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4235,(R Z7690 u28 28),(R u71 Z330 71)⟩,⟨Z1070,(R Z5034 u45 45),Z1070,Z1070⟩,⟨Z1899,Z5710,Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7051 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4486,Z7811,(R Z517 u43 43)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2043,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2043,Z2043⟩,⟨Z3430,(R Z7186 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z680,Z4777,Z680,Z680⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5342 u90 90),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2328,(R Z6796 u28 28),Z2328,Z2328⟩,⟨Z3653,Z7337,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7384 u108 108),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4811,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5375 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2396,(R Z6837 u52 52),Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),(R Z4941 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1766,(R Z5570 u29 29),Z1766,Z1766⟩,⟨(R (R Z2638 u52 52) u59 59),Z6966,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4307 u90 90),(R (R Z7728 u52 52) u108 108),(R u71 Z366 71)⟩,⟨Z1113,(R (R Z5077 u84 84) u90 90),Z1113,Z1113⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5784 u53 53),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z3257 127),(R Z7080 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z564,(R (R Z4635 u45 45) u53 53),(R (R Z7851 u52 52) u108 108),Z564⟩,⟨Z1372,Z5237,Z1372,Z1372⟩,⟨(R u121 Z2115 121),(R Z6727 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3495,Z7243,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z7427,Z35⟩,⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z5424 u29 29),Z1650,Z1650⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6867 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z290,(R Z4138 u84 84),(R (R Z7593 u28 28) u108 108),Z290⟩,⟨Z954,(R (R Z4971 u29 29) u45 45),Z954,Z954⟩,⟨Z1822,(R Z5613 u53 53),Z1822,Z1822⟩,⟨(R u114 Z2695 114),(R (R Z6997 u28 28) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4394 u29 29),(R (R Z7757 u28 28) u52 52),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R (R Z5108 u29 29) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R u61 Z6059 61),Z1977,Z1977⟩,⟨Z3323,(R Z7126 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z596 u108 108),(R Z4733 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5272,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2180,Z6750,Z2180,Z2180⟩,⟨Z3533,(R Z7281 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R Z7457 u108 108),(R u65 Z68 65)⟩,⟨Z787,(R (R Z4879 u45 45) u53 53),Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z5465 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z6905,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z317 7),(R Z4199 u29 29),(R Z7641 u52 52),(R u7 Z317 7)⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨Z2864,(R Z7031 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z479,Z4451,(R Z7785 u52 52),Z479⟩,⟨Z1193,(R (R Z5149 u45 45) u84 84),Z1193,Z1193⟩,⟨(R u71 Z2018 71),(R u61 (R Z6363 u28 28) 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,(R Z7156 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z650,(R Z4758 u84 84),Z650,Z650⟩,⟨(R Z1498 u125 125),(R Z5320 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2254,Z6773,Z2254,Z2254⟩,⟨Z3615,(R Z7305 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,(R Z4018 u45 45),(R Z7497 u108 108),Z160⟩,⟨Z806,(R Z4919 u84 84),Z806,Z806⟩,⟨Z1740,(R Z5525 u29 29),Z1740,Z1740⟩,⟨(R u121 Z2550 121),Z6932,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,(R Z4255 u90 90),Z7697,Z334⟩,⟨Z1075,(R Z5047 u53 53),Z1075,Z1075⟩,⟨Z1905,(R Z5725 u45 45),Z1905,Z1905⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7057,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4522 u45 45),(R Z7821 u52 52),(R u107 Z523 107)⟩,⟨(R u121 Z1279 121),(R (R Z5200 u45 45) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2049 56),(R u61 Z6635 61),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3443,Z7197,Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R Z4785 u29 29) u90 90),Z684,Z684⟩,⟨Z1585,(R (R Z5348 u53 53) u90 90),Z1585,Z1585⟩,⟨Z2339,(R Z6804 u52 52),Z2339,Z2339⟩,⟨Z3665,(R Z7341 u52 52),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,Z7398,(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R Z4816 u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,(R (R Z5390 u45 45) u90 90),Z1634,Z1634⟩,⟨(R u107 Z2428 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4094,(R (R Z7562 u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z875,(R Z4947 u90 90),Z875,Z875⟩,⟨(R Z1790 u43 43),(R Z5590 u45 45),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2646,(R Z6980 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),(R Z4339 u45 45),(R (R Z7739 u28 28) u52 52),(R u71 Z370 71)⟩,⟨(R Z1124 u118 118),(R (R Z5086 u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1955,(R Z5830 u45 45),Z1955,Z1955⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7091 u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z574,(R Z4644 u45 45),Z574,Z574⟩,⟨Z1379,(R Z5243 u53 53),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6734,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7439,(R u1 Z39 1)⟩,⟨Z758,Z4847,Z758,Z758⟩,⟨Z1654,Z5433,Z1654,Z1654⟩,⟨Z2461,(R Z6878 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z294,(R Z4147 u84 84),Z7607,Z294⟩,⟨(R Z966 u84 84),Z4979,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,(R (R Z5628 u45 45) u53 53),Z1829,Z1829⟩,⟨Z2757,Z7003,Z2757,Z2757⟩⟩,⟨⟨Z440,(R (R Z4408 u29 29) u53 53),(R (R (R Z7764 u28 28) u52 52) u108 108),Z440⟩,⟨(R u71 Z1161 71),(R Z5117 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R u61 Z6119 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,Z7138,Z3337,Z3337⟩⟩,⟨⟨(R Z620 u29 29),(R Z4737 u29 29),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1445 u84 84),(R (R Z5288 u45 45) u53 53),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2187 u122 122),Z6755,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3564,(R Z7287 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3983,(R Z7464 u108 108),Z87⟩,⟨Z794,Z4887,Z794,Z794⟩,⟨(R u65 Z1703 65),(R (R Z5484 u45 45) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u108 108),(R Z6913 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),Z4208,Z7668,(R u71 Z321 71)⟩,⟨Z1053,(R Z5013 u45 45),Z1053,Z1053⟩,⟨Z1863,(R Z5682 u45 45),Z1863,Z1863⟩,⟨(R u127 Z2869 127),Z7038,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z488,Z4462,(R Z7793 u108 108),Z488⟩,⟨Z1203,(R (R Z5165 u45 45) u84 84),Z1203,Z1203⟩,⟨(R u71 Z2023 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3412,(R Z7163 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4766 u84 84),Z654,Z654⟩,⟨(R u126 Z1536 126),(R (R Z5329 u29 29) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2258,Z6782,Z2258,Z2258⟩,⟨Z3619,Z7314,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,(R Z4036 u53 53),(R Z7510 u52 52),Z164⟩,⟨Z810,Z4924,Z810,Z810⟩,⟨(R u114 Z1746 114),(R (R Z5534 u29 29) u45 45),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2596 114),Z6938,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4271 u90 90),Z7707,(R u7 Z338 7)⟩,⟨Z1082,(R Z5058 u84 84),Z1082,Z1082⟩,⟨Z1919,Z5733,Z1919,Z1919⟩,⟨Z3115,Z7062,Z3115,Z3115⟩⟩,⟨⟨(R u107 Z538 107),(R Z4539 u53 53),(R (R Z7828 u52 52) u108 108),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5209,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2061,(R u61 (R Z6683 u52 52) 61),Z2061,Z2061⟩,⟨Z3452,Z7204,Z3452,Z3452⟩⟩,⟨⟨Z689,(R Z4789 u90 90),Z689,Z689⟩,⟨Z1590,(R (R Z5355 u45 45) u90 90),Z1590,Z1590⟩,⟨(R Z2346 u125 125),Z6811,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3679,(R Z7349 u108 108),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R (R Z7360 u28 28) u52 52),(R u1 Z6 1)⟩,⟨Z699,(R Z4797 u90 90),Z699,Z699⟩,⟨(R u127 Z1597 127),(R Z5363 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2384 126),Z6822,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4054,(R Z7518 u108 108),(R Z190 u84 84)⟩,⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1754 114),(R (R Z5547 u29 29) u53 53),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z6944 u52 52),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4288 u90 90),Z7713,(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5065 u45 45) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R Z5763 u45 45),Z1924,Z1924⟩,⟨(R u126 Z3202 126),Z7069,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z550,Z4570,(R Z7837 u108 108),Z550⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5223 u29 29),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R Z2077 u120 120),Z6717,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3469,Z7222,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7407 u108 108),(R u65 Z28 65)⟩,⟨(R u71 Z733 71),(R Z4824 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R Z5399 u53 53) u90 90),Z1640,Z1640⟩,⟨(R u107 Z2434 107),Z6856,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z270,(R Z4124 u84 84),Z7581,Z270⟩,⟨Z917,(R Z4958 u45 45),Z917,Z917⟩,⟨(R u107 Z1802 107),Z5598,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,Z6987,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u53 53),(R (R Z7746 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨Z1965,(R Z5864 u53 53),Z1965,Z1965⟩,⟨(R u126 Z3302 126),(R Z7103 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,Z4666,Z583,Z583⟩,⟨(R Z1391 u123 123),Z5253,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2151,Z6740,Z2151,Z2151⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7447 u28 28),(R u1 Z44 1)⟩,⟨Z773,(R Z4860 u45 45),Z773,Z773⟩,⟨Z1659,Z5443,Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6891 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4162 u84 84),(R Z7623 u108 108),(R u7 Z302 7)⟩,⟨Z973,(R Z4987 u53 53),Z973,Z973⟩,⟨(R Z1843 u52 52),Z5645,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7016,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4431,Z7771,Z459⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R u61 Z6215 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7145,Z3357,Z3357⟩⟩,⟨⟨Z632,Z4744,Z632,Z632⟩,⟨Z1484,Z5305,Z1484,Z1484⟩,⟨(R u107 Z2233 107),(R Z6762 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3572,Z7295,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3994 u29 29),(R Z7479 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,(R Z4908 u84 84),Z799,Z799⟩,⟨Z1714,(R (R Z5513 u29 29) u45 45),Z1714,Z1714⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6922 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4223 u45 45),(R (R Z7683 u52 52) u108 108),(R u71 Z327 71)⟩,⟨Z1062,(R Z5029 u45 45),Z1062,Z1062⟩,⟨(R Z1870 u108 108),Z5691,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7044,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z493,(R Z4482 u45 45),(R Z7801 u52 52),Z493⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5185 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),(R u61 Z6515 61),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3425,Z7176,Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4773,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R (R (R Z5336 u29 29) u53 53) u90 90),Z1553,Z1553⟩,⟨Z2323,(R Z6791 u52 52),Z2323,Z2323⟩,⟨Z3645,(R Z7333 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7378,(R u1 Z15 1)⟩,⟨Z703,Z4803,Z703,Z703⟩,⟨Z1614,(R (R Z5369 u53 53) u90 90),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6832,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4059 u90 90),(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4938 u29 29) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1758 114),(R (R Z5564 u29 29) u45 45),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6960,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4298 u53 53) u90 90),(R Z7723 u108 108),(R u71 Z363 71)⟩,⟨Z1107,(R (R (R Z5074 u29 29) u84 84) u90 90),Z1107,Z1107⟩,⟨Z1937,(R Z5770 u53 53),Z1937,Z1937⟩,⟨(R u127 Z3245 127),Z7075,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z557,(R Z4621 u45 45),(R Z7845 u108 108),Z557⟩,⟨Z1368,(R (R Z5231 u29 29) u53 53),Z1368,Z1368⟩,⟨(R Z2081 u120 120),(R Z6721 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3473,(R Z7236 u52 52),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7418,(R u65 Z32 65)⟩,⟨(R u71 Z742 71),(R Z4834 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,(R (R Z5413 u53 53) u90 90),Z1644,Z1644⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6864,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z287,(R Z4130 u84 84),(R Z7586 u52 52),Z287⟩,⟨Z938,(R Z4966 u29 29),Z938,Z938⟩,⟨Z1818,(R Z5609 u45 45),Z1818,Z1818⟩,⟨(R Z2664 u123 123),(R Z6994 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4383 u29 29),(R (R Z7752 u28 28) u52 52),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R (R Z5104 u29 29) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u118 118),(R (R u61 Z6015 61) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩,⟨⟨Z593,Z4704,Z593,Z593⟩,⟨Z1427,Z5261,Z1427,Z1427⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6744 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3528,(R Z7274 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,Z7453,(R u65 Z65 65)⟩,⟨Z780,Z4866,Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z5456 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6896,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z309 7),(R Z4182 u84 84),(R Z7632 u52 52),(R u7 Z309 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z4995,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨Z2825,(R Z7020 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z470,(R Z4440 u45 45),Z7777,Z470⟩,⟨Z1177,(R (R Z5140 u45 45) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2012 71),(R u61 Z6331 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩,⟨⟨Z646,(R Z4751 u84 84),Z646,Z646⟩,⟨(R Z1495 u125 125),(R Z5315 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6767,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3611,Z7301,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z803,(R Z4914 u84 84),Z803,Z803⟩,⟨(R Z1736 u50 50),(R Z5521 u29 29),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 Z2544 121),Z6927,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4239 u53 53),(R Z7692 u28 28),(R u71 Z331 71)⟩,⟨Z1072,Z5037,Z1072,Z1072⟩,⟨Z1900,Z5712,Z1900,Z1900⟩,⟨(R u121 Z2963 121),Z7054,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4488,(R Z7812 u108 108),(R Z518 u43 43)⟩,⟨(R u121 Z1274 121),(R Z5196 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2044 56),(R u61 (R (R Z6563 u28 28) u52 52) 61),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3433,Z7191,Z3433,Z3433⟩⟩,⟨⟨Z681,(R Z4780 u53 53),Z681,Z681⟩,⟨Z1580,(R (R Z5344 u45 45) u90 90),Z1580,Z1580⟩,⟨Z2332,Z6799,Z2332,Z2332⟩,⟨Z3656,Z7338,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7385,(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z4813 u29 29),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5377 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2401,(R Z6840 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R Z7548 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),(R Z4942 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5579 u29 29),Z1771,Z1771⟩,⟨Z2642,(R Z6967 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z367 71),(R Z4308 u90 90),(R Z7729 u108 108),(R u71 Z367 71)⟩,⟨Z1114,(R (R Z5078 u84 84) u90 90),Z1114,Z1114⟩,⟨Z1951,(R Z5818 u45 45),Z1951,Z1951⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7082,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4636 u45 45) u53 53),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1373,(R Z5239 u45 45),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7244 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7434 u28 28),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),(R Z4841 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R (R Z5427 u29 29) u53 53),Z1651,Z1651⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6870 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z291,(R Z4139 u84 84),(R (R Z7595 u28 28) u52 52),Z291⟩,⟨Z958,(R Z4972 u29 29),Z958,Z958⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨Z2700,(R (R Z6999 u28 28) u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z430 65),(R Z4396 u29 29),(R (R Z7759 u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5111 u29 29) u53 53) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R u61 (R Z6063 u28 28) 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7132 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u108 108),Z4734,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5273 u53 53),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6751,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3545,(R Z7283 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u84 84),(R Z7459 u52 52),(R u65 Z69 65)⟩,⟨Z788,(R Z4881 u45 45),Z788,Z788⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6906,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z318 71),Z4201,(R (R Z7650 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R Z1044 u29 29),Z5005,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1856,(R Z5668 u53 53),Z1856,Z1856⟩,⟨(R u127 Z2865 127),(R (R Z7032 u52 52) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z481,(R Z4453 u53 53),(R Z7787 u108 108),Z481⟩,⟨(R u56 Z1195 56),(R Z5150 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2019 71),(R u61 Z6383 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,Z7157,Z3385,Z3385⟩⟩,⟨⟨Z651,(R (R Z4760 u45 45) u84 84),Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5325 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2255,(R Z6775 u108 108),Z2255,Z2255⟩,⟨Z3616,Z7307,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z4022,(R Z7499 u52 52),Z161⟩,⟨Z807,(R Z4921 u90 90),Z807,Z807⟩,⟨(R u114 Z1741 114),(R Z5527 u29 29),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u121 Z2551 121),Z6933,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4259 u29 29) u90 90),Z7698,(R u7 Z335 7)⟩,⟨Z1076,Z5049,Z1076,Z1076⟩,⟨Z1909,(R Z5727 u45 45),Z1909,Z1909⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z7058 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4523 u45 45),(R Z7823 u108 108),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),(R Z5201 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2050 56),(R (R u61 Z6639 61) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3445,(R Z7198 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z685,(R Z4786 u90 90),Z685,Z685⟩,⟨(R u127 Z1586 127),(R Z5350 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2342 u125 125),Z6807,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3672,Z7345,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,Z7400,(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R (R Z4818 u29 29) u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R (R Z5392 u45 45) u90 90),Z1635,Z1635⟩,⟨Z2429,(R (R Z6846 u28 28) u52 52),Z2429,Z2429⟩⟩,⟨⟨Z247,Z4103,(R Z7563 u108 108),Z247⟩,⟨(R Z887 u50 50),(R (R Z4948 u53 53) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1792,Z5591,Z1792,Z1792⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z386,Z4342,(R Z7741 u28 28),Z386⟩,⟨(R Z1125 u118 118),(R (R Z5088 u29 29) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,(R (R Z5833 u45 45) u53 53),Z1957,Z1957⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7096,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z575,Z4654,Z575,Z575⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6735,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3509,(R (R Z7253 u28 28) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7440 u108 108),(R u1 Z40 1)⟩,⟨Z762,(R Z4851 u45 45),Z762,Z762⟩,⟨Z1655,(R Z5435 u45 45),Z1655,Z1655⟩,⟨Z2463,(R (R Z6879 u52 52) u108 108),Z2463,Z2463⟩⟩,⟨⟨Z295,(R Z4150 u84 84),(R Z7608 u108 108),Z295⟩,⟨(R Z967 u84 84),Z4981,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5630 u45 45),Z1831,Z1831⟩,⟨Z2758,Z7004,Z2758,Z2758⟩⟩,⟨⟨Z452,(R Z4414 u29 29),(R (R Z7765 u28 28) u108 108),Z452⟩,⟨(R u71 Z1163 71),(R (R Z5119 u45 45) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R u61 Z6127 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,Z7140,Z3339,Z3339⟩⟩,⟨⟨(R Z621 u45 45),Z4738,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5290 u45 45),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6756,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3566,(R (R Z7288 u52 52) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,(R Z3985 u90 90),Z7467,Z88⟩,⟨Z795,(R Z4899 u53 53),Z795,Z795⟩,⟨(R u65 Z1704 65),(R Z5486 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u108 108),(R Z6915 u52 52),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R Z7671 u52 52),(R u71 Z322 71)⟩,⟨Z1054,Z5014,Z1054,Z1054⟩,⟨(R Z1865 u108 108),(R (R Z5683 u45 45) u53 53),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2874 u120 120),Z7039,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z489 u90 90),Z4463,(R Z7796 u52 52),(R Z489 u90 90)⟩,⟨Z1210,(R (R (R Z5168 u45 45) u53 53) u84 84),Z1210,Z1210⟩,⟨Z2030,(R u61 Z6431 61),Z2030,Z2030⟩,⟨Z3413,(R Z7165 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z657,(R Z4768 u90 90),Z657,Z657⟩,⟨(R u126 Z1541 126),(R (R Z5330 u29 29) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2259,(R Z6783 u28 28),Z2259,Z2259⟩,⟨Z3620,Z7320,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z182,Z4042,(R Z7512 u28 28),Z182⟩,⟨Z811,Z4925,Z811,Z811⟩,⟨Z1749,(R Z5535 u29 29),Z1749,Z1749⟩,⟨(R u114 Z2602 114),Z6939,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4274 u90 90),(R Z7708 u108 108),(R u7 Z339 7)⟩,⟨Z1088,(R (R Z5059 u29 29) u84 84),Z1088,Z1088⟩,⟨Z1920,(R Z5734 u53 53),Z1920,Z1920⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7063,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z540,Z4547,(R Z7829 u108 108),Z540⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5210,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2067,Z6713,Z2067,Z2067⟩,⟨Z3454,Z7208,Z3454,Z3454⟩⟩,⟨⟨Z692,(R (R Z4791 u45 45) u90 90),Z692,Z692⟩,⟨Z1591,(R Z5356 u90 90),Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6813,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3691,(R Z7355 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7364,(R u1 Z7 1)⟩,⟨Z700,(R Z4799 u29 29),Z700,Z700⟩,⟨(R u127 Z1598 127),(R (R Z5365 u45 45) u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),(R Z6825 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4055,(R Z7520 u52 52),(R Z191 u84 84)⟩,⟨(R u65 Z843 65),(R Z4933 u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1755 114),(R Z5549 u29 29),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6952,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4295 u90 90),(R Z7714 u108 108),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5066 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,(R (R Z5764 u45 45) u53 53),Z1925,Z1925⟩,⟨(R u126 Z3203 126),(R Z7072 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z551,(R Z4575 u53 53),(R (R Z7838 u52 52) u108 108),Z551⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5225 u29 29),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2078,Z6718,Z2078,Z2078⟩,⟨Z3470,(R Z7223 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,Z7412,(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z4828,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R Z5401 u90 90),Z1641,Z1641⟩,⟨(R u127 Z2435 127),Z6858,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z271,(R (R Z4125 u84 84) u90 90),Z7582,Z271⟩,⟨Z919,Z4959,Z919,Z919⟩,⟨(R u107 Z1805 107),(R Z5600 u45 45),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2660 u123 123),(R Z6988 u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u29 29),(R Z7747 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R Z5098 u53 53) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R u61 Z5987 61),Z1968,Z1968⟩,⟨(R u126 Z3303 126),(R Z7114 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,Z4667,Z584,Z584⟩,⟨(R Z1392 u123 123),Z5256,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6741,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7448 u28 28),(R u65 Z62 65)⟩,⟨Z774,Z4861,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z6893,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4163 u84 84),(R Z7625 u52 52),(R u7 Z304 7)⟩,⟨Z976,Z4989,Z976,Z976⟩,⟨(R Z1844 u52 52),(R Z5648 u53 53),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7017,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z460,Z4432,(R Z7772 u108 108),Z460⟩,⟨(R u71 Z1172 71),(R Z5127 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R u61 Z6247 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z7146,Z3372,Z3372⟩⟩,⟨⟨Z635,Z4746,Z635,Z635⟩,⟨Z1485,(R Z5308 u53 53),Z1485,Z1485⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6764,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3575,(R Z7297 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3996 u29 29),(R Z7481 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z800,(R Z4910 u84 84),Z800,Z800⟩,⟨Z1723,(R Z5514 u29 29),Z1723,Z1723⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6924,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4226,(R Z7684 u108 108),(R u71 Z328 71)⟩,⟨Z1064,(R Z5031 u45 45),Z1064,Z1064⟩,⟨Z1871,(R Z5703 u53 53),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7046,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z514,(R Z4483 u45 45),(R Z7808 u108 108),Z514⟩,⟨(R Z1232 u120 120),(R (R Z5188 u53 53) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2041,(R (R u61 Z6519 61) u108 108),Z2041,Z2041⟩,⟨Z3427,Z7181,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4774,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),(R (R Z5338 u29 29) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2325,Z6794,Z2325,Z2325⟩,⟨Z3647,Z7335,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7379 u108 108),(R u1 Z16 1)⟩,⟨Z704,(R Z4805 u45 45),Z704,Z704⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z6834,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4063,(R (R Z7529 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),(R Z4939 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R Z5567 u29 29),Z1760,Z1760⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6961 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4299 u53 53) u90 90),(R Z7725 u52 52),(R u71 Z364 71)⟩,⟨Z1108,(R (R Z5075 u84 84) u90 90),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),Z5772,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z3246 127),Z7077,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z559,(R Z4623 u45 45),(R Z7848 u52 52),Z559⟩,⟨Z1369,(R Z5233 u29 29),Z1369,Z1369⟩,⟨(R Z2082 u120 120),Z6724,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7419 u108 108),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z4836,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z5418 u29 29),Z1646,Z1646⟩,⟨(R u107 Z2440 107),(R Z6865 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z288,(R Z4132 u84 84),(R Z7590 u28 28),Z288⟩,⟨Z940,(R Z4967 u29 29),Z940,Z940⟩,⟨Z1819,Z5610,Z1819,Z1819⟩,⟨(R Z2665 u123 123),(R Z6995 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4391 u29 29) u45 45),(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R Z5105 u29 29) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u118 118),(R u61 Z6031 61),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3321,Z7121,Z3321,Z3321⟩⟩,⟨⟨(R Z594 u108 108),(R Z4715 u53 53),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1430,(R Z5269 u45 45),Z1430,Z1430⟩,⟨Z2167,(R Z6746 u52 52),Z2167,Z2167⟩,⟨Z3530,Z7275,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,Z7454,(R u65 Z66 65)⟩,⟨Z783,(R Z4876 u45 45),Z783,Z783⟩,⟨(R u65 Z1692 65),(R Z5460 u53 53),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,(R Z6897 u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z310 7),(R Z4183 u84 84),Z7636,(R u7 Z310 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4998 u53 53),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1850,(R Z5664 u45 45),Z1850,Z1850⟩,⟨(R u127 Z2862 127),(R Z7023 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z473,Z4442,(R Z7778 u108 108),Z473⟩,⟨Z1182,(R Z5141 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2013 71),(R (R u61 Z6335 61) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩,⟨⟨Z647,(R (R Z4752 u84 84) u90 90),Z647,Z647⟩,⟨(R Z1496 u125 125),(R Z5317 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6768,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3613,Z7302,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z4006,Z7494,Z141⟩,⟨Z804,(R Z4916 u84 84),Z804,Z804⟩,⟨(R Z1738 u50 50),(R Z5522 u29 29),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u121 Z2547 121),(R Z6928 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4247,(R (R Z7693 u28 28) u108 108),(R u71 Z332 71)⟩,⟨Z1073,(R Z5038 u53 53),Z1073,Z1073⟩,⟨Z1902,(R Z5713 u53 53),Z1902,Z1902⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7055,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R (R Z7813 u52 52) u108 108),(R Z519 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2047 56),(R u61 Z6583 61),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3437,(R Z7192 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z682,Z4782,Z682,Z682⟩,⟨Z1582,(R Z5345 u90 90),Z1582,Z1582⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,⟨Z3658,(R Z7339 u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7388 u108 108),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R Z4814 u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5378 u53 53) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z6841 u28 28),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4090 u45 45),(R Z7557 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,(R (R Z4944 u45 45) u90 90),Z859,Z859⟩,⟨(R Z1787 u43 43),(R (R Z5582 u29 29) u53 53),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2643,Z6976,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R Z7732 u52 52),(R u71 Z368 71)⟩,⟨Z1116,(R (R (R Z5080 u45 45) u84 84) u90 90),Z1116,Z1116⟩,⟨Z1952,(R (R Z5819 u45 45) u53 53),Z1952,Z1952⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7084,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4642 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3501,(R Z7246 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7436,(R u1 Z37 1)⟩,⟨(R u71 Z751 71),Z4842,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R Z5429 u29 29),Z1652,Z1652⟩,⟨Z2454,(R Z6874 u108 108),Z2454,Z2454⟩⟩,⟨⟨Z292,(R Z4142 u84 84),(R Z7601 u108 108),Z292⟩,⟨Z961,(R (R Z4975 u29 29) u53 53),Z961,Z961⟩,⟨Z1825,(R Z5625 u45 45),Z1825,Z1825⟩,⟨(R u114 Z2706 114),(R Z7000 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4403 u29 29),(R (R Z7761 u28 28) u52 52),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R (R Z5113 u29 29) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R u61 Z6083 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,(R (R Z7133 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z598 u108 108),(R Z4735 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1443 u90 90),Z5275,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6753,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3546,(R Z7285 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u84 84),Z7461,(R u65 Z70 65)⟩,⟨Z790,Z4884,Z790,Z790⟩,⟨(R u65 Z1700 65),(R Z5469 u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,Z6910,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z319 71),Z4203,Z7666,(R u71 Z319 71)⟩,⟨(R Z1046 u53 53),(R Z5008 u53 53),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z5670,Z1857,Z1857⟩,⟨(R u127 Z2866 127),(R Z7033 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z484,(R Z4455 u53 53),(R Z7789 u52 52),Z484⟩,⟨(R u56 Z1197 56),(R (R Z5153 u53 53) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2021 71),(R (R u61 Z6387 61) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4761 u84 84),Z652,Z652⟩,⟨(R u126 Z1530 126),(R (R Z5327 u29 29) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2256,Z6779,Z2256,Z2256⟩,⟨Z3617,Z7309,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z4024,Z7505,Z162⟩,⟨Z808,Z4922,Z808,Z808⟩,⟨Z1743,(R (R Z5528 u29 29) u53 53),Z1743,Z1743⟩,⟨(R u114 Z2589 114),Z6935,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R Z7701 u108 108),(R u7 Z336 7)⟩,⟨Z1077,(R Z5052 u53 53),Z1077,Z1077⟩,⟨Z1911,(R (R Z5728 u45 45) u53 53),Z1911,Z1911⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7060,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4526,(R Z7825 u52 52),(R u107 Z529 107)⟩,⟨(R Z1282 u90 90),(R Z5203 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2052,(R (R u61 Z6675 61) u108 108),Z2052,Z2052⟩,⟨Z3446,(R Z7200 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z686,(R Z4787 u90 90),Z686,Z686⟩,⟨(R u127 Z1588 127),(R Z5352 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2344 u125 125),(R Z6808 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3675,Z7346,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨(R u7 Z722 7),(R Z4819 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R (R (R Z5393 u45 45) u53 53) u90 90),Z1637,Z1637⟩,⟨(R u127 Z2430 127),(R Z6847 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z267,(R Z4107 u53 53),(R Z7566 u52 52),Z267⟩,⟨(R u114 Z897 114),(R Z4950 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u107 Z1793 107),Z5593,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2651,Z6984,Z2651,Z2651⟩⟩,⟨⟨Z387,(R Z4353 u53 53),(R Z7742 u28 28),Z387⟩,⟨(R Z1126 u118 118),(R Z5089 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1959,(R Z5843 u53 53),Z1959,Z1959⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7099,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z577,Z4655,Z577,Z577⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z6737,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3510,(R (R Z7255 u28 28) u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7442 u52 52),(R u1 Z41 1)⟩,⟨Z768,Z4852,Z768,Z768⟩,⟨Z1656,Z5436,Z1656,Z1656⟩,⟨Z2472,(R Z6883 u52 52),Z2472,Z2472⟩⟩,⟨⟨Z296,(R Z4151 u84 84),Z7613,Z296⟩,⟨(R Z968 u84 84),(R Z4983 u45 45),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨Z2761,(R Z7005 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z453,(R Z4415 u29 29),(R (R Z7766 u28 28) u52 52),Z453⟩,⟨(R u71 Z1165 71),(R Z5120 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R u61 (R Z6131 u28 28) 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R Z7141 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z628,Z4739,Z628,Z628⟩,⟨Z1475,Z5293,Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z6757,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3568,(R Z7290 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3986 u90 90),Z7469,(R u7 (R u1 Z89 1) 7)⟩,⟨Z796,(R Z4904 u84 84),Z796,Z796⟩,⟨Z1706,(R Z5490 u53 53),Z1706,Z1706⟩,⟨Z2504,Z6918,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z324 71),Z4214,(R Z7676 u52 52),(R u71 Z324 71)⟩,⟨Z1056,Z5016,Z1056,Z1056⟩,⟨(R Z1866 u108 108),(R Z5685 u45 45),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2888 56),Z7040,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z490 u90 90),Z4472,Z7798,(R Z490 u90 90)⟩,⟨Z1222,(R (R Z5170 u45 45) u84 84),Z1222,Z1222⟩,⟨Z2031,(R (R u61 Z6435 61) u108 108),Z2031,Z2031⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨Z663,Z4769,Z663,Z663⟩,⟨(R u126 Z1542 126),(R (R (R Z5332 u29 29) u45 45) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2260,Z6786,Z2260,Z2260⟩,⟨Z3633,Z7325,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z185,Z4044,Z7514,Z185⟩,⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1750 114),(R Z5540 u29 29),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6940,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4282 u45 45) u90 90),(R Z7710 u52 52),(R u7 Z340 7)⟩,⟨(R Z1097 u30 30),(R Z5061 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1921,Z5736,Z1921,Z1921⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7064 u108 108),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z546,(R Z4558 u45 45),(R Z7830 u52 52),Z546⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5212,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2069,Z6714,Z2069,Z2069⟩,⟨Z3455,(R Z7211 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z4792 u90 90),Z693,Z693⟩,⟨(R u127 Z1592 127),(R Z5358 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),(R Z6814 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3708,(R Z7356 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39216 ok39216)
