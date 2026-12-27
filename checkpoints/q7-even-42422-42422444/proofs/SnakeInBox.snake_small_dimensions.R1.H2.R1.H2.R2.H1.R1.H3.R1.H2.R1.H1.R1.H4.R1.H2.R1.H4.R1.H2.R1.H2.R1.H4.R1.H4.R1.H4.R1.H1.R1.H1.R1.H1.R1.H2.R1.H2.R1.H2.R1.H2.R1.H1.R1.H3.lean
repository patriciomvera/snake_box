import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644137080) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 136354475212896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478226456714) (lf 101165002588180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17248936159)) (node (node (lf 109960827576454) (lf 954848888546983964) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204227498147) (lf 1103496269726875696) (lf 129204227498147) (lf 129204227498147)) (node (lf 134155184283858) (lf 8191102054232423186464) (lf 134155184283858) (lf 134155184283858)) (lf 3211553)) (node (node (lf 5436219409) (lf 14227767336) (lf 5436219409) (lf 5436219409)) (node (lf 12416639155) (lf 720650713075810312) (lf 12416639155) (lf 12416639155)) (node (lf 14967070927) (lf 936857579513495620) (lf 14967070927) (lf 14967070927)) (lf 3211609)) (node (node (lf 50031738724379) (lf 7822284280641524072506) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 8781316788803793485836) (lf 5570617411) (lf 5570617411)) (lf 15638249672) (lf 837755301926486044))) (node (node (node (lf 1597573) (lf 15703801880) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 1103512759717183496) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 720658408315027478) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 112710479126669) (lf 1053942378832248860) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123788) (lf 1103512763877933126) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972287513) (lf 1071944679627096096) (lf 48933972287513) (lf 48933972287513)) (lf 3244331)) (node (node (lf 10134659219) (lf 12886310976) (lf 10134659219) (lf 10134659219)) (node (lf 172627285393450) (lf 8191102041038283653128) (lf 172627285393450) (lf 172627285393450)) (lf 141302345375905) (lf 3539297)) (node (node (lf 18143888236565) (lf 8265123235300205346880) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512067) (lf 738667309266403340) (lf 13490512067) (lf 13490512067)) (lf 131407411994831) (lf 100067101990966))) (node (node (node (lf 2483134469) (lf 954865381221548056) (lf 2483134469) (lf 2483134469)) (node (lf 11544076450) (lf 1103509462121775126) (lf 11544076450) (lf 11544076450)) (node (lf 1712209) (lf 101165136805910) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 253963) (lf 119857237147676) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 5903624711100845686792) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 7674638259462424887334) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 117108525670547) (lf 12885426228) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953510063) (lf 891787497708224520) (lf 12953510063) (lf 12953510063)) (lf 57731273252903) (lf 3416479)) (node (node (lf 121506840682637) (lf 9150593976835685220424) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 7453160227091591118868) (lf 57729259986953) (lf 57729259986953)) (lf 811091) (lf 1008906381149601846))) (node (node (node (lf 1122439) (lf 1035944469373550616) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1103475378334548006) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 828753601236353050) (lf 6107603027) (lf 6107603027)) (lf 3277079)) (node (node (lf 1433735) (lf 119852807651368) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 675614716802023432) (lf 3691421747) (lf 3691421747)) (node (lf 14832738461) (lf 8560226090190170095654) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 12282224791) (lf 1053947878135300150) (lf 12282224791) (lf 12282224791)) (node (lf 175926222913568) (lf 1044909887320686600) (lf 175926222913568) (lf 175926222913568)) (lf 1044962122311188646) (lf 13691346968)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (node (lf 114362699792520) (lf 8191075026037589147668) (lf 114362699792520) (lf 114362699792520)) (lf 1693419988264484952) (lf 14228217940)))) (node (node (node (node (lf 155655) (lf 819740897712504856) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 1103463281693196296) (lf 123708011454623) (lf 123708011454623)) (node (lf 121509793849485) (lf 999880487445495828) (lf 121509793849485) (lf 121509793849485)) (lf 17181819102)) (node (node (lf 614411) (lf 94568469397532) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 16443179076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967005383) (lf 792721501253402656) (lf 14967005383) (lf 14967005383)) (lf 3178789)) (node (node (lf 14026940557) (lf 1117012562409111592) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 6493992579054663139336) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 114355115524164) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 85232590957988797898440714) (lf 13691732026) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14161633475) (lf 693631312992616460) (lf 14161633475) (lf 14161633475)) (lf 131407411962027) (lf 11543830568))) (node (node (node (lf 1335435) (lf 116559775957016) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 134702523580428) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 6125057705276382412822) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 112711552835717) (lf 8265006121918684200988) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 134706147213400) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 747687704002871332) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 10403111059) (lf 14631141466) (lf 10403111059) (lf 10403111059)) (node (lf 12550824107) (lf 792708305771692040) (lf 12550824107) (lf 12550824107)) (lf 9445746397716005126304) (lf 3309935)) (node (node (lf 1279039888305635348) (lf 1053965470992695360) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15503843527) (lf 828753600296828940) (lf 15503843527) (lf 15503843527)) (lf 16040911023) (lf 119858311290970))) (node (node (node (lf 4630814725) (lf 128655745875992) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 134702523744288) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085573325) (lf 8191291199919214952470) (lf 123709085573325) (lf 123709085573325)) (lf 3211535)) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 828743704423596040) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 891813892429758502) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473729)) (node (node (lf 116558702747794) (lf 1008922871206674484) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581215) (lf 999873890375729160) (lf 1581215) (lf 1581215)) (lf 131407277777123) (lf 85770966892568)) (node (node (lf 8117288054694580748428) (lf 1008922878454530132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745221) (lf 828747003763834900) (lf 57730333745221) (lf 57730333745221)) (lf 2007251) (lf 981886982677020730))) (node (node (node (lf 1122313) (lf 14630469656) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 1103490771497566246) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 8191291202118238208026) (lf 14698586323) (lf 14698586323)) (lf 3490073)) (node (node (lf 1695919) (lf 112162400288808) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 6125012661583527231496) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393756454942) (lf 891809487940780080) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363)) (node (node (lf 48929945346069) (lf 1117004869988712502) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526433) (lf 6051198665889813790732) (lf 12953526433) (lf 12953526433)) (lf 8121032807) (lf 119856096296984)) (node (node (lf 10671579287) (lf 1053965472334872660) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 7674584206371291693076) (lf 1663051) (lf 1663051)) (lf 141303956185273) (lf 1008926172627337306)))) (node (node (node (node (lf 286739) (lf 128653329661976) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1103475376321282056) (lf 123708011454609) (lf 123708011454609)) (node (lf 990906280989769868) (lf 936830092259754004) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249018081)) (node (node (lf 1663115) (lf 11544002588) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 134705745166440) (lf 97318390292621) (lf 97318390292621)) (node (lf 14899888278) (lf 1044936279357980704) (lf 14899888278) (lf 14899888278)) (lf 3162407)) (node (node (lf 11879587985) (lf 16643981352) (lf 11879587985) (lf 11879587985)) (node (lf 828762948696850582) (lf 7674584199774221926408) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457315920) (lf 127550328864836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211615)) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (node (lf 11953868501719538221060) (lf 693631314334793740) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 130857656139946) (lf 116557292929064))) (node (node (node (lf 1597603) (lf 102258474123288) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1103478675661520916) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 6494001593950499291158) (lf 14966989007) (lf 14966989007)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 13691486236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 5903588682303826657288) (lf 7449468971) (lf 7449468971)) (node (lf 12691900407449987383320) (lf 7674638258362913259556) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3506485)) (node (node (lf 14161240211) (lf 12214255668) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 792708307113869320) (lf 12685107373) (lf 12685107373)) (lf 15504007363) (lf 3375481)) (node (node (lf 88521223397525) (lf 8265096218100487585864) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964805) (lf 8191264172823892541452) (lf 48933166964805) (lf 48933166964805)) (lf 7449747505) (lf 102263909990452))) (node (node (node (lf 10000375941) (lf 1117002666804314136) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1103478676735262756) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 720660607338283034) (lf 123709085556881) (lf 123709085556881)) (lf 3326223)) (node (node (lf 1187975) (lf 116559775957032) (lf 1187975) (lf 1187975)) (node (lf 4362477609) (lf 7674512142180183867400) (lf 4362477609) (lf 4362477609)) (node (lf 14832853205) (lf 999900283486847014) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 1237015) (lf 14630469684) (lf 1237015) (lf 1237015)) (node (lf 1532079) (lf 8560181037701221892104) (lf 1532079) (lf 1532079)) (lf 131407277777063) (lf 9060122648)) (node (node (lf 8117414157133615890572) (lf 1035947774753685594) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852041) (lf 693635712381304852) (lf 48933703852041) (lf 48933703852041)) (lf 1728691) (lf 1116998269764829248))) (node (node (node (lf 79791760533807327459983364) (lf 1035951066443415576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 1103512761730449446) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 7674584212968361459744) (lf 1728707) (lf 1728707)) (lf 3244315)) (node (node (lf 2214731789) (lf 12885426216) (lf 2214731789) (lf 2214731789)) (node (lf 837769598262853778) (lf 6051252706886319079432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321435) (lf 909823887658270768) (lf 15101321435) (lf 15101321435)) (lf 3244369)) (node (node (lf 18143619751945) (lf 119858981978166) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557105825) (lf 828743704692031500) (lf 106115557105825) (lf 106115557105825)) (lf 66527500754985) (lf 1138712)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 747678906567671828) (lf 120410416455883) (lf 120410416455883)) (lf 1153058410180968632) (lf 128657491288154)))) (node (node (node (node (lf 1106053) (lf 109955994943512) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 1103490769484300296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465227) (lf 6051252714582900473878) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 1206973497100812292) (lf 1008892084880834588) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511117) (lf 134706147213380) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287332425) (lf 7674737335355692335136) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 1204243) (lf 128655075672118) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 828753600028393480) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212113) (lf 999910174259609674) (lf 123710025212113) (lf 123710025212113)) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 13691781184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 720652910756888588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 1105960))) (node (node (node (lf 1409359877) (lf 426008) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1103509461987557396) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 792716002353086486) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 139271) (lf 116558702215196) (lf 139271) (lf 139271)) (node (lf 1450159) (lf 7674476113383164837896) (lf 1450159) (lf 1450159)) (node (lf 1558295504352788506) (lf 936838888352776228) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359035)) (node (node (lf 46731190542357) (lf 128655343173684) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 891813890416492552) (lf 12684992669) (lf 12684992669)) (lf 1053968771877191842) (lf 3506553)) (node (node (lf 121506572230805) (lf 8486484168583169130568) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874311) (lf 6051207677487115059220) (lf 57729796874311) (lf 57729796874311)) (lf 7047094321) (lf 837769595577647158))) (node (node (node (lf 73735) (lf 136353133035544) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 1103496268921569316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322190992) (lf 738675005847797786) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326229)) (node (node (lf 1302667) (lf 126455380754472) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 6051207670890045292552) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101305037) (lf 999890383050145830) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 10256632912558071889926) (lf 1916980) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864793395251757214) (lf 936823495189987336) (lf 864793395251757214) (lf 864793395251757214)) (lf 127008828350631) (lf 102263641554968)) (node (node (lf 6375612447) (lf 15436709990) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614601) (lf 720657308803399700) (lf 114912455614601) (lf 114912455614601)) (lf 8121147495) (lf 1008916276754251848))) (node (node (node (lf 110510650499205) (lf 1916952) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577880973322) (lf 1103509463463952426) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1744981) (lf 747685503637438496) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 3288473609) (lf 123158993305640) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 720650711733633032) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 936857586492899398) (lf 15101321375) (lf 15101321375)) (lf 3424597)) (node (node (lf 10330573015638421454868) (lf 123157516910646) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 7674512144379207122956) (lf 1597507) (lf 1597507)) (lf 66527500509225) (lf 85771235426332)) (node (node (lf 35736342732825) (lf 126458467762266) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 7674611227969055965204) (lf 129207314784459) (lf 129207314784459)) (lf 2007261) (lf 1117015861950873696))))) (node (node (node (node (node (lf 155653) (lf 85764591550488) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 136354877866086) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478159274122) (lf 1044936278552674324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105583)) (node (node (lf 106507) (lf 981870486713860124) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 134701986283568) (lf 129205167038635) (lf 129205167038635)) (node (lf 134154714497172) (lf 792721499911225376) (lf 134154714497172) (lf 134154714497172)) (lf 3244321)) (node (node (lf 9731940489) (lf 1008926169741606952) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 8560009900915381501960) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 108857557303364) (lf 1827023) (lf 1827023)) (lf 3227993)) (node (node (lf 50031738740763) (lf 8265006138411358617658) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 6493929530858903093260) (lf 13624729795) (lf 13624729795)) (lf 136355080093896) (lf 954848891969896476))) (node (node (node (lf 1204359) (lf 136347495235608) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1103463281961631756) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 720658409657204758) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 112711552868493) (lf 7084387479601361141788) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 1103509466014089296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426865689) (lf 6494001601647080685604) (lf 66526426865689) (lf 66526426865689)) (lf 3309867)) (node (node (lf 10403094675) (lf 13423181896) (lf 10403094675) (lf 10403094675)) (node (lf 172627285393434) (lf 8560036922513145774088) (lf 172627285393434) (lf 172627285393434)) (lf 1153045214564942032) (lf 3359079)) (node (node (lf 18143888236557) (lf 119859653066816) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893181639) (lf 7453223273088327909388) (lf 13893181639) (lf 13893181639)) (lf 16040943823) (lf 102266125246522))) (node (node (node (lf 4630618117) (lf 12482723864) (lf 4630618117) (lf 4630618117)) (node (lf 11074289796) (lf 1103509462390210586) (lf 11074289796) (lf 11074289796)) (node (lf 6510223433) (lf 1044936278686892054) (lf 6510223433) (lf 6510223433)) (lf 3293453)) (node (node (lf 385035) (lf 9150566931048665137180) (lf 385035) (lf 385035)) (node (lf 1433767) (lf 6051198663690790535176) (lf 1433767) (lf 1433767)) (node (lf 120410684874907) (lf 792724799788285990) (lf 120410684874907) (lf 120410684874907)) (lf 3375425)) (node (node (lf 117108525670533) (lf 13422362676) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953510047) (lf 909801896486141960) (lf 12953510047) (lf 12953510047)) (lf 65428391780423) (lf 3383707)) (node (node (lf 103914386137229) (lf 126457259802696) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852101) (lf 7674521155976508391444) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 1008906381418037302))) (node (node (node (lf 1237127) (lf 128657088217112) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 1103478676869480486) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107586627) (lf 747682205102555162) (lf 6107586627) (lf 6107586627)) (lf 3293463)) (node (node (lf 1695879) (lf 123151745187880) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8559964864919107715080) (lf 3959857203) (lf 3959857203)) (node (lf 8265136760400524181660) (lf 1044936280029069354) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342663)) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559225) (lf 5534689831825006821388) (lf 12953559225) (lf 12953559225)) (lf 1071984270166769830) (lf 116557292929048)) (node (node (lf 10805829783) (lf 9150566961834990714964) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476249747592) (lf 6125057704176870785044) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 206716307161192) (lf 1035944471588290644)))) (node (node (node (node (lf 155659) (lf 864776894657298456) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 1103469878763061256) (lf 106113677893777) (lf 106113677893777)) (node (lf 121510062301325) (lf 7674737328758622568468) (lf 121510062301325) (lf 121510062301325)) (lf 2105593)) (node (node (lf 1155211) (lf 864785696924631068) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 134703463465030) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161600663) (lf 101165807730720) (lf 14161600663) (lf 14161600663)) (lf 3195173)) (node (node (lf 10805715081) (lf 15033172008) (lf 10805715081) (lf 10805715081)) (node (lf 12282388647) (lf 828752500516749320) (lf 12282388647) (lf 12282388647)) (node (lf 53332690018337) (lf 999913472794427460) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 116560715481146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (lf 131407411765419) (lf 9060122664))) (node (node (node (lf 1597579) (lf 123156845821976) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 1103509461450686476) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 6493992586751244533782) (lf 7449862223) (lf 7449862223)) (lf 3547567)) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 1103512766159634536) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 8560036937906308562980) (lf 66526426767385) (lf 66526426767385)) (lf 3375413)) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 7305703361494888349704) (lf 12550824091) (lf 12550824091)) (lf 1153045214564843680) (lf 3457393)) (node (node (lf 1279039888305635340) (lf 15705047104) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486430125394151096454) (lf 7674593209172499939340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1076488969238724782) (lf 123156846174304))) (node (node (node (lf 9463472261) (lf 954873077803057176) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1103509462792863776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573321) (lf 1044917583902081046) (lf 123709085573321) (lf 123709085573321)) (lf 3244303)) (node (node (lf 647215) (lf 15704752156) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 666607516205088776) (lf 35737416622121) (lf 35737416622121)) (node (lf 990912328639266970) (lf 909828290939273254) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506497)) (node (node (lf 116558232961156) (lf 14227767348) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550856879) (lf 1044909887320522760) (lf 12550856879) (lf 12550856879)) (lf 128108608643271) (lf 85771235328024)) (node (node (lf 8117414157133615939732) (lf 14228750420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166948361) (lf 693635711039127572) (lf 48933166948361) (lf 48933166948361)) (lf 2007219) (lf 1008908580441292858))) (node (node (node (lf 40134926016521) (lf 1035947767908483096) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 1103496269055787046) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 6125057710773940551712) (lf 14295916739) (lf 14295916739)) (lf 3522841)) (node (node (lf 7600842271574581133446) (lf 12214255656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 6493947543058389352456) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 96762929381424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342667)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460897) (lf 6124985642184786214924) (lf 12953460897) (lf 12953460897)) (lf 7047274569) (lf 123151744958471)) (node (node (lf 1302683) (lf 9150593983432754987092) (lf 1302683) (lf 1302683)) (node (lf 1486230763019452426) (lf 738671708655091732) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 140754200461544) (lf 14630871130)))) (node (node (node (node (lf 548883) (lf 11543052312) (lf 548883) (lf 548883)) (node (lf 864779649745649808) (lf 1103478674856214536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120960038027404) (lf 8191291198819703324692) (lf 120960038027404) (lf 120960038027404)) (lf 17249018049)) (node (node (lf 1155085) (lf 128654404452380) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 134706147819630) (lf 95119232770189) (lf 95119232770189)) (node (lf 14094483606) (lf 936836688792551456) (lf 14094483606) (lf 14094483606)) (lf 3211559)) (node (node (lf 14027071633) (lf 116559775957044) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 738665111585325064) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457250336) (lf 936857580050448454) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277151)) (node (node (lf 120407060603027) (lf 136351925076026) (lf 120407060603027) (lf 120407060603027)) (node (lf 1459212463588810756) (lf 6051252709085342334988) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 130857655943338) (lf 116557561364520))) (node (node (node (lf 7158066364012550996100) (lf 105557411659800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 134702523645972) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 828753600967917590) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 7527046286980976582794) (lf 128656551936028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 6051162634893771505672) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 792723700276658212) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 1035927976698888244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 8560081958509419560968) (lf 12685107357) (lf 12685107357)) (lf 15504007331) (lf 3408249)) (node (node (lf 88521223397517) (lf 116561655005256) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259987013) (lf 8191291194421656813580) (lf 57729259987013) (lf 57729259987013)) (lf 860241) (lf 116557292929076))) (node (node (node (lf 11074117765) (lf 123158993305624) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 134702523777060) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085524113) (lf 7305631313796454940698) (lf 123709085524113) (lf 123709085524113)) (lf 3178773)) (node (node (lf 1302673) (lf 119858310889512) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 666607517547266056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853197) (lf 1044936279760633894) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 30238650343447) (lf 1117012562409111604) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532063) (lf 7674755336560062316552) (lf 1532063) (lf 1532063)) (lf 128108608413863) (lf 9328558104)) (node (node (lf 1302559) (lf 128657491853402) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 6125039689778361270292) (lf 57729796874249) (lf 57729796874249)) (lf 134155586912434) (lf 112163608395783))) (node (node (node (lf 79791760605864921497911300) (lf 128657893621784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1103478677137915946) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 738678305724858400) (lf 1728659) (lf 1728659)) (lf 3326235)) (node (node (lf 3288473613) (lf 13422362664) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 6125039683181291503624) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 8560226095687728234544) (lf 15101321435) (lf 15101321435)) (lf 3260753)) (node (node (lf 48930482233365) (lf 8486484158687564480566) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288670369) (lf 666609715228344332) (lf 106115288670369) (lf 106115288670369)) (lf 8121032777) (lf 126452897726488)) (node (node (lf 1826975) (lf 123159932829786) (lf 1826975) (lf 1826975)) (node (lf 129206509478091) (lf 7305658332095684329492) (lf 129206509478091) (lf 129206509478091)) (lf 2105589) (lf 128657491320922)))) (node (node (node (node (lf 1138821) (lf 116553870016536) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 1103496267042521096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465223) (lf 6125039690877872898070) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 1206980094371930122) (lf 10469408796) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103915460010125) (lf 1103496271203270726) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 891800693055733792) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 1543675923) (lf 12483657786) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 7305658325498614562824) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490641) (lf 999913472794493008) (lf 141302345490641) (lf 141302345490641)) (lf 3440993)) (node (node (lf 8043618172539944263818) (lf 8265096213702441074752) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12027736542807803314182) (lf 7305631306099873546252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449927727) (lf 1138728))) (node (node (node (lf 2483101701) (lf 12214255640) (lf 2483101701) (lf 2483101701)) (node (lf 10773132748219717271556) (lf 1103512760522489876) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14966972615) (lf 7305703369191469744150) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 253969) (lf 1053958871506911260) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 630578720528236552) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350171) (lf 8560226089090658467876) (lf 122610379350171) (lf 122610379350171)) (lf 3391803)) (node (node (lf 46732801155093) (lf 954868679756480564) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953542831) (lf 936849886690279432) (lf 12953542831) (lf 12953542831)) (lf 1892455) (lf 3539321)) (node (node (lf 88521223348365) (lf 9150566955237920948296) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 6124994653782087483412) (lf 44535120453641) (lf 44535120453641)) (lf 1657385142991847472) (lf 954863185621057590))) (node (node (node (lf 188423) (lf 981901273039798296) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 134701180977188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1008921229322158224) (lf 7453223280784909303834) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162391)) (node (node (lf 1433739) (lf 15704883240) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 6124994647185017716744) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304989) (lf 909818390100131878) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 10256632915856673923078) (lf 16643981364) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581121) (lf 8191291192222633558024) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 102263909990424)) (node (node (lf 2080595991) (lf 1917132) (lf 2080595991) (lf 2080595991)) (node (lf 128106595147913) (lf 7305631310497920057364) (lf 128106595147913) (lf 128106595147913)) (lf 8121147447) (lf 13422911560))) (node (node (node (lf 79174032212100) (lf 16643981336) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082665643) (lf 134702523875376) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972254741) (lf 7453232291282698944544) (lf 48933972254741) (lf 48933972254741)) (lf 3490077)) (node (node (lf 5435957257) (lf 1671208) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362289702) (lf 7305631303900850290696) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101321423) (lf 1044943977549987910) (lf 15101321423) (lf 15101321423)) (lf 3490133)) (node (node (lf 10330573015638421438472) (lf 126456051843126) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4765294659) (lf 666609716570521612) (lf 4765294659) (lf 4765294659)) (lf 136904835915977) (lf 85770967089180)) (node (node (lf 53328528777241) (lf 15705260122) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 792714902841458708) (lf 129207314768067) (lf 129207314768067)) (lf 2007229) (lf 15435874315))))) (node (node (node (node (node (lf 286725) (lf 94568469200920) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 16644915320) (lf 106113677910173) (lf 106113677910173)) (node (lf 121510062301387) (lf 891794094777991188) (lf 121510062301387) (lf 121510062301387)) (lf 2105567)) (node (node (lf 221195) (lf 1008892084880736284) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 1103509463866605616) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653364884) (lf 7305703374689027883040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277089)) (node (node (lf 10805715085) (lf 14630469672) (lf 10805715085) (lf 10805715085)) (node (lf 12416639143) (lf 8781370829800298774536) (lf 12416639143) (lf 12416639143)) (node (lf 1826975) (lf 1044943972181000260) (lf 1826975) (lf 1826975)) (lf 3277145)) (node (node (lf 85231410240267290920763402) (lf 105565599039546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 6125012663782550487052) (lf 14161600707) (lf 14161600707)) (lf 16644907208) (lf 954848892238331932))) (node (node (node (lf 1335431) (lf 11543150616) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1103473177566429196) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 8560009908611962896406) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 95118293049477) (lf 7822257242551085383708) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580074636) (lf 1103512764549021776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769417) (lf 828753601907441700) (lf 66526963769417) (lf 66526963769417)) (lf 3326251)) (node (node (lf 12013707411) (lf 1671340) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 6494019600652427411464) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1013431976714698912) (lf 3211631)) (node (node (lf 15944730714125) (lf 9150566950839874437184) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503794375) (lf 7674584201973245181964) (lf 15503794375) (lf 15503794375)) (lf 16040943791) (lf 13691617419))) (node (node (node (lf 2483200005) (lf 954868679756480536) (lf 2483200005) (lf 2483200005)) (node (lf 11544076420) (lf 1103472079396962336) (lf 11544076420) (lf 11544076420)) (node (lf 12396644407632502259728) (lf 909809594007109654) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326221)) (node (node (lf 385031) (lf 123155772080156) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 6124985639985762959368) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 8560081975002093977638) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408193)) (node (node (lf 85771907383428) (lf 1671220) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581239) (lf 936823494653018120) (lf 1581239) (lf 1581239)) (lf 61029808136231) (lf 85771235328007)) (node (node (lf 121506572181645) (lf 15705112648) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 675621313871790100) (lf 57729796874309) (lf 57729796874309)) (lf 1666396739890462770) (lf 12214951990))) (node (node (node (lf 1368199) (lf 1117009263874179096) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 134702523793446) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 747682206444732442) (lf 6107586579) (lf 6107586579)) (lf 3326231)) (node (node (lf 1433759) (lf 426024) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 5903651732698609958920) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 101166881636400) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 18143619768341) (lf 13691699254) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559201) (lf 5682263784414951669772) (lf 12953559201) (lf 12953559201)) (lf 1071983720075411622) (lf 116557561364504)) (node (node (lf 1319071) (lf 123159530176596) (lf 1319071) (lf 1319071)) (node (lf 127556839325832) (lf 6493992585651732906004) (lf 127556839325832) (lf 127556839325832)) (lf 206716307161176) (lf 128657088667732)))) (node (node (node (node (lf 286731) (lf 981870486713761816) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 1103472077786349576) (lf 123705863938193) (lf 123705863938193)) (node (lf 120960239378634) (lf 909808494495481876) (lf 120960239378634) (lf 120960239378634)) (lf 2105569)) (node (node (lf 1269899) (lf 954857689472204828) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 134704134553680) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907031) (lf 891813892027105312) (lf 14966907031) (lf 14966907031)) (lf 3227941)) (node (node (lf 11879456905) (lf 15435874344) (lf 11879456905) (lf 11879456905)) (node (lf 12282388631) (lf 738665110243147784) (lf 12282388631) (lf 12282388631)) (node (lf 53332689952801) (lf 1044949469739221060) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 102815008792731) (lf 8265123232001670463546) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953868501719538221060) (lf 7453178237092054122508) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 129207851638955) (lf 105562176487464))) (node (node (node (lf 1335443) (lf 1409048) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1103512759985618956) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 7674584207470803320854) (lf 14027448523) (lf 14027448523)) (lf 3383707)) (node (node (lf 6346382602072256233604) (lf 1053947876390469660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 5460866824533992112136) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210304249880) (lf 828759099465662500) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391797)) (node (node (lf 14161207443) (lf 1917100) (lf 14161207443) (lf 14161207443)) (node (lf 12550758555) (lf 7453277314084833198088) (lf 12550758555) (lf 12550758555)) (lf 1153045214430625952) (lf 3359091)) (node (node (lf 1279038238836817932) (lf 136352327729216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 747674509863337996) (lf 1646665) (lf 1646665)) (lf 7449944145) (lf 136350985707640))) (node (node (node (lf 10000343173) (lf 1008916274136809496) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1103473179177041956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556937) (lf 6125039693076896153626) (lf 123709085556937) (lf 123709085556937)) (lf 3260687)) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 7305577260705321746440) (lf 4362477615) (lf 4362477615)) (node (lf 999919527894007962) (lf 936849888703545382) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522881)) (node (node (lf 954848892909928580) (lf 1117009263874179124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856863) (lf 7674737322161552801800) (lf 12550856863) (lf 12550856863)) (lf 128108608643239) (lf 9060024344)) (node (node (lf 8117414157133615939724) (lf 1117009269511618644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 7305604288900155785236) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 900825487650652224))) (node (node (node (lf 40134926082057) (lf 1117012562409111576) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 134701315194918) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916691) (lf 6493992592248802672672) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 1187857) (lf 128655074705448) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 693629113969360904) (lf 12550824099) (lf 12550824099)) (node (lf 1576312652513787934) (lf 999895880608284720) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3178833)) (node (node (lf 48930482233367) (lf 1053958873251741750) (lf 48930482233367) (lf 48930482233367)) (node (lf 17248559265) (lf 6272559594774731063308) (lf 17248559265) (lf 17248559265)) (lf 7047274537) (lf 123154362794008)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (node (lf 1486237360290619402) (lf 6494001592850987663380) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140754200461496) (lf 1035947770123173978)))) (node (node (node (node (lf 548899) (lf 3489988632) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 134702523547656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120960239378572) (lf 8560226080294565445652) (lf 120960239378572) (lf 120960239378572)) (lf 17248821441)) (node (node (lf 9887580933094851559428) (lf 864776894657495068) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 16442392644) (lf 103915728511141) (lf 103915728511141)) (node (lf 14899789974) (lf 87966836359200) (lf 14899789974) (lf 14899789974)) (lf 3227943)) (node (node (lf 14027202705) (lf 1409076) (lf 14027202705) (lf 14027202705)) (node (lf 12886417590) (lf 8560027915313891016712) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738332016672) (lf 8560226107782356140102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3318163)) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 6493974566855176880140) (lf 1630279) (lf 1630279)) (lf 129207784521898) (lf 123151745089543))) (node (node (node (lf 1089541) (lf 119852807651352) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1103490770289606676) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 7674593214670058078230) (lf 13893198023) (lf 13893198023)) (lf 3260681)) (node (node (lf 7527046286980775231620) (lf 8043735265026314502172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 6124949611188743929864) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 8560081973902582349860) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 1220629) (lf 864793387331960884) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 8781442887394336833544) (lf 12953559213) (lf 12953559213)) (lf 15772442819) (lf 3424633)) (node (node (lf 86322065875085) (lf 9150539933640156676168) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 5682272796012252938260) (lf 40136939708425) (lf 40136939708425)) (lf 860209) (lf 116557561364532))) (node (node (node (lf 11074183301) (lf 1671192) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 134701180813348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322191048) (lf 7674566195271317061658) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195157)) (node (node (lf 1433745) (lf 123156845821992) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 5682272789415183171592) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 1071957877524906022) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 84022336846697872777953286) (lf 15033172020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499311) (lf 909801897425715208) (lf 1499311) (lf 1499311)) (lf 131407143526599) (lf 100064618266648)) (node (node (lf 2214846491) (lf 15034056800) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 6493974571253223391252) (lf 57730333745161) (lf 57730333745161)) (lf 2040053) (lf 954873081225707592))) (node (node (node (lf 79791760605869319544422404) (lf 1117015860944044056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994520702000933650442) (lf 134701583466538) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569923) (lf 6494001599448057430048) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 5435957261) (lf 116561923440680) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 6493974564656153624584) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321423) (lf 114361557975108) (lf 15101321423) (lf 15101321423)) (lf 3342673)) (node (node (lf 48929945329673) (lf 1053962171786674230) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197630113) (lf 7305577262904345001996) (lf 141300197630113) (lf 141300197630113)) (lf 8121032745) (lf 15704612888)) (node (node (lf 1318945) (lf 8486511200076538052698) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 7674593213570546450452) (lf 120410282221763) (lf 120410282221763)) (lf 2105565) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 123151745089560) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 134699301928968) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6376005711) (lf 6493974572352735019030) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 95117487743109) (lf 1116978477548339228) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580123812) (lf 134703462678598) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332287332377) (lf 936836689329520672) (lf 53332287332377) (lf 53332287332377)) (lf 3162411)) (node (node (lf 1812111379) (lf 954868685662224448) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 7674593206973476683784) (lf 16644571321) (lf 16644571321)) (node (lf 123710025113761) (lf 1044949469739286608) (lf 123710025113761) (lf 123710025113761)) (lf 3490145)) (node (node (lf 8043618172539877081226) (lf 116561118134336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027736546106405347334) (lf 7674566187574735667212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1648378493358686254) (lf 15704612904))) (node (node (node (lf 4630585349) (lf 128655074705432) (lf 4630585349) (lf 4630585349)) (node (lf 1315073083908046852) (lf 1103469879702585366) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16040714439) (lf 7674638250666331865110) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 385041) (lf 9150539909450900865052) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 5534689829625983565832) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 828755801064947750) (lf 121510733373595) (lf 121510733373595)) (lf 3440955)) (node (node (lf 46732801187861) (lf 981890277923356724) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953542815) (lf 101164197281800) (lf 12953542815) (lf 12953542815)) (lf 61029942616135) (lf 3187075)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (node (lf 57730333745223) (lf 6493929535256949604372) (lf 57730333745223) (lf 57730333745223)) (lf 974931) (lf 954863185889493046))) (node (node (node (lf 319495) (lf 1008922871206674456) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1103509463061299236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229187940496) (lf 7674584209669826576410) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211543)) (node (node (lf 1695883) (lf 102258474123304) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 6493929528659879837704) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832804045) (lf 936839987864404006) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 102266795671606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369008) (lf 8560226073697495678984) (lf 21475369008) (lf 21475369008)) (lf 1071984270166999238) (lf 109960223064088)) (node (node (lf 6375596059) (lf 16644669560) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035209) (lf 7674566191972782178324) (lf 128107132035209) (lf 128107132035209)) (lf 7986798647) (lf 116561923891284))) (node (node (node (lf 900799099506311300) (lf 85765396955164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 134701986119728) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531272257522515988) (lf 7674593220167616217120) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522845)) (node (node (lf 3288604689) (lf 136353133035560) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362289686) (lf 7453205256490795139080) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14967070927) (lf 1044949475108126800) (lf 14967070927) (lf 14967070927)) (lf 3539285)) (node (node (lf 1269787) (lf 15704965174) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8191020978444014092300) (lf 5033730115) (lf 5033730115)) (lf 136355080093896) (lf 85771235524636)) (node (node (lf 53330676293661) (lf 136354072559706) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 7674638249566820237332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1810621) (lf 15436177510))))) (node (node (node (node (node (lf 548869) (lf 85765396856856) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 1103458883646619656) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082829) (lf 936830091722784788) (lf 114912724082829) (lf 114912724082829)) (lf 1958111)) (node (node (lf 352267) (lf 128653329760284) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 1103512762401538096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134155184283796) (lf 7674638256163890004000) (lf 134155184283796) (lf 134155184283796)) (lf 3326241)) (node (node (lf 11879456909) (lf 1035947767908483112) (lf 11879456909) (lf 11879456909)) (node (lf 12416639127) (lf 6125057697579801018376) (lf 12416639127) (lf 12416639127)) (node (lf 1843297) (lf 111056580591684) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 85232590831888008332066826) (lf 109963645616186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 828747003226963980) (lf 15235342531) (lf 15235342531)) (lf 131407411962059) (lf 981870490002604060))) (node (node (node (lf 1204363) (lf 105564659515416) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 1103478675124649996) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 8781370837496880168982) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 112710479093893) (lf 7822284264148849655836) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 134705744511064) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 7674593222366639472676) (lf 53332287234073) (lf 53332287234073)) (lf 3244337)) (node (node (lf 14161191059) (lf 14228488276) (lf 14161191059) (lf 14161191059)) (node (lf 12685107371) (lf 828759097586614280) (lf 12685107371) (lf 12685107371)) (lf 1153045214564941984) (lf 3285391)) (node (node (lf 18143888187405) (lf 123158187999296) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 738667310608580620) (lf 15503777987) (lf 15503777987)) (lf 16040911055) (lf 116559776407636))) (node (node (node (lf 4630683653) (lf 12885426200) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1103478676466827296) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 936831191771381782) (lf 114912858317001) (lf 114912858317001)) (lf 3162383)) (node (node (lf 385055) (lf 1053965468576776220) (lf 385055) (lf 385055)) (node (lf 1958063) (lf 6493920521460625080328) (lf 1958063) (lf 1958063)) (node (lf 999920078253867162) (lf 101166210383910) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440961)) (node (node (lf 954848892909928580) (lf 981901273039798324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581231) (lf 74772696825864) (lf 1581231) (lf 1581231)) (lf 108203214755541699262988326) (lf 9060024331)) (node (node (lf 6936696433977169445004) (lf 136352864600136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120437257) (lf 5903651739295679725588) (lf 44535120437257) (lf 44535120437257)) (lf 2007267) (lf 954865384912748602))) (node (node (node (lf 1630343) (lf 1008926169741606936) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 134701315031078) (lf 57727649128487) (lf 57727649128487)) (node (lf 1745107) (lf 8191264180520473935898) (lf 1745107) (lf 1745107)) (lf 3408153)) (node (node (lf 1695903) (lf 136347495333928) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 6051225685288554807304) (lf 12550856883) (lf 12550856883)) (node (lf 1576312652513886286) (lf 1044936280431722544) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3195211)) (node (node (lf 13745439023113) (lf 128656552149046) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526449) (lf 5903624713299868942348) (lf 12953526449) (lf 12953526449)) (lf 1908841) (lf 119855827861528)) (node (node (lf 14966595743) (lf 8486511196778003169364) (lf 14966595743) (lf 14966595743)) (node (lf 127557309112456) (lf 738671707312914452) (lf 127557309112456) (lf 127557309112456)) (lf 206716307046488) (lf 1117009264881107028)))) (node (node (node (node (lf 548875) (lf 10469212184) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 1103473177297993736) (lf 123708011454621) (lf 123708011454621)) (node (lf 114362968260748) (lf 8191264177221939052564) (lf 114362968260748) (lf 114362968260748)) (lf 2105537)) (node (node (lf 1400971) (lf 1008900885000749084) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 16443179096) (lf 103915728511147) (lf 103915728511147)) (node (lf 14899888326) (lf 101165807894560) (lf 14899888326) (lf 14899888326)) (lf 3309861)) (node (node (lf 14026940553) (lf 1916968) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 7453223270889304653832) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287299617) (lf 122052099637316) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459205866317692932) (lf 7674539165976971395084) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 130857656139978) (lf 109960491499560))) (node (node (node (lf 1597587) (lf 15704883224) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1103473178103300116) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 738672808166719510) (lf 14027448519) (lf 14027448519)) (lf 3178761)) (node (node (lf 7526974222789667537028) (lf 109961632350236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 5682227753418909384712) (lf 3154468903) (lf 3154468903)) (node (lf 12691900403601361141784) (lf 7453277329477995986980) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3424565)) (node (node (lf 12013756563) (lf 16644407416) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 7674638242969750470664) (lf 846779546229620890) (lf 846779546229620890)) (lf 15772475619) (lf 3252619)) (node (node (lf 1279039888305586188) (lf 13691846728) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453701) (lf 1044936278015803404) (lf 44535120453701) (lf 44535120453701)) (lf 7449944113) (lf 100064886702132))) (node (node (node (lf 11074084997) (lf 13422362648) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1103475378200330276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724066449) (lf 828750302701420570) (lf 114912724066449) (lf 114912724066449)) (lf 3293455)) (node (node (lf 1187979) (lf 13691617320) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 7453151213295266594824) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101305051) (lf 101166210547750) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 116558702747780) (lf 1008926169741606964) (lf 116558702747780) (lf 116558702747780)) (node (lf 1532087) (lf 891787498916200456) (lf 1532087) (lf 1532087)) (lf 131407277777095) (lf 11543863320)) (node (node (lf 8117414155484147122316) (lf 14631403610) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333810761) (lf 7674539170375017906196) (lf 57730333810761) (lf 57730333810761)) (lf 1859763) (lf 954868683179196480))) (node (node (node (lf 79790579942186610048679940) (lf 15033171992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1103509463195516966) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794259) (lf 828752502127362080) (lf 1794259) (lf 1794259)) (lf 3195163)) (node (node (lf 1140957193) (lf 1008911876090232872) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 7453178234893030866952) (lf 12550824083) (lf 12550824083)) (node (lf 1576312102422429726) (lf 891809489148756016) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211601)) (node (node (lf 48929945346057) (lf 8265123229802647207990) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171377) (lf 6493920523659648335884) (lf 106115557171377) (lf 106115557171377)) (lf 66527500755017) (lf 1105944)) (node (node (lf 1302679) (lf 15705210964) (lf 1302679) (lf 1302679)) (node (lf 12175256455500754599946) (lf 828753600833699860) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 136905574121656) (lf 1035947770391609434)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 134699301765128) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695823) (lf 999880487445659668) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 9887580933094851559428) (lf 981870486713958428) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 134705744511044) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059885166742) (lf 999887084515262496) (lf 122059885166742) (lf 122059885166742)) (lf 3260711)) (node (node (lf 7674638256168252833928) (lf 12215222326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261814) (lf 6494001586253917896712) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401054597152) (lf 1044943972181147718) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342687)) (node (node (lf 6862900449933387776138) (lf 1008918479602712640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027628456416746422278) (lf 828750301761896460) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1071985919098699946) (lf 123154362794024))) (node (node (node (lf 872488965) (lf 123151745187864) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1103496267847827476) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 747680007421476886) (lf 14966972619) (lf 14966972619)) (lf 3293449)) (node (node (lf 139275) (lf 8265096193911231774748) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 7453115184498247565320) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 1044936279626416164) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522871)) (node (node (lf 29139004497941) (lf 12482723892) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559197) (lf 101164197117960) (lf 12953559197) (lf 12953559197)) (lf 15772442787) (lf 3449251)) (node (node (lf 103914386186389) (lf 119860189937736) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852103) (lf 5903633724897170210836) (lf 48933703852103) (lf 48933703852103)) (lf 663601) (lf 1138740))) (node (node (node (lf 1105927) (lf 15705145368) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1103490771363348516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 941365585509941392) (lf 720660608680460314) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227925)) (node (node (lf 1695889) (lf 1409064) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 5903633718300100444168) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 936839987327434790) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 10256524826167014998022) (lf 1117015860944044084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1499295) (lf 8191264170624869285896) (lf 1499295) (lf 1499295)) (lf 131407143526567) (lf 100064886702104)) (node (node (lf 2214846487) (lf 1117015866581385312) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035271) (lf 828750302298767380) (lf 128107132035271) (lf 128107132035271)) (lf 2007253) (lf 1008916274136809479))) (node (node (node (lf 79791760605869320014209030) (lf 15435874328) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1342097980609806346) (lf 1103490771766001706) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569875) (lf 828753601639006240) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 2214731785) (lf 119860458373160) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 828750301493461000) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843423) (lf 127555697705028) (lf 1843423) (lf 1843423)) (lf 3391829)) (node (node (lf 48930482233353) (lf 9150566945342316298294) (lf 48930482233353) (lf 48930482233353)) (node (lf 9445602263833815416992) (lf 7453151215494289850380) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7047028777) (lf 136348502523928)) (node (node (lf 35736342749213) (lf 1053965472737525850) (lf 35736342749213) (lf 35736342749213)) (node (lf 129206375243971) (lf 747678907909849108) (lf 129206375243971) (lf 129206375243971)) (lf 2105533) (lf 1035951068658057312)))) (node (node (node (node (lf 1335429) (lf 327704) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1103509461182251016) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 828750302432985110) (lf 7449747535) (lf 7449747535)) (lf 3252619)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 1103509465343000646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865737) (lf 1044923081460219936) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 1812127763) (lf 1008911881190768704) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 747672310840082440) (lf 1531963) (lf 1531963)) (lf 123709890896033) (lf 3514795)) (node (node (lf 1286173) (lf 1053958873922830400) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 720652912099065868) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943847) (lf 11543863348))) (node (node (node (lf 1409392645) (lf 864793387331960856) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 1103472078725873686) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 792716003695263766) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 647185) (lf 8265123215508996046876) (lf 647185) (lf 647185)) (node (lf 1433771) (lf 5682263782215928414216) (lf 1433771) (lf 1433771)) (node (lf 122610245066907) (lf 828759099599880230) (lf 122610245066907) (lf 122610245066907)) (lf 3506491)) (node (node (lf 83418980732527781374738436) (lf 1008911876090232884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581243) (lf 1044936277747367944) (lf 1581243) (lf 1581243)) (lf 61029942616103) (lf 3219847)) (node (node (lf 103914654638221) (lf 1053965471529566280) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166964745) (lf 828744804740546580) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 981884783653765174))) (node (node (node (lf 581639) (lf 14227767320) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1103512761596231716) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 738675007189975066) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 1302663) (lf 116553870114856) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 828744803935240200) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832803997) (lf 8191291208715307974694) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 12282159251) (lf 8043645207327418089526) (lf 12282159251) (lf 12282159251)) (node (lf 21475368992) (lf 8781587002582412951560) (lf 21475368992) (lf 21475368992)) (lf 1071984270166999206) (lf 13691314200)) (node (node (lf 6375596055) (lf 8265123246295321624660) (lf 6375596055) (lf 6375596055)) (node (lf 127557309112518) (lf 720657310145576980) (lf 127557309112518) (lf 127557309112518)) (lf 2039929) (lf 1008922873824018516))) (node (node (node (lf 109960357789828) (lf 864776894657396764) (lf 109960357789828) (lf 109960357789828)) (node (lf 102815948431523) (lf 1103490772168654896) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531270608053633044) (lf 747685504979615776) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178785)) (node (node (lf 5436088337) (lf 981901273039798312) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 7674566185375712411656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827035) (lf 1071984267011932264) (lf 1827035) (lf 1827035)) (lf 3178841)) (node (node (lf 50029725442067) (lf 136351656640566) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 8559955859918876213260) (lf 5033746499) (lf 5033746499)) (lf 16644907238) (lf 819740903416971292)) (node (node (lf 53330676293657) (lf 1053968771272458330) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634004080183119200394) (lf 792714904183635988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140753864720572) (lf 1917067))))))
set_option maxRecDepth 524288 in
private def p27000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39be042811d03420612736c535006518ce319872f0d4e0b4a49cce0b1271072603181e302c5071e0e485fd038d393603181e31c9936960258da49cd7012c0818d5284f3021c13c4df58226115a375c6c10dd537160278d7c8cdb1cf43364095810603cc02080948d1b1cbc346823c8c8f03f40448df50a1e37143234e698546399e08382dc9ccb02340f68e509cc701940f1830902c5398615b82da9cbf078c0754e5d844e090a326c3a509250336066864d0e4e1c4c2744e5b80c2013c03e4e598c9a03326fac4191be9395e0278d549cab0f6c03e4e53822a10bc0754e51822a393e21880ea9c9b058c00e8da49c970aec16e4e498db218ba723c66f0db539161bf83ee9b5f0abc6d74e43822a38fa720c6db0dcf1cfc3734e3f811e0ad4075440181221002201c091080538f603282b701d538ee1e384449c7337ec1014e37806e026271ac0d705b938c607c84211c61192e066864b1bf201ca328c6510199055e02c816b02ad38ce6fc86f09c6309c41e0861f80b2187a717c64701990916122824c9c5b0164130803b00dd378e0b580f704ca0aac34c4dbb80b200f41e680708d3301646f187150d32092c00880051b75378e02c86370cc6378a715c05902d6056a714c0d301ca0b72713c65f0ce1371e00b80cd1b8e186a6e5c08f1b953896074845a8dab1cbc36a4e2384520a82710c1211bf91b8e36086e29c3f0d9c16e4e1d837635e270dc053052608a411f46498c9203326a1c0cd088a350c3234e199c1a0d8270bc2271ba1385602c80ef012a01c4709cdf90c7d369e0328da684eb021c13a46bb8e821aea708c11105b91a8e37a86c10c89190e35187150c85383e15b82dc9bdb022c08382971bd9383639a86c69c17382c09b813b1175382e431813d1021382615b82549c0f034c06f807a8c53118425186289b4f0adc6d3470b8e821c2a39bc2d106b91cd639b87348c9f193c06646f78e821bda702c2e305e91ae61ae862d8c5a1ae2701c2e305e536ae0828daa8cab195439f86309c030b8c19186b90e861cc42f14dff886603aa311c1030c4537f603181ef060e058a34ec73d0d391a5639786949bf71a0c6fcc72f0c6537de02d81569bb3016c6ec4df5820203326f9c709064537c63a186b89bdf36642f1463d8e7e18f26f6c0530159379e043805d044a379c13b86930d3f1cfc34f4dd780ba379a348c1d50346033404b86470e7a18ea311c08b009602b230cc6910d321864311862f0dc2375a36ec64b0199187e06686470c96186430f862f0dba375e6eb80729bd71cbc36e4de98d321c543704de7844a09326f2c37f073d378e037800302a937860278d5080f7013403d4ddf8122377621680ea9bb7376c066465f8e5e197a6edc64d0cc205526ecc0cd0c96187c32f815c8d53188c3544dd7800e0e626d5c08b037636aa32dc73d0cb5370602d8dc09bab016c01d80f702d6374e0378dad819a36b43174dd18586019418282549b6f36dc3484dcf83b605526e6c73d0d2119be39f866e9b9708a414546d98e7a1b626e4c0cd0c96187c36e83969b8f1cfc3244dc58c32370e33f8200833702340cd4dc1823e36fe066864b0c3e197c0ab4dbd8242058a6ddc15500de36e632d8db78e7a18ba6dac6811b671cfc32a4db18c461a62122c699019a188c32742418482007c122419d811a06726d7c22504950676094819c9b5b1cf43234dab80a202b26d4c0650586369e113825480ff018403f472b80ca0b0c11382568c4f189c3954da5821601ea6d1c08d033936861ca84928d6f175c26e84808c5718ac35b47098e121ae22f6c5d70bd908c611882330ba5367e2ea857b0bd518a623e86fb0bca18a439c4d9d814210526cdc1810351363e6c786b89b331ccc356c7410d59189639a86250d8e0d726cbc5d50c260c4c2f646c3845600ca316c62d0d8536560ff835e8d6b1d0c35a46af8d5e0d7c31286c68e131d0c35546f98cf21cdc37c46758e121d0c33a470d825e174a334c6290cd11afe386871f0d7d364e3a187089b231c246c7c7430e6136366c385d29b1719e46c4c7370d5d361e016802f0a7134be2e38d2e9b0b0afc143446588c2119430bc38d002e1b4439e86169b07134c1fc840c88bb1cd439b871a88ab115406b845c9b030cbc0478229057e0a226bfc48d091204ca6bec061021a01ea6a0c3831a8135ee04884350706100a6bcc121028935de4ee856913b135d66ba8b5907722d3a2f8c6110be135d66b58b5d077a2d326b9c145005a090a6b8c331065d35be3078d6d866a17fa6b5c3cf076e2d426b4c6df0cc31c9c3304d67875635962a585d29ac703740718032845708ac11685d29ac3042c0f182129abf10fc0754d5d89b210426adc5cd0921356630985f09aaf042c0f182149aab042c6a9c06100f51c3e39e870e843b04840a34217843a034c10b4d5180c20f7403e4d4f8baa17b26a6c51d1a9710c422d4d4980c2043403e4d4782220dcc16e4d45888a1b646a1c73d0dd93506048843507f934fe290851f0bfd146e28d85190bfd34ee2178d3a9a7b018421783d9075534ee1ec845a9a73176c25485e49a6f172469ac4e11a670ce42ff4d318b9234be19b8d2d89c217fa695c22f050d34a62e484d90bfd349e2ad825c9a4b112c22980ea9a4704c40cc4d218bb61792236c46b08da00ca68fc2e50641097611782bd04b9) (q (ReplayFast.packedGroup 6 0x13fc6d14f7f8236047c5b246558caa04fa7bec12f1b4536fe02d8dbe9ef718343044f7985ae0cd405182a09eef0aa411182769eeb10a429e83989ee703a406b8257003e01f27b0c4351ec13dc60f5832d057e0d627b7c32d1b090b7e08380b085b30b7c06a82d89edb36243634f6b853a0a840e0829a9ed3138405581d09ecf184c2ff4f6589ae12020a7c123032d05260a7801d02913d8e23484809ec30e0c1d54f5f89a211a42424f5d88ce120a7adc6150a451af635e8d891c093d661418d709eaf134c1fc84c49eab1c6438d86f70e6a11f42de85e49ea70fe42094f4f9e9e0bd27a8c14309093d3e2df85e49e9b126c23e813503a210540fa84410a2d3d2e0ca8f4988de131a7a3c3310bfd3836706835e840f083410380ea835b04f40d64f45858e16aa7a1c2830b213d0617183249e7f08a41444f3d88c212e279dc05d0dc237ac6d886dd001a093279cc089084a1b9279bc08b020a03aa79ac01d047d3cce26984ca9e6301541214ed582263b52797c3991e5b39240394f2b83ce044c7274f2980b61d046b4815c9e4f069c04b4f25807a03e413883cd00e53c8e297858e9e1f03cc7874f2189b6074278fc03d076a0e6478ece4900e13c6e02580ae9e3304a40e444fd89fa11bc2624f1783d204a40cb452b897e348a292c52b0bea14922f8cd590be2086278ac1e902c53c4e23784cf09e21312788c0f51e1f010c04c4f0d832e066c09884c49e17078c1b5821a9e13045416d4f07807601ca736c5371cd93c162aa85d29e07137c2ff4f01889a01f277fc6110bfd3bf627b8522870f0c0c1c2c387070a174a77dc2b906ce3bca1bac1c11df60dc61ba83710bfd3bee0df8d3f05ba0b7c07480ab08b13be621783aa9def052c26f81cc9deb190404b4db7844238b46db824a9de7045416e4ef1883a1b92777c06303de03aa776c51d04353bae01b83c71db53ba60f881629dcf04347174ee586ce0d62771c01d1aa5370e32d8dc29dc30aec16d4e5f80c6397a76fc3d900f93b760728212881b13642064edb9bd201c276cc36b1daf0ae47084ed58a3a0862769c1f306b13b4626e85fe9d9f0ae416e433d867a03aa766c2b903e63942765c1f31abd3b2629785949d8f119c35b4ec58a1e1112761c37b072d3b0619c82a29ceb07bc0318e749d7f080404b863d0d01357e1638d5e9d7b195c31f4ebb8cda061a321c03701de190a75cc2e306413ade17c83589aa3043c6a84eb589ba1212759c62f1d63196c7454eaf8a1e0802756c22b04850a6e14d85fe838b04240e2840b015d3aae37286510c5e1b8c0398ea9800e0e5a753c24d1d4b1a6c371839a9d4711ec09f4ea1833e053274fc1bb04253a761128dcd0d3a092c13a82f91d370c7c1ac4c458e0a13b25e0cbc102ce05d46224c0d9bf201ca5e0cbc102de303274cc3591d2f0b1c3044e9584960be418a4e9386f60e62748cd3f04313a3e69f821a9d1b0da418a4e8b83b6047c6fb4e898dda1112743c6611bed3a1632d8dce9d07049c2e94e81863e0d6c1ac4643812e190c13b4e7f8cba39f631e80989cf7044c10a4e7983ba1b9272ac06f1b72373a729c60b1a9d391630684f70c1138ee0378e378c5e196c6fb4e31821638be0268d529c2b088411e4e0188ce12026f4c6311bcf18f404b4de58d2e19840ae4de39bd20e626eac11f02b9091602e82448d23176c700446581e21a42231c46308c9359e0338d669aeb0224718461980be18626b9c1d71ba935ae07d8e3a8e87022472247418846379239fc0831c291cf62b38d748e5f01546b9472d80ce3952394c0671ca5055e0eb81568e4f075c6f14723810638da38fc2af1bcd1c761e88d6a80e70164039406f80b201ba03ac05900e901c602c807080ef016403b4185810a0612125c05d04950266041809884ef021c13b4187810a061a0c5c08503150e6e02f839a8733017c1cc43eb81120faa1cbc05f072d0e7e02f839e873b017c1ce424f80ba093a126c05d0499057602d815c82b3016c0ac415b80b6056a0aac05b02a90fb604483ec812f020c04b409b8106026a1f7c08907dd0626042818880f7018c03d46778e8219da30ec72f0c391c0e39787028caf1cbc32b46e58e7a38ba367c73d0dc91b3636786cc8d671b3c359467d8d9e19f2335c6cf0cd51c5e38f871c8df71c7c37d467b8e3e19ea2e2c7430b891c563a187228d831b0438b47078d821c1a37ac6c10de91b5e36086d68e271c54394468f8e2a1a3a382c7270e251b4e39387048d0b1c9c342461b8e7e186a345c73f0da5188639f868a8b8b1cb42e240178c42005a30ec61d002d186e30d80169b5f01746d74dcf823e016c6e74e6f83aa39ba704c0651c1136160478d848be317542f84d598baa356269dc10f1a7535360898d4c87fb02441fe40b5811602d2058c08b0161349e0328d2684ab019412a43ff81220ffa12cc06504b1095e032825684b7019412d428b811e0a2a143c08f050d0a2604782889a57023c69545eb8baa17aa1d5c0670755058e03181628103018404040af811602ba056c08b015902ce04580b2890f175c24344838bae120a240c5d7090112162eb848480fb018403e45ef8baa17ba691c08d1a4506660468198832f02340cb4d49809e35226f0c10f1bc10976032825c9cef18342ff4e75858e37fa6d2c0631b4939ce0bb82009ce3078c6dec0631b79) (ReplayFast.packedGroup 6 0x98469b8788a01f1a2c1c647738e9a1dcc3aa500781be03440319007202205bc0bb900f183d404680380df01a2018c620816b201e323a803c0df01a2401c807cfcb0435401e803806300c2403659e816d15bd402680290091592018c030900b82ca2b7a804c063200a401e0308af6a00b40140b58171177d40165eb8167183d37966f2824ea007086c19b82149ed31e5c0ff878c9667097c5994d8986723da238dcd890e351dce1248772a003182c2f5478381c2034416e477b8ef61e0a7ffc4d50bfd3ff67f78e049ff709941308cac9ff309147fbc015073d3f862fd8fe09feb354c00f82549fe718d436f83bb072e001c0384ff19b72056a7ecc2ab0489186630c824c9faf13540e84fc986f60ec41cb4f6b84423b26159824c9be7108c25a837d07de1ba46eac6d5071d358e0a5814509be12026acc39901960932606c445181a1bc269cc04b0f7934b620c83ef071a1b543744bd59ac60eaa5e4c43d07552ed629785968ffb154c7e044bf897e368a3f4c23104a91f761998d2c831712d40c547cb83b637521c5c4710716174a3e4c2af049d13f626983f109f91ef6081807c8a5308442288528840f081c3de47b38f661f24407813b11711f2609b813d10bd1ece41c889b0272252a3c1c7490ec604f43a8477b8f661dec09d87828f6704e409b87b28ceb019412b802901d506ae33a81aa8f8f119c2e947c58c2a35b23e1c04d00fd1efe2c085ea8b7b16f42df8ff08f7b136c29447b988de13147b084968f6b07947c547b1867202ac15047af8122023c76447a39632331c1da8cc88f370bf47e5857f0f361ff43d180db0052095417e87c50492334a3d6c6130bd51eae1d285608f471d8417e85671ab220023a7c7a30e9e1eb430982fd1a9d1ea6048808d09aa13223d3c0910116104a3d0c08b004e006c046814b039d1e7e27084108e9f1e843cf874e8f4b2f5c5e481a316e11d6e267875a8f3f119c35b87a48f271ccc3568e0485fb0bf418c474f8f3e1d3c17287a7094604ec17a86b10d661bec39d847d1a7211847ec47878d661cec2f24785866a1e06045808f05411dfe170813705e91df617082f48ef3135c24347618aea1e6a3adc091011a13cc26447538aea178a17ec5d50c260bf419b8ef7041e1d4c3ad879f06e60cdc0478f6a8eb70cdc77b820f06e6184c2ea8f030116009c00d808f011a052c0e784e109aa0a843d482e10ec21d6c3e387cb0ed304ec17a8fef0ec91d863b487610f551da670287a702761d3a3b0c7690ec204ec3ee47698ec21ac437d87a70ecb12743abc46108f91d4e0458027003602343dc87570f5e1f0c171875305ea1ac437d876502961ef40e7849d09aa11f423087be8ecb175478147538116023409a813b039e137c3de42fd85fa009c00d81451eb90bf6013801b028a033c6a98feb011602343a582fd0f721d5c3bf87af0f7a0b8c17a86b10cf61bec3a987651fae024423087bf1e263fcc3e147658efe0364067809103ea08540d481811e261efa3a9c36917691d2e3a587690ea604f43b24769827204dc3da474b8e961df409d878485fb0bf4013801b028a036c01482551fd6036406787850ed237cc10a47698f261d94067801b1aa6022c0468bb50f6205b40b58ad285fb009c00d814501b600a412a80cf1aa63fac3b487810e961df43bc82e505ea1aac35886b50df60da43d882fd157a05b423e84611f921e1a17ec2e502d605dc17e85bd08f91ec65e98ac104ca0d9c5ea4769804e006c0a280cf1aa63fac3b4875b0f620b8417a86b10df61fa41b48091011602345da8f130f9211847ebc47d02da05bc56047e98eb6036406787cb042a3fca3b4c027003605140678d531fd60364045808d1f921da46f98215176a3f5c0c08ff30fd13f5e0468abf02de3f5a5dacbb516c6068c5db4df39fd6184c06e802b0bd6391427b8369092a14942a783d707551da617287530ed20bd40c08df29fe712740fd8bde9fe311f417a8fef8d661bf277bc08b004e006c0468ef7038d3fb6045808f05453fae06c802702c53fa601b806e9fcf0b7414f45498a92174a7f2c3351fc7022c00d808f00523f8612182a29fbf0a847eec0db019e0b727edc01b0052090a7e4c091011a3f227ecc0910f523c4c3d54fd7811602347eb8bd08c5718ac39d4fd798ae069c5c84fd589ee149a7e9c45b0821132e23784ca9fa300dc7e7c0711c261c8a5c7c1a703422e3a7e6c5fd06ed3f2e3098d4e973f06945cf4fc988de13fc2664fc7857a08bc12b4fc5856e3f027e1c43b1acd08de11a82370ba53f0611382569f7f045422c4fbd8a8a0e727ddc3ff08063ee62698f489f6f05bc0ad4d0f8a1213b264bcd0f0a12143c64b4d0f9a1e143464a4fb5820e0a440584fb383d60cb40cb4fb182223ebe0f280ea9f5b0dcc16c4fab82223ea60f380ea9f4f0ad41468229050d3e960f282b906d60d627d1c461096d3e4e0318f929f433e2c075808d065d3e5e18d81e51f2d3c7678e83969f3f2dec0b78b629f2f3e5c10d4f9d89623e6e38386389f33059c0ba8c3e9f2f18447cac3151a9d3e4e03384949f2310f43044f8f822604145bc4f2d88360eec796839c9f1b01540a5418583b6047c0c24ea3808e3a8a7c5c08f057e03aa7c4c22504ed3e1e2c88d7a9f0b0b0c12a4f8388f612b20dfc1bf0bfd19561e5847b0caa01c27c0c12f0656))) (q (q (ReplayFast.packedGroup 6 0x3baa83ec4210e851d0602f8740a0f700dc39f4b2d89aa2cb2828c41920a141e60f6903aa05700fc8154dc189c2370283bc2bb1a8d41d626c87a69cc304347304f4b89aa3d2a78ac1291e293b560f38ed48e5b0434396472381de1c8a25fc1ed097d41ce3088d4e8a5707b429541c580a20712695c2bd1a5532be2a28618965b06542644b0f965a2c3c1328cae965b097c1308b2ca0e3089c12a506f856e096a836c02d003a090a835c22704b141a61c28ef8a0cf003c1cb506581f21862831cdb900e13e5e1b48f96a0c30dec1cd505f821202ca5ddc4390582162c2d54619977618623e4c2250f91315e27f8f48973f01540a64b9197222e7c62b4dd7822a0444292456b8ad615cc501473d9bae1cf282ec10d05b93606197828d1b011c766eb8b5d0e3a2d82804c943136604f44574dd79bae402282dc577138e15d447945778aee15cc4885059938e15a44e144bf826212fa6afc0610206357a3dec04b07ba1ef278dc1031e35415e026821ca0ab11a426350538a6600ca828c37d07dd413e2a78bc8a09b0b6415a82a29d3f078c0828e9ea09701241e2838ea09304a46fe50478042358a822c2830539410e1e1804301ea106c1bd8fc90db637ac34586f1071a12742224dc7810a047c0ed8dc6a0830dec20d8f110c7e37ac1cb503f842a1f141094ec98a8a3b2281ec4e103a11a36346863e8ff308843fc503b8982066281cc2f91ee12e460d381a1172140de80b8312a06b18342964efd8c1a3bf2819c3610a2e1c5c365503183ae40be08d8df6a05b077c6fb502b834e40a60788096a04f137c2435025827e408e32b8670a04300fc0788b9aa03f1734242456180ce01942b0501d89d21b043324c45988a1b7a80dc221049540666fb86650d8213b2071c0e3202f13947c950158bc6366417a501381f2099415590118dca36fc317800300dd3f661de83c916813e667cc8d0307aa34127ccc3cb079a345a7b4c3b507820efc6884dd7877e0eec1e08d1c98cb08941224bad98ca068c5d64db7855e375a629c2611b6d2d465a883b116951fe612f8fd88fcf119c7b240e381c61f7e27b8f928f0f1e1c70240e38f82314c3f383130ff20eb407180d100c21f7c24f8f99168e0ebc7b44f998fce0c4c3fc87df093e314c1da83bb1f31314e3f383130ff20eb407180d100ce01843e087df093e2d3c68183c718a5402680483d107a6345a804cd1307aa3452803c6df1bd6198436e800b1bed1f9e28387e69ed3116c5ac47e79ed20eb407180d108b61f9a599c5cd09252c8e5998b228fcf110c18980610fce2d62232c08508c93da67b483bf076a110c7ccc3ad01c6034422d8d089ed3110c1d683131ed21f9e25284990f821f9a7b4c0e301a2019c629c45b1a25301635682f69737069c6024b8b9716314c0d28b9a9717069c0d08b8a9e5f0cac1784f1f88ce3ad275ec3f90b1d370605584149853076c6e04abf8e661ab417947938f26179a557caaf15822ab40d18abe955f2abc55881a515c92abe0d381a1155d301604b8ebd027d1abe3578e04977700540028f2e95970e3c34586308fc70eec1e38c048fb32b341d78aca8f17018c03090088a2b18bc36c839686271dbc3cc85150f160c4c0328019004a401c12187d90faa32a41b9826b19851f66130826517760dcc6594791862a394a28ac78b062614543b780df01a2086c00c80250faa09841218bba8a2b037c068821b00c6008c00c874d1ed2308c0b385148f170c4c07080df01a201940308019004a2c7c729878b04362c0416e8b3104862c4c12f8f690e991e2e030802300321f643a6878b0f82052c3c8813b15a51f660328061163e006401282431626097c1b38b308a2b1f645ef431386261454220806700c20f823ddc2d106c11e5e1bd8f1e8f13019c03184928edb01940308b1d194e09ac660475d84be098459845158a2a1f043dd431386261dba28ac76d0eba1f0424c876286270c4c06f80d1043603840308019004a090c3f18789177614545ac8b011ed2097c7798b308a2b09843cb878d1ed2145439086cd06bd2eee0318061185e2c4c0b58c728f13037c068821b0fc60064012824301c2018c03080230f122eec3e0814b05ba30a4623cac302d22b62614c26502ea2f923c4c7c10f112eee07080d100c60184011801904c2097c3e0814b05ba1fde56e8169158d1f8e00c80230faa1f643bd47d580ca018c0308b1f186e05ac63f431380ca018c030802300320c4c3ea8b1f186e1dbc0b38bf70fb31f040a547d5804600643e0814b0ede1dee032806300c21dec56d817517751dee032806102de05a4562477380ca018c0308b0702de30a2189c6130bd6394c189877b0ee61f06033806308ce124a3b9c7730af61eec3b6876309321d723ddc7bb094212743ec47bb8fbe129c3ea47738ee61e243e0849d0fc609243dd47c18f8209243fb47898f2e12743c8477b80c21e245ac806300c2184c07180d100ce008c00c849308ce052c569877b1a6211623c4c06700c6008c00c8789188e124c233814b1822059c3b747899ca61e24189861301c6034403380630046006424985eb08ce052c5e28f990ee615ec22d4f9980c605c461183731f3209943c5813b0f211e2607180d108b6184c2f583130c26038c06f80d100ce018c0118019004a15ec3b9824308b2059c0b584931d8e052c5ef8beb042a) (ReplayFast.packedGroup 6 0x10841bf8396a30b04740ea81869db70f2c76d4e738a1607647395183825241e28c0c42d080e417c057802100a641141ff4655807219528bfc36d06ca17fa8bec1df02b945ee1bd83b122c145e6084842d080e02bc01083fca2db45b4362505589a241528bbc345063130be0b58c2ea2eb03e403951738c6a01c28b8c52f1e85362e6c581a8a2df162c1ff516d8d7645a28b5c13d0ef945a617183229b1f363c191478b86321e2a8b3c06700c611bc27f8496a2cb0b9417d512388820f82855c55b13d5424626c90909e4f00fc793503182ca40c2840c0ab2245411e2c590aa9abf07cc6af504586624112079c0f321013a5e3058e96a017133c805419389aa064a1c4c389208d3a460848e909bb7016c6ed437582120dd274ec2af1d39401e02d9006973700fc5cd5163808a0ef41bd916188f60e426f1c5451bc63b228afc3c7007a01c27f9c6970c6a01bc002824c9e3b05ac7f983bb0cc2055c00980031e3945760428c289edb3db4702515b85ae0b54075515989ee14928abc1f90df14556026807ca2a704f47025151822637fa8a7cd9b229b362c702514b84223002706ce0d0bc50fc61f884c48df3118409c847d0df2366a7d5c2bb1f5530061a4834701d52cf66008b3d02ce310284bc09f212d41fe046808b20fd44ce7b48b4722662d828a4c15f0621451e08180b0a28b19bc3185143866e083c790514183c2368a89fc1d1039a048c7c649c989522722805c4f11e9140168028af720162b2288ec08d011e0cba872c5f703a141fe06780d921c9064e0c9911c9e6b0ad415d859099e3010c83f4cdb83d6368a611c02d1e692f1666d8b5504ca33c2570cae117be2b4c0b58bc495c344f45708171184544f60b28167160144ee15f828aa2730e241fe51378586095a89ac43b075544ce1d98b4e831f063c263512585d2174a7fdc03900e12c9e5938b0b1ff63292809c1f309292ce61dc83d316710ba61749012a24311bc8904b27a2662c9a809c2eb006527ae1628256936327ac42584a9136127ae251849b1099270602e9012936b44948714851938221444da89eaa26709ac12f8b18a2633cac24a512f967e339c1328cd2a25b11cc17585d2a257137c2368033028212123cfc0ab0f3d2c9e65f8ffb164d44a626d8efe9d070494741512789c2105288dd11b197e09a4593512583ce072a891c4e10825448626a84c4a23f174c0958492a23b11dc263511b84ce09c458c511989f2149219ec33b0679445e19c809f05ae0a8288ac4931dd2123a106c61109ee136c8398527041a3e5a224c451089203aa889c4df0909414e2989052a2230e941ef510f8d461112886cd931f45442e2818608a2133fbc23f50b385c242ca883c167187d44160ff9032a207007c016814a889f140c1d18494888f111c22751018216020287fc051029543f61708768936b129c4da50fb8ace400287cc59909ca436287bc4710ba543d66d986daa1e710dc1ff476582761d92867c4a3219d43c61d2855ca1df142c1b04f4b89fe3d2a4e0c9c110a1127e24d849f09462132876c4e1014e10524e0c49d0942270243ac2e10bb60bea428c87510a212644324fd38116024406780dd1fa536760898d9ca1d7183c2ff50e9819e036410d8ef685db0bb41778032a1cf023404581cea1cb086c0e650e38396073c870c1050435437e09f8db50401437626f8e00a1b705f425c4f6389a23d8a86cc60b0c11435e02880ac905f24643bf882ea1ab0f3c1e483bd1a01434e02a84848c4b18942f150cb8592432a6cec4e11b39434609d847ca19f04ec2de50cd893625e27ccc10d1f31171617085dd0b8924ce2ec893288d711ac69050cb83ea0d82864c1fd03f220da863c2e105e5431624d90c3827a16f2649c053015d2afe24d85bd8b7a324a235c2e1157d11a626e842d090211ac2348402a18310b422d50a981aa035c85445799c0a0bd4170895c8adf15e42b7890ca17f07f40fc886ea10f421c45550bd894a12a4427481183fa20426c8cd9109713d4626e8f50a1770cd47b347cd81c61f3285cc10f00f93d060be8f40a16f00bc010814aa16b126c7a685e6889f113c07550b382760bd277fc5d51dfd42c623880329c3338642f250af827618a27a6c4e10e661ce437b87171e9942b630786088e131c2475c50ab88720b04854c28b0062100a853c1e902520662649c5e50e661ab437b8c92a14b044c22d50a380660bbc39ec4730ba51c7639e871ca14311cc0af8496a13f04f409d880aa13b11cc0994f6d9eda0d825f0cbe1182d426e0108242a1330094070828aa12f0b5c1524f678baa3d9a22ec51708ba179a84acf410e12380a849c7170d9a145c2db8360a1231134291508f83c203aa846c4990936271a845c2b505b942261608dcb0549421e0fd8846900f07fc403508581aa034c145802d032d342e091814c992f078410c4c1797be30442868c16992711f42e182f497c3324c284850f192e11ec5f04c93a10a342c2858c92a10b11ec609850b17b9303607d8c0c9be700ec6f94f2781fa3c9a7f9c0fb1fe534b61be8d2c9ce703dc7394d0f883a343a796c0fb1e59420e0f98f809e53077c7944d5f8116357a785c1111e15420602080989f330adc7fa4f699ed23e620c5c1dd03153d4e2698f528f8f175c3e34fbd88523ef283fc0f5012d3ec615c8fb09fab18347ea4eeb81ea)) (q (ReplayFast.packedGroup 6 0x75478a8b64983f181c5c04bb79e2a2d940ea8b6702223e5a5c3c2631b8a2da24f6c0211aa11af62a2837b08520e7a11dc223047609d435e9168830b1f2c713818493630ce404f81d090a321445a383bb1a1121461d783b516b1127e42889b1093e27b2489c4a3095227923d2cb870f49223624482309113323c57b816f183d20a60b7817502ee2eda412c8251052223409d8888905304dc09c8912904b20a4402813d1049063e26a818ea45f00841d5522d83ae056a7e8c0ef1fa128a62ea831d14510536028814ca4571bbc914c6e707d5489e2ea831d1465200e40a881b027a200a912c20f154d282650e820f141148862158d72a25f175418b8a90a23736fc8038ca380260e5a585c8ef196e334c1308b3e91df23bc1348263161523be652826f163122160f58d7090ff446c8974817902e22140ff81fb10fd221647781f91109205e40e881703fa200a58ac12f032d2c1e58a922119462c1c58a922119462c22911c47b0762212a910cb1504da09bc1318b16960f099c583521f878a344a723c10d01012f460fe8d9a8ec31d847234b9197222f423f0c7af0ffd1dc63b884a30fc12ed6048808f1769328e134827104de328a5e6cdeb230d2e2e5c58bcca43b036c06c874f06b143ee0d182009c8f43ec40047418e82391c0c551f18a5e47c290dc031005e0bc284cc2a3054a426471f504585060cc482292198546485e08380ae88d337042349080a42b13fc30451f9943e47e455152138522188a709ce130e4548461e38a96a41f0fcc2c751f987762a7a8a1c2bd23f13f862e585fb0052023c00d808b223a3f843a74def81f603e45404b9b82360562524c48d07c128f680786309417176c6f790c692af17542bf494da37201c244ec0f102362e6a411c5d50b091d2e36c86fe841f17543a5816902e6083c5248a3d060e0c62107c74b1046227425184a902ea05cc09a85d7129a255c3d9810b010239ac2ea820f22860c745488a2907ba0f6c54690431515255e2eb89e4929b17543a58175142a0c7444e84a3095205cc09a85d70f66175c50589e4913b05d40b985d50bae22744a6895713e1253609a85d50bae450c23d89f0913b22744a651438baa282c18e8a889417083c8a18e6b14151d2e3a585d510f51d2e3a585d70ede217c24d89e710dd48367249186a2a3101c084842d08ad279e2fc8e451dfa3f5416389e722a122762ea84a3027604e444e520b85660aac54352098442481e155824ca40b18f481552038db21b42900c41b1a8a461a8ffc3d7152d47ee07d915ea1cf172c2fd80db223a0d62706c5db1c1927b625289e492af175424e813b12ad279e2e481e703c61242430c9e7095221824a6c5d50bae25344328137117921c624d84a310e11d2e09a85f90bf6175c873874a91cf15a44f647898b921e22411d1fb23fe208c251881e904747fc2ea91fb11ce04ec41151ffa3f617542ba895b027621ea8fec5d50ad947ee2ea85d723f615d44f851fb8bae24028bdc04722f547e62af8565074a16128fbc52f0b2147d6297859f0b2147ce09190789e07175c19c8f0284ff09fc6b851f18b3e157205ac051016947be08582149f5710fc7d54cc58b3e4362596c3f9165932d621f84371e4532ae2cf855e964711bc89c4b1599562c8c58a4cab995609941308cb4995732ac1358cc4a3db076c0ea8ad6a3d7016407c82a91cb147a61138f30a3cf46ec1358632a3cb175c26885fea1bf046c0eb90dea3bb133c26d8198a28f17f4150446d89be11b2627c04b228d1d4e2ed8752970f47746278b86a3c71a4c31e80f2a3c3048c09384c6a3bf023c1609150a3bb069c5c34b85834e06845c24caf885232ba565c03d06fa2b2c8edc0ef00e54766160828aa3af09248b246b98d72347a656ccad196e339c12f8cd2995b32b41368263197d32b665682671949314629181130a4d2e6662881a503422e62628cb89034e31425e6cbcd16e94756010807c97a32dec5e881a317bd474e5e581a317b12f365ed81a317992e5e5b98b6b16ea10a4110837b0762378a5c3cb9703422e1a627c1a5189d15b6486856d122124362ba8569121915b62b68a028d1b010434680f2a37700ec8dd51d184e201da806c03b00e13106806817702d631028e7d1cf02ee05ac61f51cfa3a22b72617d1cf02ee30ba8e8c16d1661473e589816d15b147361328ff2a39708c412b51c9805a05128e3c22b1e61471619b81cc9e1b07ac1968f0ca38708bc2a88256a38313a408c84b3033108de11b8d84a37f177c2c251bd8a9a174a8ddc26b00dd46e631a86d3095946de01b8070a36b034c0738456a3670b9419151b18dae1912826c5eb0bee413416e51af8216078c10d4eaf81fe3aba15ec22f057a0952703c1211c0e058a707c10d1c1d438e87181e3039546b6026814aa357042c10d51a99e760e64122c00f002a09128d3c46709213b161db8ec49e670fe479951a5858a096a8d1c4d118ad468630484ff233f10dc1fe519d8ba21242236c46d09010fee1fd84c4a33711cc24951998c2217aa35fc6bf096d465e2a2853f19f541961559064a32b3cac217848e9bbb078404681131bb906fe0e081be802f0df40248016a32706d40cc464b80b2192a8c8c039023a068407b8187228a01c28c7c1df205d46362138fc8a317106c7e44e4f821e01840f98e4ea313023c15e80eaa30f) (ReplayFast.packedGroup 6 0x2d9a8f3c2f901a6039412a82bd044e2db45b480870562479c7b58aac9dc3034c07285511dc20b747e39274a4a31e5c5b9522180ce1d8407582b92249479e0f281f316ce48845be4f6b803e354a6b9c2b117020aa45b78d731ed544c69288b6ca09b08bc15e92571dad3e6615e8b6c9daf0adc12b8b631dae04340408b7916fe0f7c2ad925c9daf2dcc29d825316ce04345bf82f916f60f240b6808107b22dd49168d6920c1398e0888e5e9b8f10646aac37d07d535361ed8b7e91ab106c3788deb1f91094e46a8b751b8e35345bf876100c2496c5bc8b711aaa007c00e8e631dae094c12b89eb056e44945c0425384a644c276bcd4d16fe395c6e382bd1f3249ba46acd4d16fe042c46a8b711cae2da41368b6f06e6413418e48d59dae235269ec3d923aa34f246ac8d5170235345bf926d1b8e23548f38b8091ab371c21e88d5215549b621792638b5a2de28f3cd4d16fe1d840858e3d224b16bc5b74ed79b8e042c07280e711aa095c1d280809c9b1a6c37190609b8f2dac6a68b7f0216371c5c08e4d16de37140408b6904c62dec2d68b9707b22de2726cd4d2489371e5b58d4d16fe042c6e38b6f1c9a2dd404083d91d4f16e45bc4e4d9a9a2dfc1338b7b16e60dec1de85410556395c5b482211d4d371e15d810b24c60b726a6d28d16ea3b5c5c0912516f6371c213841b16fa2de41ee8d4c9b8f2dcc9368b6b1dae2e048e18fc91b8e1b845b18db11c9a0be472b91e716d14a361ed9100a5130e141d5523b879a2dca8f3c2210496097c892cb7120ee2dba6f2c2c7209e10f401580ea801b002c0068de4a1532e0406a841f085210ac2128b7916ea2df45bb91f7074a35ec2788d4aa01b075c9404d738aa22dfc06b80d301aa033c6b98aad021e4a0c7d3d26116f135ce2ad8b750aa22dfc076803b078209bc039862f0d3a35cc7bb8b6e9ae704545bc8d730836107c5ba855b170135ce08a8b79007614ec6b98f2d16e935ce0888b6701da0164043855b17020ac46b986e516c6076491d4f6b821a2ab40888b67022a2de406a8f6b16d640347d382569c5736e4715500d821a2ab408a8b7902222d9c7b58b6b01aa42a45ba900d04ad42a60888b67021a2ab408a8b7901da3c72806c0ed021a2ab408a8b7902222d9c7b58b6b006205ac0eb80d714460eac1d6888d16f640345be850f0c5e1c3c2764fa79446106c20e8b75111a2df27b5c087055e09846b98f19883a107c772cc1f16f93a060b58de382c62d8a629c2a923ce3a0413a469783be07740ec8b6316ca3c645b344bf8db2493c693825d16ea14ec2a8839d07822dfa185c32d097e019c0f9843b1f1603b415f8a230d2e2dbc0868fa7155a2da40b5830b16d6314c17c8ee516e10c2e15e8fc7061615662ac85d293db2dc470b8b688e1b043c5bc810d16de0f6c93f4697865a12fc21d81f31f16288c34b8b77098242a46d1858d0e191a5e34b832d097e10ec0f98f8b14462dec076805b0832022472c8685065a023c0b6850f0c8e080c0cf835b1f6642147b8801d005e14bc892469780b63d8489a8b77005e2dec7d9816d033e191a11dc2b3021e378c9448b75085e08ec7b5853b0a7e34f44f68b7e8477018434986970d3e18843308df70006047c7bf8e5b03d63e2c5b4823b16d93dae7b58e5b16d14a26159854525121af635e8b72a5131b7c37086611b6237dc008c0110499378e1d683d916ea2dcc1bd84290d7a378c36f80111d0d4a16030928525120f741ec8b7f092a099c945cecd16dd4a26087807d009e2da412f8e4716dd4a1e1ed85531ee60eaa942c01b0122033c3b08b7716fe01f41ee8b7907b62f345ba528380c204340754e4385560abc5b78e4316d94a065b8830916c549fe2dc8b7e979b49645e6527d96fa49ee2d88c1e979b03fc20c8b7b1d8a2f3437851c3854e0aa415582ad16da2dac8e18b80a4f316c45b7527782163e3c556925904d600ec92f4e0f845e089c7079275866a0a8a939c36716e1383e11782271c1e0a7a938c41f17012356014822716d22354117801f00fa0f6c5bf926f1c7a0f640f28b7916f62d9c2879119121549be5b48b6f053e49ba46ac22f0472035c085810f021a2dbc14f88d507b62dfc937c26d11ad23565bd8b7916ce143c0188a23075622342a9852516fe09b446a4e4f884e393c5be4dc7a4da2dac155810b00be2dec5b9837b16e2395c6aa808116d200d41ee822104be2de420d81012316371c36d86e116ca1a7c3108db104960be411d83691ee22db2936ced717020b142a88257003e355276bced724da2dba76bcb7106e63b5a936c10b01020f74935c5b116f149a65bc926787ba0202932ce1124c70dcc5b852618b722dba92fc0fb00e549762d68b80a4b7159c085839508820f7c0405259876e2dea92bc30916e14956214839ca4a741c45b45251857a493e1828b7098cb021c632524d85f2492e5b68f7116c94926043808916da2ddc2168f8aa48f3784922c5af16fd490e133825f04ca2dfc5b48aad0b6237845bc52418a8a10a46f5869507320054764523f82020acc13283bb195d393e210841b16ee2de40488e4ea47b13046bd523983ae48e291dc48d16f941268248b70a47312345b15237866640f291acbb716e148ce1358b68991f0efc5bd4bb7991e2d9c0e48129176e2d945b781dd16fa3e5c918c6071f1e389e2d88b80991f)))) (q (q (q (ReplayFast.packedGroup 6 0x3c22721c2b3170201ac2198e429f0f1c142774bb78872161c7dd49bf860e2eda1b7c36f0c71165e0ef81dd16c641245b2423380b2142420e839d0dca1bb46b54231944622345be823316f614245c0822f0062007c2cb83ab075a2dcc4df8f8708de08c24dfc41f16ee45741be922a8b2f035c21a83a30b2e26fc03e8aac937f14241e88e45137d497620f8429084a2de45ba8b7701221ca292dcf7f00e148e61329174a45b14340ec8b75083631145bd51e7812201ac21b912323830ae494151a98dc62dcc220918b16e911061d6850f073a11045be841d0889110693f8e27075a143c0fa839d0882019c16483db155a045c5b9817722be18e437a915d22fb0244765515d873a2ddc20c84449bcb10f403582bb2506006c3b0872d16fd191e21e825316ce018403582c70c8e2dbc08692831bca1d845bf464782da017404481d9083a143c1ce806b0556191c3288c291b7e067c36091c116c9387e0868e1ea2630f7408a80809bff0aec6ff4fad84be099c5b48de116fd3a3e07b817700e10a561298aad022a01ac5118b6b226209845b88b691f5a0dcc14a8e8ea2632dac29d8b711a8e0ad438f8b6ca0e30ac413b504b96de401e5bf8ff58b5e2e027c0d007072d0c2e0878080847708ec010830b16fe35443e9c0210e5a2dbc8e1825316ce03f41c18b7701122dcc5bc840f08322dec28783c3088a1f4c37692390dc90c2e11d838316ee2dcc1bc830b16f210645bc83c5073a094c5b38b7b0a1e111437886d520962da46a49260861708ec08791d4847710ec89a823b16d6156c2a98b8116fe16b45bc8b7f0ec20184035810f1cb6462471e926e847710ec2468b63091244d40358a2304762de4838839d06162dfc2a78d6717020acc8ae8f8116c90c2e838823b16f210ec1298b6700d61d847fa830b054e0aac9418b6e861744d429d848d16c6075c1ce8c6522ba2db41858b64a0e308ec5bc8c1f883e307a7fac26304ce2da46a48b6e8477123460f825316ce2d8c0eb928504753dfe1e88b7a9a1f457c5b9406b80d62de40e981e516ce07bc0f581f316c63dfc5be913116f637dc33286c11a1d0e7607d80ff07393c261298b669cc314342764b87875e3b0a1b7c6f5088901ae0358b6b1cc22ab47848b7f1fea2dbc5c38e61155a094c5b38b7b20e219940f78b6302da0dba838c6e320e23c245bf8e61155a01ac5b583ad07b22dd45b9854120c13fd67848b7f1cc22ab41298b6700d62dac0e98267055603f48be83ad07b22dd42a08ff5235145f60358b6b1e122dfc13390719e122dfc5b988f307922dea831c42722fa2dd2784ce61155a0f7406980809cc307940f781eb16ce2d8c7bf8e610cc2055a730ce6116fe07cc5be925b03de2d8c0f58f7f03ca2d9c07b90631e122dd48be8b65010a01ac5b5805d03a618d47168b6920e239628bec42b08462e048be8b76a0e301ac5b580e5055e0aac8384f0983d62d9404281e516ce03dc0f98b7d03de2d8c7bf925b00d62dac0e980e5084e40b44e08c290cc22dbc157863516da38b47848b68a0c70eb45b9803d20c640b28bec383209d41c65b68b6f1e130a347844e61a0e203dc7305071a4b62dec0358b6b04d20f5403b862f0cb60dba7fac42703e62df271dc0fd01f20e765b3825315590dbe0e981ef03d60e745b1406b83de01aa0b0c03d16e501ae0358b6302c22e041b791e71c750dbe927836e9f6f154c12b4e3b96c601ac0e980e5155a496c73080f716f63edc330863500ee01bc1ea83bf00762dfc5ba87fd16d105865b18e3b02c23dac556816b1cc13dae5b18ed784a644c45b34e3b81a6007c6a98e61155a2d8c0b58e3a9cc307945b3439d9efe37da1b7c0d301ca3fd2035c0d301ca0e740358ff506de4a021cec36f16c6034c072925b155a354c00f925704a90dbe1b78ed7155a496c035436f81a6039412a801f06de354c92d8aac86df039412a8031003e096c069806b00fa0dbc943855b07b22dfc9318b8086df039412a801f01a601ac03e83ad044e2da412d853b03a62dd47b5855116fe09b45b88b6f06de2de420d839d0dbe19846fb81eb1efd0dbe0728255057a089c7798e6106de0a8a7b5cb7501ca095400f80d300d601f415e8b6d010e08cc12d81d3170210a4158855d075a094c5b383dd16f203fc88d4ed79ed614ec76b85510aa62e048388b74a26305b45bd507181a62dcc17c926908520dec1d783990dbe07ac0f986611efe45f45be4ed784a205445bf8ed716de09b45b4804f04853dae06980e51ed6095a1dec429170101ae072806b05b7493c12d406b877a2dfc556853b0aa2154c5c08b75085201ac5b181e316ce03dc928415b85b62dba035c3bd16fe15445c0855316ea10a4556806b155a034c0728255044e2da41358b6f05ba2ab45b8826b06ce2dba035cb75170214ec0e982f902b61994371839d073e01ac00780131bb60ac489843bd955a03941378b6916e20c148384161a1562dd407282570aa22dfc5bd83bd04aa0be429d816116fa07c40f38b6316ce48b433286e3202741845b94161a1562dd40728255084e49740b08b629dc307bc8094e3b955a074c1138b6900763b840f281ef03d62d9c5b18f7f01ee38ea770cb6904de09ac5bf8ee116dd49760e980e504ae0954855853b0aa20be45ba8b7f02b60ef433286e307393116622918ca4b72dec7cf817703c6) (ReplayFast.packedGroup 6 0x3b5c7cf8aac800b031c5b180c30232001420b843b086a10bc5be8b7716f2077c044839d1bb1001600e8743000a2de400690b9155900360068b6f1c7600bc3a183ab0a76031c0618b7b1f3e05643308635239a2dac2a98b7f07aa4742006c00516f200bc3a183ab0046009c0358295022a1ca46ff8e3f215100160178743075614ec0638b6301860e740068b7d16f62edc55689b902b23e7c1e88b6f0cc619841198db10c6a2dac0388005049d2ede129823b02da2d9a4dcc0c702b219847cf86351a9900361ce802f0e860eac29d8473018e2d8c06181191446077c20e8dd9010a00345b28b6b025e15623a1c0c70e86198431a8bb7155a26e45b5823316de38ec60f8b791f3e353671d8d0e983f0f5c7cf8b7f1b762dca119c02d00d60a5415b823293732edc55687430cc218d43318db1075a030c3fc89b916de02fc14a4bb78e86199437a825307b22d9c5bc8b7b23522dbc14a8de524e126e61d680c70186092c1348b7f07ae3e7c6878b788497092c03947f984ca48e4125c00504951d0e0638b630e86075c5b38253155a05660638b6302323e7c0ac4743818e2d8c08c815c852b0ae40638b63018604640178023004e01ac51180eb0e524a0c076811116f22ab45b3816b03ae05546ed8661010a000431a8b6500e204bc09883ad07a6359c5bf4233a4ba2e042ad8256818f08cc0638289858e2e02063c233018e0ae45b740c7825a04ac0168a2305122dac0638b750ab2057c12c40c785122dac71d8295155a00b4095812d0e862dc40948b65025604b4061802d0612031c12c4743944609c45bf8b71061246f412c4295846603547714289a48638ec144823301d204a45b28085005e0a545be842b0e862ab44838b750ff214ec29f8d4d07551fe64838b751c7603543fc8b690b5e353472d49079c7615143fc8b690b62491c5bc4743851201740948b65010a030c36e8deb0c9e36c43a18b750a8a3fdc7644743851204a45b28085018608cc074812d025600bc51183270ce70eb46b384cda4762dfa193c1610c950a561938e3b003a0a5455685af0b622dfc6a88b78852b0a2402e812916ca021406186dd091a2dd46479240851308cc07480d502522d940618023004e02ec0ee81d516fa2d9c76582531f620b0c5c08aad16de2dac132848d16ea323c6574233804e008c035829501d608cc5b38f8f0ce62e047319278846719cc5c0832702522d940ea82330ce62e04013802300d60a5407580ed05122dac02e808501861522119c4cd16ea19cc5c0829505122dac0948b65010a04ac061802f0a7614fc1d58b7f1afe0f5c1ed8b7b16fa2dcc5bc8233155913363398b81099a009c011806b052a03ac076828916d604a45b2808501861514214874316ce075479d8ff88e8703b41298f8f24b232bc5564673804e008c035829501d603b41448b6b00ba04a45b28085025a04ac061802f1446181c2e98b7d03ba1d0c5bb8423096a3e1c72c44cd804e008c035829501d603b41448b6b00ba04a45b28085025a04ac061802f144636045bf84cd16ea359c1d683d707b62dcc5bc8aad16f600f41328b6f1f622d9c0ea8e8f046618bc5be8c1f0dc91336013802300d60a5407580ed05122dac02e812916ca021406184cd17021514921842916de3ec45b381d50a93193c389859c899b00bc094812b025a0a54013802300d603ac511828916d636045bf85490ce603b402e8b65010a030c2e9860716fa077472c8705099a2ddc3a1c587176d13360ee84b509dd0a563a1828916d604a45b2812d073a13ac5bc8b81085e10c42168b7516fa13345bb8545096a36144838aad01f203dc5b78b6716f60efc14a89b908963c2a483cb65073a2de42168b7708622df425a842f1702094c5b380fd16de241c8988562920f2dac1ce8b79085e2dd42a289069b0b490c5b789bf9df62dc23a1c743137e2dc23a1c41701ae0a245b5805d02522d9404280c30c9e1b743288db11bd61bac3a18b811b0a10d42168b7516f2151471680151d92490c5b7927305b938b620b9259073136160948b6505122dac5bb8417010a030c02e86510dd6361425a8b7d08762dd41bf83ea9b0b105c1f64743882e10f421f843916ea2df45bb84b50e853606035826704d22dbc9418aac976f100c1ff84d3098d19ce511867316fa108c5bb8bb70ba519ce511848d16ea19cc2108b768ce716ac2abc5870ba513ae011802700d603b41ce80eb08662de2193c12b025210ac2148b7d1afe2dd2144d2570511031e51180c7170210a429d80850ba615345bf83c1246a187a061c0c3249e030c1538289805a09520c5c15d1ad2461a063c5570ba5030e05e82a7023200bc00e8023004e01ac5b582b305560abc5c08b6f16da390c5bc80c31f624a0c5b38aad018e0c7c176832d064e2d941448d8116d2181c2d5803b04c22df428684eb025a11dc5b1840302d62ddc7169145031513ae0658a231e0a2dd41dd8c0c85132dac1578b6d018e00bc0138023003a0acc5c0802d1446162485140c796d60aac5b7806b004e0a9c061802301d60abc5b682b3170200b4511828b1b0a162416b912d06b1030e5b582b3170210e45bb843d16ea0dfc21f8b7d0046390c5bc82af16da0aac5b780cb018e031406182a7023200b42d1828905160a3418f832d16d22d9411084b5031619c4339861d0d8200ec2758aad0a1a)) (q (ReplayFast.packedGroup 6 0x1d34075839f011a07545b2439f886601ac0759249001a374a15fc43300d60afc5b582651f5a2ab20b0c43300d6094c0898aad02c209941b1cb6b057f0b142a8867482c32dec0898e3b08660d8c0b08b6d0c5e1a741cf8b6b058a0afa0b0c253155a100c0b0807288070f2c5b9439f80d60b1c1b48e9c86c7094c5568113086601ac04782c123be397c03380e316ea3e7c03b8e49230e2ddc5dd853b20250afe03580650aa246247e08b6d1eee2da2144c45709b2116a0acc2b702b108de6d18b6484670f5c5bf876100d61ca48924131884e2dd41eb9062818f181c5be8b67155a05ac5bd850b1039030e08a8dfe801b0014014801b005602443b08b7716fe10845ba854f07ae2f52002ca23005e00145ba800d16ca04bc09880c3082e10a4213842117022df45bb84c10aae100a061c0c3170208cc12740c384662df415f8289001a2d940028b75018e2d8c00e802301862dbc7328b79046e2d9c78e8d7d155908de15f80c324ca2dba061c00516ea08dc5b5854504662df415f8289018e2d8c0618023004e490c08c81d716ce094c7958aad247e2de215fc23716d600145ba82c71702151415c82bf16de2db49218db70d361b8c35e42898046009c03580ed073a03ac2188b78848b162c8ec423b8a8a490c08ccf3b048a0e7a006c00d02322e040638b63010a00145ba80c30046009c03582bb09d608ec0759283022204545568b6716f205ac20d8c28847704645c080c716c6076c042800516ea016c0618417087210cc3288b7716f21b8c11d400d82322e040638b6303b602140028b7500b6030c5b78e3b05121944371800d087210cc5bb8b7904770dfc92c8396801b2dbc71d80c716c6076c061808500b60a2432886c10c921a7c0068b7105f208ec08c8b810c0e2df42208b6d046e2dac11280c716c604645c081db018600bc0358a230c0613bc27684b3096a2ddc1fe8275063e0d641b4836316ce17fc286840516f111060638b6302322e045b7860716fa38ec0ed80c3010a016c14486510d8200bc27784b3096a2ddc2c58402851304645c0800516ea109c127c60716f900365b7823b046e2dac0028b75018e2d8c011802700d6003420b841b1c9e03ac7c78aad0e4e2d9a006cb6f1c76003211dc289023308dc5b580c716c6076c042800516ea030c2a28429023208ec5b78907099a2ab211dc2b9023300145ba823716d6151408c8023004e01ac11d824f01da0e7471d80eb16f22dbc218842d16e22df45bb83671d361d02127c0c716c608dc5b5800516ea10a40ed80c3010a016c32787130a8a167211dc00516ea10a411b8b6b0a8a031c5b181db010a030c08c82f91bb200145ba80c716c60464011802700d603b41ce80eb16f210c42168b7d1e522dda11bc02d058605669278254801b031c5b1808503b604640618dd8800b08ec556800d0a76001417c80c716c6030c0178023004e288c1278b6b16e2056405d81df03ae076c0a98b7d16ce2d9421d8369025e04c47b88fb116da2dbc1128265049a3734317867300ed05660638b63000a093c5b58b7104762ab40ac800d0a760be402d80c3005e0074011802700d6288c266823716de1ca41b38b7906b20e74176844104d22dfc2a5854f0ba62e040988b65010a1522220c02f004e008c00e80c7000a030c006853b02b208ec55684cd05f201ac5b8823716de0d9c1ac82ed0e522de41ce8c6516da3dc484e4237818e2d8c5b8823b155a003429d80c3023238ec132823706d22d9c0b58e871fe508de00682370aaa030c0ac853b04762ab400284cd05f200bc00e8023004e00b40358a23088108de0618e3b02b2003429d823b155a09946328b6d099a2e042d78b7f001a152c5c0800505f200bc00e8023004e00b40358a230b622de41eb847321460d6411b828b1c8a35bc22a84051e45133615c82bf16de2db471d826518c9093e006800505f200b42ad85531c12412a11dc00d074a093c063823b08e612420acc0c716c605645568ed702b22ab420b800d0046009c03584cd01d63e2c16390a8899b1c34087823b16f210745be424f818e3daa0acc0c7049e3e7c0ac4441a1460d62127c417001a001417c8027005a01ac12780d508822dfc138826916de38f45b544418aa6153c5b58b8104ca107c5b789bf16f1093e035825516d609a41328b7f16de153c92e8b8082b3056405f80c9001a14ec0638b630186046403b8df70cc23fcc5b585530999056606480c716c6046471b400d818e2d8c08c802f001a0eac1278b7907b22ab47cf8159019202fc6fb8db9183d0566017800d0756093c5bc83d9155a2dcc01e80c71f3e0f5c5bf83ad16c60464011802700d611045be81df1bee056433080ed01f218d40758b6f00ea0adc1348b6a8883093c5bc8023004e4a2c017800d0756093c5bc83d9155a0f5c5bf80c716c6008c013806b1c7605640eb8b671f1e3b2c9108b80849f00340638b630046009c1198b7d049e075c5b38fb124f62dba127c0c7049e2ab47cf839d16c604646fb82958cc218d4687424f805e00345bd83ab018e2d8c08c825307b63b5c5b38b7f03ae16b46fb8b810cca379437a844116dd08ce23980c709ca12420acc02f001a0eac1d680c716c6030c08c81591bee36fc330800122e505660638f9e801b031c5b180c30232105c21d8435085e2df45bb8b7903be02241ce8dbf16c6) (ReplayFast.packedGroup 6 0xaac71d80c316ee02240078aad001a09941b1832682a72e040038b7505760f5c92240c39702001c5ba842f00ce003c55682bb00562dac132806b1f1648845b68b7f07ae3d8429d8db716e6373401e862f073e48e2006c00716ea019c15d802b16d6003c55682651c7601ac20b80c31f3e3e2c5b6815316f200341188b81084a2dcc5bb803d1ec201bc1eb862f16fe373429f8db682a7054c5be800716ea019c20f8419170245f45bb423180d6001c5ba8067001a2e042128b771bbe105c7c590a8801b054c5be800716ea019c0068eca82a7001c5ba806700d61074215842316f22e045bb82c71bbd030e0038b7500ce003c55682bb00562dac132800500d6058c17c848d16fa1074215842316f22e045bb81311bbe0b045b68daf1b9a18bc7928b72800f030c0648006818700ac5b5823116f2030c15d82ab001e2ab41328e3b191e186208cc2f9000a01ac0a98de28187151412540078186018c08c8421000e2dda08cc23116f20aec0158b6b0556003c55682651c76046411d824b8a8204c45c0400784622de40078aad00d6377c647823116f20aec0158b6b0556003c55682651c7632bc5c08131058215045b68db70d363734371862f0736001c91c40c384622de41ca82bb00562dac155800f155a099471d824b0a760e745c081310ace1d84061842716fa3b2c5998560873b0aec0158b6b055638ec1ce424b857600ac5b582ab1c76092c5c0839d885208ea125c23116f20aec0158b6b0556003c55682651c7604c42a083c11aea2ddc5dd8b6d1b6e37343178f9f00ed08c61ca82bb00562dac155800f155a099471d806b247e092c1dd841b17020e745b6808f058203ac0318b6308821d1c118439d80562dac0078aad0576099491f8b81072a092c163839d08822d8c777808d16ca0774127444183be093a21fc4bb03310e760158b6b010e106c0078aad07760aec15582651c7608c602c8eaa82c300ec13580730c5e1a747bb402b8586019415d800f155a01ac1188b791bbe2ddc0158b7502c209ac4f6402b84622de4032806b085e03ac015876116fe154c1eb8ef882c308c45bc80650576003c556806b073a2df421880eb0ec204c45c0843f075a05845b48fc1176a1e7221fc00f155a323c3c7439d801e2ab46478421011208c45bc8065057638ec0078aad073a04c45c082ad099a187c325853b00763f045b4439d8576003c556806b0ec203ac2198b810a7a0ab42cb8d7484630aec164823124c22dfa118c2bb04621544713423184622dd415d82c900d649e412b84eb0ce908c62a982310aa601ac21e867485770aec5b7428985121f1422d42bba4e63b3a129ce8116cd056e11e868f0c6d030e1e08618801f056c29d8647001e030c5b7400f8c8e056c29d856316ea11045c0800f16fe1d84030806b04a62de421980eb16e60b1416083b306f62dac5b682671d4a36da129c00f24fd056e0078b7f0b32158c5ba800f16fe056c5b5854108822e043b0806100d6030c5b785b904ce2de421980eb16e60b041d98b6d1c9a36da061c56316ea11045c0800f16fe1d841298b6700c201ac06182bb0aae2de40758b77073a106c1dc843f06fe2df41cc850d1a89193e378844482b711045c0800f16fe1d84030806b058a27ac32380eb08662de470785b902b5191e0078b7f0b3304340878fa68ac7003c5bf8441170237945b78563021e3a9a2b1c441170210f40078b7f0ec2018403584ef858e03aa220c00f16fe110429d853d16ea13bc931453180fa3dcc91744ef821e34f2220c00f16fe13bc5bd853116d611045b48263172d11062208b79248e2dbc5b882b91c3d14c629887fb09de2dd4214800f16fe2dcc1d9837b07321b8c02f825316ce3f1c5b682b10ac640343288e3b16de3f1432345639f8e003c5bf906f20d62dbc14f8b6904da2362298c4ef001e2dfc2cc876100c200142b1864f009e089c01985310ab9193e2cc800f09de158c5bf8647209a4492323c00f16fe2da42778b7508522dcc1d9837b07321b6c34f8b6d044641c2277c4ef085e2de4220c00f088113be0078b7f224a003c5bf876100d64702007c64916f215245b186631702003c5ba83db0a9e413c7b080310fa62ddc8558b7d16d6191c5bd400f8c9e2dbc8e1864916f20e741298b670a922d8c5bd841b03ae05b41db84ef001e446a331c64f16de192493544ef82da0edc277464f821a02045b9864916f2094c5b383db16ea48b45e68b7d23ce2dda324c3dd0615155e21c82bb250515265b880051bf913be0eb8f80857f106c1d78e9284972dd45b582ab00be0e7420b85b1170210e421f8b7716fa02241bf92591b92001403581d903be2d9c5b18253155a461c37086e31b6218e415f824a89d72e0421c8b77087e2df492c837f0112017c1ce8417045e2db41548dc9099b1a5c0ef9280888316b45bf423184623eda201ca23111a44da1cfc3cb16f50b6e13282ab1c7600140358df90d2a01dc3fc8f9f057f0be40b1416180760ab471d8caf00e62dac31780650d3a01ac1568f77195e2db48c48b6a82630afc0878aad137e2dbc5bf8b7102c20b6c5b5826516ce0d8c5bd817710320f5c5ba8b730c0e2df409881d90a1631121b1c40316f50b6e06a855105b50afe2198b7f00d60d8c5bd8b7f16e226fc5b782bf24ce2ab4155805d02c22d9c71d843300d605dc5b9803d058e))) (q (q (ReplayFast.packedGroup 6 0x27d42df82d106ba27dc36291f70d7609cc190423b9c8a08de11b823b13ee08fc26c89d2847f18342d385a90bb61fcc3f8897509ee0d5c62880ea847708dc2ec89fe846f17642ed859f0b4a168c3f7897313ea1fb427b860d06ae03ac11b89d109b2148a11bc5d908a22742119c02f00420512118c139027622620c1c183116a04dc4a34183827204ec44b4159885a101c200415790e221820aac091086e3ea20a9c1e123dd04c659e8131177e05d456f413182de05a4564411790a20f1c5a740cb8a5e15f2063c53521ed030e08a8d4a81833104444406b85061652015c3f90b2900465768c6304c23162007c2c71f5d00360919192800f17d4872400581fe3bc2001c00505f200ac5b5854916c6000c003800d1b4e2da46b98f98801b001417c802b16d615245b1800f155a00445b3816b0006032c00380ed16de0aa40068b6d16ea097429d9250800b00ac5b5854916c6003c556801116ce05ac001800701da001403580c116de045c15682a9001a2e045b68b75026208bc1e091d1018618bc7428b64818300ac5b580030a922d8c00380c116da35cc5b4822702b103060158b6b018215245b1800f155a00445b3816b000e03b4002806b045e030c5b28e55006a00ec5b4828d047d030e1968fb31ede368c26a89b080572dc42a48b63001e2ab40088b6702d6001c076802b16d200ec00182ab16de0d9c1578b6d0182001403582d9051e0c5417c8e5516ca0cb47d98fd71b4500ae00182ab16de0d9c157802b16d90306001800f155a03045b582ab055e09845b78b6d16d22dc41b3802a8183000c06580c08023000c003811116de0aa45b682ad17020aac5b580cb001e2ab400884bf0c5d0046003811116de00345ba800305562dac93b89ec801b000c1548b6d055a2e041558b6b249e349a001c007000600440068f191f1d00461188b6f001e2ab4132815516d50036001800f0462001c08b815316ee2d9c0c18b750a922d8c06a8aad01862dac006862f0cb6373400884530466031c5c040119ec214ec008815682a710942118ee4801b00340a940c3801a001c06a92530a922d8c0078aad02d608c45b7800d000e03b406a806b237618bc34e823701862db211bc23116de0034001818316ea09746938553200d05561188b6f0006003c5568155246508c6001800701aa01ac08a925d16f22e0420e824e801b000c064854916c6001c076800f155a0be40068b6b046208dc0888b6702d62dcc715915e846f000c17c800d16d603242a48b63000e03b40078aad16de09947cf8698846315245b18007001e2ab45bc8f8f022a2d9c3938b6e801b0be4064854916c6001c076800f155a00345b4823116f23e3c08a8b6716de05ac7f891ba8463060c5ba841d083e2df45c0855b0805003600380d503062dd43fe8b7f044e095c0068b6f0ab63fd20c1c429084e3b920aac227000e03540078aad04ae00345b7827116fe1ff42a883bd16e9003600380d500d6045492e8b791702106c2ad8b74800700345b580030183493c2a48b63000e03b406a800f155a096c6d48b6904d609bc5b78b7f022a04442a98b7916ce3c745ba4003801a2dac2a48b63001e2ab4001816b16e22d9c1828e8c800715245b18003046e000c2a48b6303be2df40068b6b018208c45b79231000d030e1118c52800700345b580c10a922d8c00380ed001e2ab402c8dd3000600ec6ed8b6905f2060a060c54916c6001c07680d5001e2ab4002806b1446021c0448085018200040058b6d16ee2d94037822f065a3ecc3178f6f1b46196c25e8155136245fc75b400d8a92003c5568f9f0186001c076823b16de00341ad86330186001c076800f155a01bc14a800104a5003611d8b6f0186092c12980070a922d8c0eb8b67001a3e3a14ac0070a922d8c0eb8b671f1e03b40078aad1efe01da129c23b16de15245b1800f13822ab2125c54916c6001c076800f155a021c04280c116da2d9481c86988477030c2a48b63000e03b40078aad02222d9c0eb869916e20be41b38231010e021492542318a922d8c003811116ce075c076800f155a016480840c38a922d8c00380ed001e2ab402c826516de2dc408a811106ce2de45b3816b03ae030c372862f0462000c6df40c38a922d8c003811116ce075c0078aad02d6021c042924d018508c600380ed001e496c5564183844e001c06a825482a72dcc0078aad007a001c076800f155a0014035811900de3e3c12940c3800e04545bc854916c603b40078aad00160a540aa402b851a0b62003c15301862de415d800716c600360ef927c800f030c5bc800d000e2dd40158b6b057638ec0078aad091a2dec5be83d10a120b6c327415382a62db404780c316f2001c5ba8067057601ac0c180eb0582389a0c1c2bb000e2dd40618b79087a389a0a9c0c316f2003415d802b16d60aac0078aad04ca38ec02c80870dba37e45b98119807a0f1c92f40c38186001c5ba8067085e01ac098876109dd030e0038b75085e019c0078aad057600ac5b582651c7601ac1188f8b16da2dcc01e80c30dd237e434a806f023236ba061c153000e2dd421781830a760eac1bc80c316ee00341f5423783ae2d9a0c1c0c316ee001c5ba842f00d6019c1188f8b16da00ac5b58225001a0aec155800f155a09940028db70d261a7c3738275063e0fb42598183046d08c615d802b16d6) (ReplayFast.packedGroup 6 0xa8238cc43922dd14c61ed92870aa600c429880d504ad1bf60428e788df307ac1958b148cfb0eec832466b81a6039c22d45878bae3b42277c9a91ab513b62378490898b071c0e884d519b511fe6b48e8a80df00e407b817100dd021e04382a90db908ee08a845a846341f4720918683ef05f44f541af83021f2c8a941ad85a208ea0bcc1af046226c419c8331066a17f470081ad03ee11fc0bc84c5108208c40d781ad03ee27fc23f44c583fa1864421817983fa04dc25b821702922f5c18a82f913161d9424e86fd0dee19ac33e86b30e3205e427744b7826e2b3223fc339046206bc2fe8e01035a26c419a82170292203c0ff88b9093a04ec5ef41f7835e06b426289b1067217f47008231066a11fc45a8217029220340ff813b03ed11fe2fe8e01098a27840d681af098a26c419c8231066a04f40fe85fd1c02085c0a481f797be127443441ad898a26c419c85fd066238040d78231035a263448188bf13be454c35686c510ce07e43dd41ad8bfa38044c888c5030206b40fb813710b907de444885c835b0604230813d0c32454c0fb86ab0d62364c33d86fb1e7a12dc0d6847f0846010c2c384ed0e1e18ea0d7c2311362131419c8331066a17f40d78983134222a40c08e011336454c35586b11b2619ec79e81ad07d2024c2098996835f131419a89a30bfa0cd41988339035e1be44d884c5046238044c08181108a04dc0fd82170292288c5e346f99c02229a0d7c335067208c419881af130a22ac0c0861922a6142c88686aa835f0cd419c82310bfa0cc40d7909f115906be4f387570dfa1bdc3358719107e43f437c86fd0cfa1acc84f8e0505ee06bc45146f98eca23643ab46779fde1d5a118c9b1098a0ce419883350bfa3804118893b127a225449f8935106616ee0fd85ba846317f419883391c0226c4262833515da08c447188e111ba237c40a88170b77127437c42318bfa0b4449b82311061144e2dd90f90a2508c616881f906c21b1433b81f9046225443d98bd08463253c1188d9a906320c441b883503fa0d84362867717a204d424387b295db0ce444d4adf83da066a566d14d17a12b262ed9014957b21841d547cb8d5637c48b441af907e05e60fd817b02f206a40d7851701f600ec73f87ca955b3b1c4ed473582421242390c5b30b6a1af233cc1fb0952366c33c867d0e6a1c842f385b30a2d25260858e5a846325241188836944707ac0cd49ff83fa06044f549f78bb215c42f149f583fa1eea4f6c6c51b2927ae8b6835e88bb15cc22e49e7826a228c49a813d090e26024e9c2af1f1127461e583b1159927264148173138305b455e49bf81160a7a4d8c3390bee17f419a84f70a4626c429349b98fce05224d8ced503ca24224d4d135166518660c0813d0c311afe0c084610d7d25ce4b986828d7f1afc8d9497587ae413a066c085096a108c06649738cbe3a2a42dc0ef1fd1060e0c1885b027a20d24a3c3ad00e5242662882130a4d18ce77e86331fa9241e0bd806d12111b1e1af86c50d8e1ab439a8f4e915b3ff43ab48899c0a07e46c5458781e20262262c33906621314456455589462722262c46f0bfa17ec2fb84ff242a315c4448355098a10e478b85870aaa125a456c331066a17f42fb84ff115a315a30cd14d0c31236609e880a911b11bc27f888c8aab15542d548ad83d63a62452c28b053d1c3638689a9118e07e4439488d9e923c5c248488988de315c2e981eb162921c64578943138e43144de48618a063e423a0c1d50e8118ce08986328a7b075429e439d807a0e72428c78913cd206604391ea9023079c77647fd821246023fdc337212d16fe08a85be8ff3106c5c340d981b2439a3f9c52f19551fc607791b68fdf00dc8ed47ed82d2463a3e9c1a1230914a626c85288f3b184484844eb8c1a13aa14ac1bb05290aee0d882ba833b07a40ce478f875e41023a6c169227914a630a85288e8f407481747438482090c11491468d870154361474181e243ea393c063011a07a4692443f83d63e2a0dcc1ed024606e421f42c18582162c79f4117822e21441df83b707622d1208bc1170e4e0f2c1e18b4c8e4f34041e88b40822f045c681471387ba370212dc2c304b51c3638681fb03fe22b2386c81110911af60fe90328d3313747a3469782722f7a347c20b06ed19d627083371ecd19ce11491d88cc714ac249465189b239da325d13f0549191e26b85228c6710cc0074117822e344a30fcc5108ae148a30cc13d035116fe219845a8b3314042d190ac8b2f167c79145338a5e14cc145456b8222086a2b1c493024244522b0c3110586472a2abcc77186605ac58c454989fe11bc7ab454580860e348d880968a83075c100453f82e63a8a29ec171232113be70182f7026e04ec45244eb89f613362d38608897f10946aa44bb806e01040218b0c8883035476e4403895a1bfc38186d90d060e5c06480bf04011006213850b072e1d2c25643ed8db618c41cb80bf00e10ef621683fc873f108c28584e8873b0f2c7398dfb1d1d0e6e0b98eaf1b6a3a8a1b1c11d0ca90c9e09390b085b7048c0cc42bb824607840cc4295820a0a3e02880ae84a715ac82c424f849e094c57a826118e9094e135825f15e5093e6368af104ca31aa125c04f00fd08fe1418331054508ee0fc81371ed908de11d8903047608dc2ed896f068a26841a7898d0bb2)) (q (ReplayFast.packedGroup 6 0x1822279c4f30e42271c85e89bc8e4313cc3e088af12c61c844de46998bae26bc34c8922909f261c4ca88af109e250c0d688f292c7271c4ca88af137a179c0fe873921261cea49ac0d701ce084a438c50301d51fd661787f518e605bc60c47f5985e2bc23efc345243a1dca3edc33709be175c87544cd8a061332071c0e3039d1f568bb83768f1711ac2ed82390f1638623e8d0c70efa08e409a87988f83437406c47b58c6643623cccd8921961f323c5c2c90f990c8e19c83228f1339a414e43219e2a438a06cc321067e0362296c2110a59006600c89348c67006431946c380321b0a21fc019087d055600c8154864f006419347838032414a3bdc0191bbd003e00c800e88db006423647778032456a3b9c01918011dbe00c914a8edb00646ee4767803246523b1c0191f550cf600c833c8ebf0064895444980321122174c01905d1111e00c844685db0064176475b80321ed23acc0191c7d1d5600c8f8a8ea300647d0474980323ec235fc0191e6d1abe00c8f2a8d3f0064765468f80323b3230fc0191ca103ae00c80ea8b9700646924033803200ca06cc9b3132a213c2e590090c3e26f406c860b0baa0c8424e8923135e27b47a386f709a61d5c4db466f89b211da30fc61f01b111de00c84768c3f182c2ea832112463d1c26c89ae8c3307e41b045cb81b21754190860b0fba26ba06cc0d910e213ce4d78e450032136430c40d981b213844d740d981b20c844d78f4b0666271c27989bd136e11842e5420783b63d0a06cc01906420d4c1a8860d09ee0d3c722861f0fba036422482070872168c3cf892c8c3f391427b860d1dfa10cc30f46198fb618ca2e5c92301563d34690834f12c516ee0fc81370d5d14461ae827305921ec2190c9af064215244e244f3a11a26f2276c339015642040e783e921b50c864d9892309da0c8430585d5135e0cd469a8651130e26dc45789bd0b76213a276c9b3064226bc4c38923136e17543058d35132a250c457884f03f21862190c9b3064226dc4e384ed068a258a276c9430bb642bc427432193660c844e2432381560a8a190c9af136e261c4e389950646270c2cf84ed1246416c4a182e30642179a191c9c70ad2271c2ec8923130e26dc4a182e30bc60c86399873b0d761b34191832106ba060413982c90f6222ba276d08d1c8a26f2267c019069230048ad868e88ef18cc72244758662172a1fdc3fb065a3cca1fdc3f90c0e164a015cf57165a173426983f900563c342644313803211d41fd803282bb133c0ae42cf8ba6076e00c8e6c82bb00643ad863302b9062e27f84ec830b167c8b8415d89e63dea0a3c59f0c1104c626983f91eae13246988477032d038e8a081d081c3160480040df860a0af2068c295037605140a481270d6d019e196819a80cb044484540198fbe40dc00c402585c204d480a40198032019418c401982621f7c00c87f50f821d443b187770936430c3a484e10ebd00663e080188047097c50740199f26019427280670fbe00948b380df01a2085400c87490ec61d643aa86bf0ecd00660118019028e1e2a012c33f0049019e012860f066e1e242ff4065868a0092031cbed158e09845f2405789ae39da012c02500ad01868838bfe80af015c3cc806100c62c4c3e887831661018e031879904ca1e0c4d4406380ae1dbc3cc80e100ca1f546548e110fa2330a02bc76f0f3203844c180251c22015c4d4826504d61dca02bc0e113061e640128e1100ca018c030805715ba2b6c12f8ad880af03844c1879901be00943bd8e1101a2084c0dd81b1033e266c3b7831300ce0194030805701c62c5c58d8ae9156a1dcc16782cb010a076c04a863b0dca106c4c6851d0ed9038e07089830f32037c012877b1c22034410981b1033e144403089c904be2bac07182f91f2d038e08f81db00c2019c595879901c605740c2818b0cba199418f8b0f0d3e19bc37181871f7a12cc59a904713a62c924e4c0e113061e640128e11062601841688b088ef71dbc3cc80e100c601843bd89eb1c22272412f8c4693d705d40b782611771279e0ba816f1779272603180610fed009601280190485260e3b7806300c200944f38f311392260a4f3c7830ede1e64032806300c2277e12791cf02ee05b4617825f15b526c657a8c1d02de32224d4c76f0f3201944d4816f1966098466149a980ca018c61582611861266e28890370639265e6e6862f24710e5e20d8396931b019c03280611642109c58d498380c601844148ad702d22b023e8c06500c209ac12f8b1e8f9f0b8456447cd867202ac152478d817601c2288c76f0263018c030802300321f040a5813086271e3418987d10aea405c3e6806700c23e4c27b87f50f821f3c24d85e70e721c5c89185108627405c3ef8312930314bc2cf8564929f09ac58f45cb9eb2172c2e785ff127f180c7a1462ba3ae18ac4fb493b927606940d18bdc9277000c0d08b9c881b103478d4935811a423a471c5f30bf2148a46ec43516450d66856835887670ecc90f48d99a22345c1d78d1c915b480c1c748a9810602245c646a388321114351809891130dec42ed00f0db5211623d8400872311ec023839088eb11dc23a803290833bcc074823a907f14b40f38522906f01ac21c8f42906b014c1214833a3da2b940eb8ad4906314dc1408590902b05bc65047cb82de31fa3b2c3310506) (ReplayFast.packedGroup 6 0x1c9416b84170b3e169c2ce4417924a0cfc392804105ae0d243cd84168e4b1c843488337124a1e0402083490ff6105e4d589da80831c84348892515b2183c02087fb0692182420b8acd0b3b0cfc1a483370ee6022c84c44178f5e32d43bb40418c1e1c843488925067e2b647d28367068e0d240cf85df0afe096c3cd8cb719a632443bb89db082e33fc1598609086e187c21d859319fa465c14880ff0b3a2ebc39280411bcd2b663908691124a0cdc3c087fb15ab1dcc566c5032159253e30788c68d230d14492894f066a183c4a2833f159a47944c488b112ca273c0c08690929f23ec7228925067e177c4ed8349066a167c2d1879b0afe46943b98777160e040c1524885a19e27ba41bc283208a253c00e80211ebe20dc2e788851eb120de035883707f92b364ea88b1218a272a264c08d012213222b0c15f0ac11a8e07a86a2911b0d3c4464ac983062032266c4cd0ee52b1e09e910922d52b0e08682a490b7384c42d4aaf88e6447a0f5c5fd0549053e0f5814e8e8f077c3a349e98e3a23ce1f180d8888f111c20a40db811e022c06780db1fcd0ece1d980d886af0d5c47949d79cd6371415049cd9ec22f242c947bb81b21eec77c83c501b126de69190a7092122164428198935716942d180ea85bf014c16f485993ae273424e8858902f205c64849a7940223340fe89ac877b11341de4449889235724cfce970b5526564ca859492db11cc6c649679732474c001496193e2127450047358b22164c29a83fc864f00cc1938734929f4114028823e923f0f9c1d18458911f07fc447488d89a22232447c1f9111d23b629785911a56157a197c1eb065d2366860841287732bdc4768c8a87670ecc86a891f1a1a0edc68243b391b20ecc68483b91a05247e1e183b11a29246690c829c91db0ed464648c78b46442a45dc3f70b29215e6798ce104be32ea3aec75d09210f3e6b28562878b215c1e283d507920f3c5a247bba2663da47ec87ba9143391421989c6910f2e2c55783b51732000c44381a317951f8e3f18c07076a302a3ecc7d915a1221e5ec83b517b521ce29787c690c72b0c12f8ac490af0f1442b83cb07862d7242bcb4b07a234323aec0e71b790f163ae8857078a0f1c5b0485796b20f3468e482f905e2c62424c11701b120f6667816f186520be66483bb199905ae64f8b6102d6312a3aecd111a120f4c5a3416782ce1d7458982651965059e661894f195101860b3826500c1059e5fb8167186d208669f8e7a8fcb035407282148fa300e401b80028f773da45a8470d8e1a1eec1e983c5166d1eee59f83c719ed1dd64db8b3f19fa0eec67d4311a26e0c42386ccfd16760f3467a4625a19a25aa30cc08f01163f7a234c757026a12e202bcd391631009602b8025107a128c4b68ec712cd009602b802508d2218c24d88730eea11dc26c885688d300947638856804b015c27984a3004a11a44cf88bb03f23832234c02500ae12a43f385db09e6178c39986ad134e231a012c0570952128c01287e5135e27a2012c5db09e6119c26f8485004a256202bc057123213cc02b883d11da25842f3873b0d9a1ce433487330d5a11a445081f90c32247c4ac446980ae20f44ac8469219e25b2234c05708d2259a02bc0571092208427985db0bc21cc435a87330d5a18944ac40578fa2015c27985db0bc21ccc356882e80af1f444d5817909e6176c2f0873b0d9a1ccc35689590efe1df44438e0b0bae1eec02b870c8fa31f444d584f30bb6178439886b50e661ab44ac84f30c4a236a3e8c95909e6176c2f087330d5a26ac39d86cd0fa2276a48fc13705ee09ac0bd487583f6247a312c5db218e189412f887490e3110c4ea45058a0a21c211ec621047913b607f84ec900f4324403482f905e25624d3c77f12b1224e44990bf210e269a06ec0e901b91f7e0778ac88c570cfc3ef45d98bb218aa454c41d158d226607f889880cf07ac0334811822620423b3c08511510e26017838881bb03743b34ac980863b6a1cfc1d9073d0d8e0ba8362800b07640024ac783b23982455c3d32421226620d8ec4802f022400b465582ea1952449c8ab101e07fc4624807900e2262417c82f1125270e67b8cfb075e33f21d3c02f074e270a3a8c35306a21d4255ac3a508ce158c7ae4a238a061dca16fc29705bd27fe2c389da93ef13dc1b4852493d7112c2298772939307ec28b4359886210cc1ac49c79e8a39124bdc5db0bb225ea4e2c0eb1dde141424849338bb624ca2b8c9130ae1270e238911492c7015401947c592c60a7226bc5d709ae1f124dec105054126de59c8b3b078233e24d9c109192526be26d8476935313dc29487729337041c14749958b460ff24c3cfc7130d2636029805503a11ee627f84d10f71261e12b82b70539260e06a80e908b1258e64982a09287361c74149239b0e44b22b8c86f0936217a24bc467092d055e0ab85711226207a487c3371fad23ce1aa80ea869b0144152434b86960d3407548af86220d2c777484f82f20a8a2e5c29d106a0a82262c01d014a1312296c5cb0a5a03aa319c60d0c6516a62d485a701d51c8639084f28f83048418847218bbe416c2b3890d0d330e948f844f38aea243a276c16521bd073605584e1039912e627084ec835706ac25c40d989e603642eb89af124613746b744f3932a13cc06c860b0d321f0442746338c66))))) (q (q (q (ReplayFast.packedGroup 6 0x1114377863d0e4501e6041805f11be333420e8b3901da01e40028e8880f30b0446f8ccd083a2ce41c58b19021a32fc1548cbd00f21bc43778deb0c7a09148c38cca848b03b40798ca504520914196856101350e2e46f8ccd083a2ce4076864f006e2ce46fc83a0858333545928cbf021a044402f82c111be333420e8b3901da166c3278b391bd64952160cb19006e31dc04188df199a2ce4002862f0741016e0008cc919a2016c665837f02062c6446f8ccd1672331c01e8ad71baa1bc202dc8df199a107459c80ed06de237c666841d167203b4222810518ee017c46f8ccd083a2ce437886ed1bd6016c833800480b7041c65f80d714ca0ab41548cd5197a162c02d838b07fd016e0838cbf055232f41568cd502062c6446f82c11999000646f8ccd19a21074000805b19960e0c3b58ba90206041c58c8cbf055a0aa403c8cd5197a1bc438c8df90583028c1608cc7164e04623b5ccd111be333420e876b0c8a1bd403c476b99a2000402d8ccb0706033c3918b19021a042c65f8c77055a0aa466a8cbd0e32162c6bd80f32056134c6528bef23c208a44b145618346318202dc8df199a107403c86ef0dce016a1d0ce8f199d016e46f8ccd1b8e331a000c8df199a334420e805b1752040c0828079163231dc46f8ccd167203b449a800080f32ce446f8ccd01da1112000c0590de21bb46fc8005000201c202dc8df199a334420e8b3901da020c03c8c3300b6077c6a1407991be3334668841d167203b406b80d5019e01e463b810b1cc62c6402c80370742332c1c185610dfa31846068b19006e2ce407680cf164e1dac7e747959cfa18c23b5c12914ca122c66786c302ea2fba2b0cb3911be33340768e8887432c6401b88df199a2ce4351407999a2076404188df199a107459c80ed1a8607d459c88df019e299402c8b19021a1f5c1ed8079199e14943b5879502e632b488883a109162fbc11585611c0d1f5e29287d69673237c6668ccf166f0f0c6634b35997e16c466a4b3397de267c6654b2d834e370c8184b2591be2c862d88ccc963716c465f4b158796331a51cc48d1991267e0cf81a318c2048c81d493582ee333a46fcccf021e04245d4811318ee331c58c803707963a3c318863d021e2c640848ba9013300dc0768098911b0cb465e481b98ee2c642ab81711b7a2fba3d8ced321b11e7e51c85fe840b18ac6b78fe5041608142e389ab1d791abe0aa86af0f3d0c960e782731e81073670286ab1be20b8c19c83230f9a09cc16483251eda05f40fa81cc89fb152427e84ff133d19ce0f2821a8a230ce4152829d014a223223ac7cd0ce61ec2220c88111be04dc40d4133926a110400c8e5f0265065626a819508e907de0fb81351c0a1aac3568df10d8a144475c41f789c202ac19c8d89039e07d40fb43878c22149447190011ca60e1c58a8b17860e125258ac61111c61494800838708e3123c24a847303910b162a882c51f810e1e8278d4f005e11c424881e3070e058a589c7b7135d2c3e260919e961b007c8e44b0996122c3457f83b716012c361dd83bf19392c2664c8afb07a2326a384c7091c0927b609d849d13da170e35686f70b852c1e09b81fb229d170e17a85c321a126a64d4892096071f440384af581ee01da576c2ab04be406a1d7c3af0c7e1b541bd838e95d708848f1825f240d0ad62fe82a3054a0ad482e4411811602442084ae982da05bc5814ae18912359a035cf590b9e01aa56ec48904552b5e20c8d6a86570cac7be44278cb61b642138ca320592b0601e807123f603dc63e49c1880a17fa414c2d1104d1d36570882913821d340b98ad6938320a44e08ac0923b0b4448e4ad995b230ec61e8b83208630e256cc16d190e2e5464190431909277e4ef816691db09f4151456b81d238d20e8c1d111da073a072c56b01ca384215ec2bd20de0a7a3e0ce6b15860202174c233028a0ba43e049bf8bea3f324deccc9084e33424d4c2d111ad019615180650549192e19c864a933f267c86c493b9276315449d8b8f179d1586174856100651f164de87c48b3b10f42ce498989a642ea476c1e10ad523662ea860b1a6907fe4a081ff107122ee46c84548fc70bac8a447d98fc61f62236c46d0e3b050c88944ef8a6a13ba2bec57d0e39223614083128b4347dc2ca85a122711fce04789be8b270a04191431389aa064c18940a181420814105860f1a5e164c3b940a1867e1d3c05043f18a020fc2050c60f1a5e0282315c4e10c1e0cfc6978d37015636248e2812319b63af43038f5681430cfc1a487f30142164c31547f389c20cdc3f9903c906f1ebc36147f3a38a048c7a98da28f5f00c484d4751848201022c9c9ab241d0cbe8fa82bd0fe508fe1988283047e02a405184cf01160bb4197875113560fcc2c947258b3e23b2348c615118e26a22e6c3350c2a34a47b245738d9e3a22015c3f900d6173401544b793b625142b988b10d2227540208999218a272c44689cf128a22c44928837131212dc42a457380821c942b380250bbe35dc2b9852f0b3e43c406c472580822664458869113aa25940fe8e0c8d2325143f3867d9396433c42a459d9e360f8220bc265082d133e29a88ba898b0cd426740cd83ba03321fdc3390989034602880d086271324189402b87f600aa20bc41b0cf9060e0cf818282c303e40b04041868a1c8434889250082) (q (ReplayFast.packedGroup 6 0x31dc0a981c4848b119c6d0423598ee3a2c15d8c60837b333c0838ccd076e033402d884c819b437408381bd019a332476383ad199a11e4000828f038b2ea466387f900862222066cec7075a333423c805b07b62c646638f63007a47ec6a0863119961a2c06641bd820e3b1c6678ccd00b60f9c429850f0a1231dc66881e721ba47ba0b8d1fb06fa28f2083cec708aa041c66583ad198e0df423c805b1c0207145d48043071a1b4436b86d90c72461c3f88cc907b22c62083cec702070004216845881bb1d2c25740cd86fa0e3204dce8b18c102661bf84210a2a1fc202dc00100b631dc04c8ccd020e2c64667883d02ea078c5f78e710136033410d8d97093e119c06e90a4819b016c63b8099199a041c58c8ccf02ea2fbc4dc81bd14ca34fa04dc05b18ee041c58c883d199e05d45f78e710242078c04c8ccd000205c4225809b011a06c41a581968137026c65f805b18ee041c58c883d03c602646668171089600043aa8cbd055214746688507199e05d45f78103175203bc02c8c61201603346658389077905c602d8c77020e2c64667817517de000441e81e304360d1473841078132333402d8c77020e14746688ccf198e021c1ee83d919a633248c686db0d1638c472b8bef22c632920b4ce3118ed041e02d8c77020e38c45f74107999e016c63b813502d230cc6ab9027020e17d42708ccf0aaa353c42c4107826a016c63b8ccf02d230cc6ab800103c6400c8d78103039e0d1478a410380b631dc735810281330264735810682a7014470e41078132016c63b810382062fbc6d5805103760a54000810703c63a7c10e85cd0429041e41e8b18813302646634103861a2c62067cfdb106d02660008099075a0f1c0408b188133026404dc05b1db231da04cc09916322ea404d863f0e45026e58c8deb1bf21fbc593830d17de015404d87f9199220f42458d6281372fbc090883c81332ea402180990036013c0268ca517de033c04d8cbf195a03cc346863f002a375204dc04300b631dc04d81030daa0e4c23d8cce820703d402d8c770c7e1bc46788445033e0694283815318c101e603c86d0819f000404083db199e410c664409b883e107466a876319a1016e00089351632016c61981651c5e2fba04cc0011aa5016e02d8bef02e6333a043c0010101016e49a8b1900f6000606780d3013231dc04d8ba902062c64122819f000205c440d8bef00a20ba2000c09b1752040c58c8059020e32fc1608cd1013231dc0ec88df199a143402d841d00022ce407680d3010e32f411a8293164e2bd431786350d0a0cac1018c61059a1bf2043c05903b2143420e8819010e1a146fc820305a22bd211ac00101aa08d41948286848b026c2ab8ba881370b04668809918ee237c666850d083a2ce407684450dde18f404d824517de026463b805b01a6067c0d1838a848b237c66682c119a2026463b850d083a2ce4076803f034e443c04b4099848a18fc06980d501ae1afc5d4810b01322c62122c24517de034c06a80d70d7e2ea40858b19167237e43f8830d82ea333a122c0d301aa035c35f8ba902162c6401b80010ba22ce446f8ccd019e299409282450d860de46638f1123620e3a122c0d301aa035c35f8ba902162c6401b8111167203b459387950fdd016e16080010ba212cc02d824518c2131c2fe84d3061a2ea40d181a518ee2fbc085811109d2015459382a5119d13a600084b300b60914630830d175206945f7812505824154750430d85820004259824520aa318402d819f020a31dc0d08bef024a0532122c05b033e1be4000405b91be33341608cd100b60c3463b855717520b041228cd0861b237c66682c119a2107400080ed01a614340ec830d186613a43608687040205b4667464fa21e33c22abc00101a6155c186c12b061a058a2abc8df199a0b04668810518ee14340818b19167203b461985570a821a0c6fc8ac1198d047e08f8c328c8b069c32242c191be333466386ed05822c648fd862f0db2196c3fc8cc9091a193c6194641857612cc260905119950b063768cc71672237c66680ed0206042c1608ba918ee33242468ccf1866143c0eb8b2d17de013438c863f0c82197c38186851d1612b42a08c6108f2067c685471991be3c4466646ed8dda042c63b82c119921234667816d18650b0666381031752010c46f8ccd0ff21b6c373863d05811bb600086ed02560c3477446ed998e237c6668b190dda33243fc86db0c7a035c06980d50aae1afc3918ba88ddb123441e464f80023a2c8418c608743143c0bb8e391d1d00061d08ba911be33340838cbf000216c43038cd487430e8458c8ccf0002237c6668cc70c9e20f48218a388c9f0e8458c8b391fa119164cf8bee8743333c0008b3911be333407680d30206042c5d48c770a1e331c1d0819f034e068c5f78c61133e0b6c2b0cccb096610642b990508743040c5d488df199a331c1d08cc9199e042c63b850f00022ce40768cf10c82191434286f5088a0324757816d091a30ca1d0c8df199a106c0858c77199e000459c88990de21bbc6f586e70c7a3aa4160c1031752042c63b902b17de03b406980970582067c0d184b307170b6c63042c181da034c815809720fa2cca03cc6d90ff1000646f8ccd19a2000402dc509199d000666880011992016c5d4807918ee09160858b1911be333420e8b3901da) (ReplayFast.packedGroup 6 0x1b74215860319a9055e21781e31cbe39c428e851f0a420d0448440bf801a3324663807b00b629940b4802f024a049c0918c61017e055c58c803d036e33340dd8eb3042906ee21783d71acd06de0ab8b1902d2048c6308cc700b63acc8fd40bf824e0494017800d1992331c6678a65075a0f0c1e480be82d3331c667800102d20eb41e581c482d305a46308ccf0136141c02d80011d16199433087070c6a12b423c81d7036301ec02d87f1029b05345d4416980f605a415d8f63029105a60b48ccf001a3324663807b0136141c02d800118ee14940d88b19020e18d436984ad08f205220d8c04d1dbd05a603d809b0a563d940a44107807a3a3a006c09b0fce01ec0838ba9001a08d4619400d82a2000403d81071752435c1ca8cc70136016c532849509e213e40bc800d0a36318410c8ccc820f0e5403d809b0a0e016c0b48ccd020e30cc24a84f109f2147416d8c77036e3182083c1b10136024c26c8107082506c60d88ccb0842000403d828f1752331c021837b199e0ec44568ec28363000403d828f175205a466683950136141c02d8107186606c44de851d18ee06dc8f98c60836f25cc3a0410782d233346678cc7076201ec04d805b20ae2c643f8862f0db24634668851d03e231dc3228106836301ec6678cc70762026c283805b1d861b7c33086d31d1612c463084b702462e7a0b4cccf198e0ec404d8507083603d446a844482af0004717415380b6333c1e88fd0817f3334669842f1acd01ee04d80bf175201ec0dd84db206901ee66380bf175206ec63b81b518c2075404d819f0a0e016c03d8b19007a03dc10086831bf201c408fc3cb199d01ee05f8ba900a2000476f80bf1752014404d800119923c04663837b199e017c05f8ba9037631dc0da8c6103aa02140e18051033e026c0008a650162054c14b8fb50a36329465e8cd10092088c8c686db0c3601ec08f41538a0e016c5328cbf01fa08043418deb231a146c66840cd877e333a05fccc7017e03bc0788169163102fe667819f000202fc61980cd020f010c02d83cb0e7d040e6a0848e819b01ec58c40bf8086067c77a819f0136141c02d86610d0a3a2c2a08c61036231da04dc05b000229940a983ad02ae331c0668107033e040c2038ba900861cfc58c83dd07b201ec6698cc918660dec04d80970c7e18ec6f5865f084e3dd47458cd119aa31840db86011381026e0a9815700b60eb4083819f020603342038ba9198e010c39f8b1907b23324667800100f630cc05f80f11f9231dc36f81b10cc2026a081c15702060332083c0cd02ae00040838407051d041e000810703af38bc58c41bd88523f22083c153075a075c5d440cd999e08c45d480cd020e08d40de8001020e01ec0a983e504622ea458c8cc7033e06ec63b839d091a334211ac121029908c6000810700f6054c58c83ad03af016c7e841bd8002041c03d8b191996055c0a983ad00b60f5c66481bd1996054c0ab83d7199210846638001020e01ec58c803d00b202241d6808b03ae067c0dd81b518ee318407b8e8f073a07543178cd10dca10c40f8821d854e03aa0ebc051019a0874083cccb198e055c0a983ad00b630cc08383d707ba333c6648b19007a02648c38ba90dbe1b8c33086391d163a3c1188c6118ee12cc0f0800c820f332c6638153075a333c0838051009a01545d48b1916162b2a083cc331996331c0ab8153075a016c08383d91992461c36d86df0c7a19847458c6103ae067c0d881b518ee2ea4021902883af016c0a983ad02ae0f6466491870dbe19847458c61019a342a083cc33198e054c1d680cd00b62c6401e81d7042a18bc32d8e8b020d085658c805b00ea1fc443f8b0b1bda2ea20ebccc7007a054c1d6805b033e1f7c5d481bb036a31dc6308eb31d1d06f604c8ba882af331c6678ccd02a60eb40eb8cd102ae31dc20e8509115203fc38286f30889055e000815718c206c40f0821482af075c6688ccf199a06f4619850902a60eb4066805b1d160864332866119921c1c31a84b123f62c641ed8cd32222055a0dec00103c601ec10a81bd1631075e0eb8c771c6200040a981d718ee08d46198ccd00b62c648fd862f0cb61b3c320809a83af054c00081d7186608d603d8a4883af3334667850f01fe054c1d681d7046a318409181ed20f215840cc4235999a054c11a8b19199e143c1d680cd00b63a2c10c866519921c1c1ed83a50962055c66941d783ae3334667805b033e3abc340863d19e22ea40da897318c108d60eb8ccd199e143c07f8153075a016c000803d23f60e8431c835b0dea35ac40e841f05a233547258cbe843311fc3fc41bd80b6067c0dd8eeb1751054e0668153093e333a0a9c1530bbe333c663805b0002353c3098d4b199a0f0c0de8b1923f618bc31a86d90cb61b4c3fc84b11992143c2468c771866079c7458219036231820a9c5df0002353c2fa85f70c26054c0e2d1551631054e6688ccf198e016c0008a65007a0f2c0a98c77038a142466688bb0cd606ec74841c580b6333c66383cb1099054e2858f9d1d1d041e6858c60819b033458c8107199a333c0a98c33166e11e402d8cc71ec647ec317865b038a143c11a41c580b646e48fd40cd819a06f6000915482a7333c0838ccd166e333c0838ccd02a63324066805b091a3344284884c82a7333c0838ccd08f20edc12281bd0a1e))) (q (q (ReplayFast.packedGroup 6 0x3a8c0cf80b7163247ec66684070a3a116205bc0910096188c78d827b07ea0bb46b840938002055400584b3063e00345f7800518c2047400c8ba9012206240cf869f0572335465f87fd1641002e18f800518c200645d48ccf001a2fbc02d8001198e011c23d801518ee05540058d7b02b23324666807980f245ea00ac11d03424094737400b801a2fbc6678cc708f6011c18f800518c2047402d82a7050a32f4005813f0ca61a7413c400b80322ea4000819f001602bc010919e801700345f7800500322ea46678cc708f6024478f83f70016173c1768f35009602a40298b2711a1002e7ac82b9067626a465f400580322ea40488001000a334421b84c103da03ac005819f20f2066c016801d015a09ec19882b90b95002e0498ccd199e00645d4800519a210dc2608cc7078600345f7847b008e07b4000809101d6016c0058c3302363a8c32986590d3a1b6436b918b199248f41c68015016e2b7c0d98c770a1e13b205bc2a7063e0a1413a8cbc8017001466884c1086e02440008129033a3ba417388ae80131b543788898800b024c66680191752333c0068bef00b6142405b80b9036631dc0ec80ff04021a0c32f87ed186607a466380ff0a12016c0ec82010d061c0c32b867f01220fa40068bef00020f0c29f80090016091410e8004817302dc00c8ba907d2024c66680c90096333c28484e5001a2fbc78d8409198e3c7c23d88b70a4a3d6c2918611059a229c45e888118660b442ba81df197e334c3968cc8816f024c6668ccf0a1210740068bef198e011c23d83c3016e111437886d5072502de0498ccd199e00645d4819f07d2032466383c3001a2fbc02386230a1210740be805b017202dc07f810118ee32fc16682911bda30cc65e8ca504461d1c23181aa81932c6407d8230812700645d483e900022994203809319a2032425e80fd033e3c6c82f8b19046203e407b8cbf18ee0dc414c8d3f192d03f606484c3000200645d4809319a2101c66780fd031e078478d8c7716320e7466340fd819212f40068f5f000200645d4809319a2101c2168ccf07d22fbc3bd80fd1e3602bc82f8c93163208c400e8cc7096e03e40cb847b117a32fc1988eff1f7d03f6064800100322ea40498cd1080e10b4667809107d206cc0c98c7701fa0ffc0998b1901ee08c2099c04b189e00cc163883081fb142c0068bef00b60de41c18cc7199211ec1d884028193000400c8ba901263344203842d199e00345f7805b22f235041fe81b3198e33241bc8c7708f60ec42004093880e024426081ed161e056401780210a6a368c05889ab1e850066667800d17de016c0008093003231dc0d382c1002633440648c6103da1dec663847b01fa227461940fd8982460c0eb819d06663c844c140c9803231dc1608cd1001a2fbc0d38013199e05a40f880870cae06da043c68301f900661f48019057633440f38001086e2c646678091001a021c63084c10192004c0cf8d230332066c097833d026503260488a231021021e077800d17de06940d8401981920064041c3d9010d00660648435001a2fbc0008ccd0026067c0d28c61059a0064619808319a213041a88ade810703d420e8082819333240648153999e00345f7805b198e3d7491140c99992333c0068bef00b60eb40a983dd198e334c23d80c918660b6c668918d0dbe1b4c39084ae85b714746ab902710bd0326664837b001a2fbc02d82db1f920324817865d0d160e4216dc47b007e21720efc7ed1ad246320a9ccc9199e00345f7805b199a004c0cf81a518c20b34619866319a2142420d81df02a50b360f091831ac2355c09491dd1eb50b060068bef007e333c02d80f103b2069c2858ebe85772c6407782308527333c0068bef080e35047af915107ae0f646638cd3163211ec07c8cbf05be23bc48042318462332a122c70f0db210742848ccb00b610d421c8cc919aa16b492a8543072e12c42cd85e309ce0e0437e8d908463333c1188ccd0a122c641e8841d00b600345f78039046b0dbc0384231999e2c64000842d046211640068bef0072016c0008a65080e10145d48cc707961cfc0cf81a7034a31dc630917f192d08c658c8507199e00345f7803900b6331c1e5847b1299086690680708027333466380130786333a009cccd198e016c0068bef199e33c431f865701ea11ec75180130a89020e041800d17de016c000811b03be36fc81782a70cba006431e902b18ed075e8539237033907160068bef2062481432e41bda06230ca0dbc00d17de068408e805b199e3a8c66340fd80021dec07e82b9197d03f60ea80010ef60b1c66a805b01fa08046678cc7001a2fbc08e805b02d23a8c285865319a21b6424681bd199106c61b18cc682d300346198bef023a016c6638ea31d62194a0a9c11b203105360068bef023a016c05fccc70137463487a8ea280f747ec7198ad6801b026c03d80bf186604840068ccd0fce415c58c81530299003604d800d0fce02fc6198121198e333c03d905716320f2c0d8400d801a331c667807b017e30cc04d87e720ae2c640abc3cb01b100360068cc9000201ec04d844d051e2ea41eb8cd30ec218d43428df9017e30cc283805b02ae31dc3a08c61091a02fc619809b0e4e0a9c09081e923ba01ec000800d19920f5c669876102ae31dc1ec8b19089a0a3c5d480ef01060164668852703b2) (ReplayFast.packedGroup 6 0x2fbc02d8f15090e3c4c63084b5159100060048c770002002c0f183450425005e0048c77001600146658cc906fe00345f7805b1aae2c6401c8ccf077e0fb4345804a802b00345f7805b007203ec11a400b800a332c664837f0842002c914865c801700146658cc9186600548c383ad06fe1084005800d17de046c02f800918ee022402d800114ca40bc5cd902d1d16074c17c8cd118c2396c652804507d61ba430e821f044632f47b8875b065a3dbc1b5836506da14040cd81bf054900560028ccb06fe108491486da801730cc6648005199600345f7805b163200e43d191870dbe1b8c33086390f1a40ba004ccc7002e002c00a8ba90012333428680051996016c03d8056802f00240058ccd0a1a03fc0028ccb084600345f783ad198e011c1be84450de21b548b08cce8017002c0028ccb198e002421181d9011200345f78ccf08f6006458c801718c20164259806f00f2429c81380850762332469d8ccf198e0014665800d17de11ec004801718c201bc044842303b2002c00c8b1900f2016425990a7033a409c04283c919a60ccc0fa87bd1e41021602d884a80df00146658089198e002421181d90016006458c800d17de11ec1be805b075a0f642008cc880b3333c0028ccb0012331c211837d073e1c4437383ee802f04740d084b50a7e408c3e9400b817a002c58c80171632331c004800d17de016c667850b08f60f2c42687791095005e0068bef198e011c004805b075a01c431a86d3199e142c7c1400b800a332c663837d001200345f7805b00160eb41ec8cc9108a333a005c00b186600242728005001a2fbc00b811d18c207a4042819d22423c5a00bc00b1866016465f8d49194a031405e8cc7001207640028ccb001a2fbc02d800100de32f4158822319aa005c73a85bf0d0a02340458507170a0802037c00b1866016465f82a7198e00240068bef00b6023c0f78729199201bc04d8cce80df00345f7819f034e484c5d4405980020aa41568cbd19aa023c73a400b998e00345f780092062016458c81c5175234e40068bef02360014665842300b60eb41ec800b1991016633086350cbe1a0c05e82a7001a2fbc66380470012076402d800100d201c403787a3075a10bc22d850700b2080a042c08d00020a9c075843319aa0ac4446405986b60b2c7798cbe80130014665800d17de33446678009084210946648cd500b2021458c80391d1e18bc32d848d037902166688005199600242108cc9083233341ec8cc7091a01e60068bef199e11ec02d8c33023634e48108ba880b3333c00083ad162a2c6466383c919a64754827404ba2f6331a00cc059079603dc6d681068013333c0028ccb001a2fbc663804708f60df40048b19079628f40834009801a2fbc6678cc708f6334402d8001001233546af869f17520234810811d18c100260068bef198e011c66881f3000200242188755197a07d415880190d1e02340458c61038e1e945d4874508c900660028ccb197a331c65f80191bc232947bb86a50dd612fa00cccbf0b5e334a004c0151752333c6668cd1001a2fbc00c8cc9198e00248bd40198002022c34f8cd503e610ec07582b9163500560068bef034e004a005d02d0cca1b8c7614005998e012c0cf8079070610d400a800518c2002c66881dd001a2fbc08e80191752333c02d8ea30ca6196c33687ed030e30cc25983fd080e33341cd8086809700645d480150096002c668800518c2333c0068bef00b600040578407199a331c1e1850908f612b40068bef023a016c38086ff1b66196c75187ed0342024a03cc019175200540258ccf001a2fbc0008cc9010a02bc2038ccd00f2331a042c00b19a2333c664800d17de0014630811d00b6067c05f4015801633440028c6100322ea466783e9163208c406480f9199a32fc203829305be33241df8015033e053200ac00d17de016c25b8cc708f603748c6400b801a2fbc0028c61023a00645d48ccf0002299400a84070812333466380850156002c58c80fb0caa068463b81e7207d002e00a80191752331c2038ccd199e00345f7800b00f23322049cc33010f369463b400b802a00645d48085015202ac0068bef199e331c23d8047080e33341e1800b000a318408e805b0706021c666800d17de068463b81e701260f6c396904f1669024e0068bef034231dc6678cc708f63c7c0008cd30be227c44c584f30302360c4f04085801a2fbc667801917520054663847b008e101c66683c3000a318408e805b00020214056819f010f3a8c32c86d7072502160068bef199e11ec02383c300b6012c58c91fb0c621a2c1c94015886e00345f7800518c2047400c8ba9199e016c0008cc7002a02cc0588c4f033e008458c8ea306c60ff432980bb09663aea00ac00d17de331c0238437000a318408e808500322ea4667805b00020054010804b00a60ff48798b19194a12cc02c83cb0a7a31dc0aa82a704fa32f411182770d4237e430e91fb00e20dec666829319910056663801917520004057819f010e31dc0e08014810f00345f78ccf000a318408e805b1d46195c0ea839b199a021c0f88168802b0ce453286050bfd002e667800d17de0054005847b198d00560068bef008e331a005c31f001a2fbc0028c6100b6005463b80930ce237e432b8cc7000205540058437001a2fbc0028c61023a00645d48ccf00b6)) (q (ReplayFast.packedGroup 6 0x17543098053048608ac237822d0536386c56e852509c610242ca887882e705e47e58d9706ce063a0b4c189001a05240b2861301fe17ac6cb8e6b07ba0f6c0018169025205b60b688908253000c05c812902e62324124889e831f018c12e829c83130da47e54187805a41b412c806282e72e2c4b3878f127505b65c58b9112ce24ec821882c82d33c54331849482cb00340ac40ad8212014c64980ad081642ea0acc1351eba1eca0aac23302920eac89a84670eb9054e1b3806282a30da43a6414d81fa0522046cbf517ee0f0c5f8400d811a19d44ed8fcb06d20032099c1c9023f04ac39e400d8c26367c02f8455023e0034099813f1a7201fc0e3890f003a0cfc66d413f8e9a20b2099c6130bd614bc19b8d970baa3c5409981cb0ba61354095813f2229003619b86130bd6367c2ea800d1ada1354424813f8a5e153c6a0858e823f184c6cf85eb21ba14bc02f84551b2e17543e18e830296007c7c2833f05e20f3c23785a1023e3c8c2a78848823f14bc46e858b0ac90236046867513b10236046811e82730cdc894413388e6365c2458ee102c504b688b8772823f14ec07fc6130f7d023608f87ad011a365c86e8567105a249c48b8249025a1aac35886fb0266170407f41339b2e434424e820d125504b66cb90dd122e42cc49340ff85c2177435a87150b8a0bfc2a3845f02a23682046c53b1b2e023473580b9023e184c2f590dd07ba0f6c38980ff1cd6272c096824912c904b6094813b10a904a65fa800317e61e3c5f840ffa35a049c2b1408da1ba04b4124853b1f960da41b3808d21760cdc77b894f067e1dcc04f87fb0e8641b47c683fa811b3f2c6cb825b06d221e4046812902ee03fa096cd9711b22592094cfcb06d20d9c0b3906d1f1a37f43a6411f8cea251208ec2a5009e1d0a08dd06d1f1904465f38beb07862fa2083c8e713e1002626c800882070b44423406180c21fdc598406193ce0182031c06310c609ac1328be2820332c4660826310ad03fe0058af31c4205d45e940fd88ce158a07dc1e5235503de56c8c89187e05945ff400b8016306a07acc9515f205bc61040e9960a205461340e790c24a22071c0e3100a209c0fe882a81c7223c43a888a81bb1f0c7ae40cd83221f740ed86030b2103260bc8586818b129c25089e48183110409c813b10f901960608b27103d001e0328006817f19dc3be405f80be41ca05dc12f1e5d02e683582bc816f14bc277409981ce0262059c4d307e102c630a852c815f1e9c22340a98c1e131204dc91312c10266074835880bf4664722805f13ed024e01d899715d902361b4825b15e62c7c0b9816d158a388456d408988ce11b2043d21b018d0216414881281070c74188407b81ea193a03cc9ab040d01be505883880bf394c2ea84f700b637f4096802f209e123a02dc495233a153c834405990da278c25089ba80af0844104834709d603aa025c163025625b2023c051024606d40a2402b8492000200cc46108d1005600b8915107225144ac894b003200541a78185005624c449989511a4218a42308733026a016c3d94015802e252c4ac89451072245400a8135029202ac7a989510c52176c4988345002e252c4a28959002a24540a480ab1ea625442308339003204d47aa8b1312aa07fc28b85b32169005600b8937128a00644a589591072011c44d804b002a455c2a489508097226c3d987b7107215244a886790d222552023c017128a00643db8959122a138419c80ab1b12073c0fa81e1008e012c4a0820520da038a025c7210bce1ce439d87170d9a0d842db851716262552023c0ab06721f3419188ed02221d6435789ab07e61824224860f0435005e33e804700ae012c02c801680b71c2c25c405980320d3c11f823908d620ec867896a80af221443c404b8cfa006402b813500961eca02bc7210f25012e33e804705c60064025823905e61acc39d87210bcd012e6c481f5008a1f3435d82c90d8a0d841b58014808f20b48678926808b138419c80ab064a0c8a00cc5710ee219ba00bc843219e262a00ac941133a433c42340139646040a006c24b0f81002e3e58af28013113477e4005801224bc120882d0952128c4958927000a3802004c9a905b20c74672400589b2136c25b4001998e333c00983ad001a2fbc0058b19007200040048c77000a332c02d8a6508f605c466683d7002a18c43f88075042a2ea41ba887e802b00345f78ccf08f6002c58c800519960df40098039075a403a009c00b1632331c08f805b001a3d745f78cc7199e11ec425400b999e002c6668005199600345f78cc7008e0df41e1847b071a1b443678dc68017020c000c00d17de016c66480010016004c6638ccf02a6409c23d83dd19a617bc39088648027332458c80cd001a2fbc0058001000a332c664800918ee016c5328099230e2ea437186391ff603e41ba8cbe8017002c00b8cc8801700040048c77033e004c5d48ccd0016006407d8014803300146658cc9230e1b8c31c8001001231dc0cf80131752002c0068bef00b63fec00acda5163100060058cc9001231dc0028ccb001a2fbc02d8001199a00546ab8b19105e00e407d8218802b00046668cc9000a332c2838015081a2ea407a9201002f0eb40a94015800233340028ccb1992108458c882f00290006005800918ee005c28e851f19a200040028ccb001a) (ReplayFast.packedGroup 6 0xa540698dbd00ca04cc004831900c904ce7ca831a82570c5c50188fd005625a2088c031019f14dc06740f58bae35ba074c243045a033e1408088816f00cc176827e815b01547ae400b80162ab2041c2431fd9002e041800b05d63d742338d6281073b1c00580831c0217d418085ec81073d7402a8143010502264ca859080fb34e4561807c810712dc4ee400b80163d72017c5350a6e05e40138055009a01440a1884f042e160c0884027806643a40a2400b805e1f1c29b8535004e020c08a887302f2119c2eb80cf130e3fb41678035009a014424087e702861adc476884f0bea053c2c4858d011217b47798e210015010e4aa8839100e07ec44a400b88ce1adc10b82f908f2124c05b83ad05ba04ac0768133015a207c00580e90566406c3498dcd0c7a18bc0398ab10086025a044c4b7042e0c744d3800118de2bdc13088fc805f1f1c0138d97068600ba041c17908ce175c3c082cf0286020a017c5350a6e21cc0bc84670bae033c7f682cf005e01342c187ba805f21cc0bc84670bae033c7f682cf0112013404187770afe0e8c1f24027868a057c3e380b7075a119c248853502823d8c35b919f233610ec3f38123003a009c29b887305f200bc10b82b9242e1a3c4e28607021a44dc798812b026602b440f80f5001603a402482210566406c11e869282671fd45c98fd115e104ae3f38892822b05e423385d7223a3d641418123008e1b0c4274111863a3f1c1298b0b102d020e3c082330d860d340a2402f82be0bac016817908ce175c17c906d005e0eb43f38e012336193410b85f51246020c4c385eb0b960a943e385891cd60f5c449824f103e1fd4074800b1362024c2d88afe805f057c175802f003a009c01684670bae044470085f52336120c1938fc30bd5044600e807f0fce085c83685d701060c7408a90a1022212dc4d383b901b104460f9906d005a05e428181108107057c175802d010500460b58ae90021045623982eb0ab21f8a088c2a50b96028c3aa40ff82ce236a07ec1a520f503764a78772819328cc2ff40c5875e3c42061c227106902fe5a48cd904ca33b205ac1491f1a34d4611405381aa3892008cae302ee3092006c4a701690026006801100a6002205ac4431391002647d80b51e3e240405f88fb1b2e03fc40f88eb05c2002427e890b0ed2241205fc81f11f6365c30980b51e3e03046cf80d90186128447580bf120a262446b40c391f602d478f8900816b3b1c0a4408d9eba05540a6405f93d627da029c00d00a619d409c88f880a70034029867521ba23d2029c00d002219d46cb88e9103e0cdc30985d51ffe43f447b401191ca0036006801100a620e46cb86130bd615ec06c889b00da017c046814901fa1cbc2a980b5094e1f9c4aa40b59f96052441c816706e62c043f381fb12a902366cb86130bd615ec02f883901b201b4046815915a5023625384a112aa1de44a5405f81b220e472380810f8601fc12580dd0616035400f87b31296044412a84a1011a097c5ff40538022184c2f5857b001a365c06c815900a6391c04087c300fe092c18580d5003e044412a808d04be2ffc5fd83c317f9014e30985eb0af60364029846700be01b43f386b708aa275443884a716b1017e3098855019220b2029c0531f9605240a881590292184c2f580530af603646cb85d510be20ec407877d0d621bec05a83a90aa6017c12080c308c2062c43440c381b22b1c23e83cb07861264568885510de114414440b58926117c56389d108f9017e0a98fca80a7184c2f5857b00be365c7e586130bd605640298149016a15ec2ea80c306e607243f2847320da1fa403140c38292036406281151dd241b408f87d90a9a030c031411582923c5406c8fb9091e045423981630cd62c2460b850b0a1e304a062c1491e2a03642a5848d023e3ee40b1866b022a305c062849910bd045643789e512f227cc06280be816b15ec06c85d5016a115408b89d50a961234438813317c22b44036885e816b0e9c2bd85d5022a02d4099854b08e104562468ee909ea2abc3ec906d08ae153408a8062816b175429291b502c611cc09581bb091d014e7e58e211eb9004607f800d0c26365c2f5816500a63b1c7ae80fd161a1cbc1ed82591c0217f40088295016900466cb8fcb00a6119c0068f5d1c0204fc2fe8ec70e5e00441b982a5124904fe78a81b9092102d605a8051242e35e448c89df067e09cc094c8390e12210a008cfcb001a03fc1d6861300a6365c3f38ec71eba03f42f583db07ae2c3412c8f6304660e8c1fe80ad0e5e11e4094813f002222c209fcba115662e9c5d18ba5007a04fa008c4bb03462b9c62e8c5f0022316c09fc17702e104a61b3824e815b11e442a89d5116207ec05680438ece2be45798ae515fe2ac457e804300ba0884696837d02fe185a056c261015a31e46268c7b001637cc2468c80815b05dc5d6405382ca03fc30985eb001a365c0a4818900a63c540568e6b07ba0f6c09f80ff0c2617ac05683db07ba39ac6cb80531e2a0624006814902ca04a209fc16d000502b67e58d9700a60594006814906ce061c6fe40538312365c7e5833f05fa00340a4816501fe0eb40b4874d027e014c00180b910ee20ec1248fd11589014e0bc81490e9a184c2f58d9700a60f5c249849508de02b40c782d50c3e13e485d840b09c5014e0a4817307c2)))) (q (q (q (ReplayFast.packedGroup 6 0xcd42c380148107020c1a28131096e08e42ef8e45000e127c08a4083810646fc043808d096e028c4a487af179227a2051c4331be9023604380830bbe094c0988335237e036430780a306e62a4432885bf1fca02340f288610eed028e0988087066a1e04051843302261dca051c087237e036488083c4810f020c8df82c7010e028c2d5843d0765028e051808701b20d14303812f094a14944ea40a38b4604c41a48087058e3f940758f790146162c2074087858e0d2421980830b560d143cd811f068a020c8df80eb021e214404387ba825f12dc11c8114823f04c404185df04a60cd406c804d0c1e08ec22d84550212161c1a282a5047225ec24f812f0bc6366408f4131867e020c2ef8253068a25ec2f187330d5a04c448b8891122a15e48b581350ef2249a098c91501060d1406c856f122e24ac5058239096e1f3c09a8891218a3c7c493408d811a1dd2041c1310b3e020c49641319c8a04c2041c1310266391200dc01b010504ce19f87e10b3e04c427583470c0e1dcc29484b71b9604c42758057066a04e43b98529026612da09cc2d70ee504ce15089b322b104c61a391bf068a0cfc1a48131066a0cbc09985a70fc2276c07587771ef2028c84441338c1e182419a83470bbe1f844ed897d12b227fc2ed82e1093e179439886b505f6091c2af85331ef21412098c33f237e1c94496412f9262254444d8955126e129417281811b1e178208fce0308d62572083c3370c1e1f52059cfe50ee5013627f833f0c1e02cc083811f01a604c405981070b32047c3a8820b01a61ea419b8777013e04ac026411f8b321ea43b941078c1e02cc19f834902622494307833f01660d2409884b7047205741a281470bbe0cd48f2894513aa045424d8625020e282a08ac94508d62592059c33f125a276c2698d6f0992172405984c7215a1dcc16b8f7908ea4212086c3871c89042e02d8314808f0d1400a800b008d039e30585d501cd032e0f2911880b7175483984f71c8a4664183805b070d031e0048314802f24a406380170fd619bc4e74017802e25444d189cf019627cc00389e1157e126c8628135118236240fa878b019f0d3c4b840cb800e263c4f989e1218a23040fb89ce802f254419f80d9131e0cd430780cf019608e40208587002d032e70186b30e76178c0658236819f159c27985690d3227e2065c5e7095221a2063c0bb13f90116022862d0f3102ee4a880bb018e2784434835b13da27cc72983150fd626bc1a788c10b76263a063c009134502ee0038928815b110c882409d8276170a046c08d0102042c648810d19ce035c06a8d39175e2a4403f824b0f86007c0108cb718060eac793853b0c7e2bac32f800120620954621830f09161562046c081021e270c06c408982fa132a03ecf5905de0d4c03c406b9a3e459439b871e809b0ce426a8511131a0c4a023c5df000900be51b8a310b6228ea013c4d31add001e032800b02f2175c3f380ad000e021c01784df0fb601340358f15004e07440558291203e47d43dc8088804f01ac0bc802f0fce137c05687db20fe175c0058007010e119c0a18141008e009c3618281109d01ae0bc802f0fce137c05687db20fe175c0058007010e119c38e91a300d6050401386c30b26033a035c4df0fce01f2026c179005e1f9c26f80ad0fb641fc2eb800b000e021c233804d00d61c748d181110066050403ec321136a469a035c0ad005e1f6c2eb800b000e021c3f3817908ce444c0a18141008e04ac013404d805e175c23387cd1ea23ab2017c0ad00d621cc017800b00ca03d42eb8007010e05e402687810b3e20c4019812f234601f47918ec71a8101f62c291f080d7002c032808c809b002c032808d059200bc00985d7001602b4003808701ea1f9c03281790b3e47d45da88730a5e20c4139828d052200cc08f812f1d060c6c10b807d200a1e94421880b0d722022017c013000e03d405687e700ca002c23385d7003e007417885d310e601340178eb4809b019407a80ad0016001c00f801d05e2175c00984670ba6036406587e708aa013418b870c809b004c233804f009a3c6c15a84848027175c00580ad000e021c07a806502f2183c4a7858723ca3f8c06e80d305ae0ff42cb8013013a0a9406c804f0632160c1bb88210e19004e2eb800b015a001c04380ad02f23f8c06e860f0b0e4794088894f01ea01941fe85970756165c16b80d904860a9403e81090af9001e19f80ad050606143f38065001605e423385d7000e13742c38549047e133c11590d3139a3f4c3af860500d6125a003c0ad00263c0c0038f590b9e24fa003c0ad00263d2c088800b0176004c0c880ad02f21f9c26f907f1e06119c2eb80c7059e045405290d3000d01ae8538f5905de0d4c0b1401388ce004c2688480802702b423380130bea1202009c283118e1cd41a98607136e004c03540f59ca600240058314815b002c05680090f2102b60058a05004a05e4307858701ea12dc2eb84670456090c502817900160094307858701ea02b425b40f58016281401284df01e902a618c80a88257388c15240659eba019486e872e80cb38042fa800b02663e540058ab51d8e3d7486e80651336213c12e8133096e04aa099c0651d8e002c55a8f5d0fce002416b857f1c5e247c1f2406582f2380486e8ec71eba17d40058ab5053a0a9412e8f1b051e) (ReplayFast.packedGroup 6 0x89c050404180ca014402080110aa6156c55185b11555019602880410022019450f8551144216c450d406580a20104008806515362a7c2a885b115410196020801100ca15448fc88f280cb014429d80110b8e17542ae8585075a01940378a99007a0afc36d86e30c7a18e47888093145a030c52f406f8b620142032c5d5151a0c1418c40518082004403c85fb150a2a042a98a7f00a2020c14e80df14f5014603c8e5d018629f401a80c5144d010603c80411426004454083d301b2159c2d68a870ab60f8a020c567002201042d785b9154a156c54d83c111e5010600885b91435004602880110ace0f941d2804080a3027c0084041a3fa00462e48011085e02c2008c09900de17540088aa714b60f5c053857e802302bc04c83ad00de01e4028801100fa01040478065013618bc03a8a512472293203ac3ad00f2024c531826100e9026e03c86d91b9a026c05180a4813701e45288a4d149e09946db408f875a026c31786d91b9a023c1d680790152029653f8a6314fa0dec13080a481530eb4051c26b241202a48308a66808301bc04c80af00a2004403e83ad008208bc6e88065013618bc36c8a8b20c22a2204dc0791d1e291c0498a4480cb044c3ad404185860eb403c85fb053a0194317809b075a3a3c03c85f90baa024c52381e50d7e24bc0208004812709ac8ba406580f217ec14e83ad0db2023c0328a7520c229da047c3ad14ae418452a40658db20eb403c806514fe418453e4065875a175413580f9055201cc31b86a905a60d6c002401180a202bc04c83ad00de01e41eb8a8514ba01f413580f900e618bc318865b1b9a18f49048a6f01460b0c52e8079150a17ec11780110226042452582a514563dbc04a81a3148500460478eef0eb610fc52080111d16290a028c099075a01bc059807d015e0f5c52e8079150a09ac07c80730c6218f429d85f90bf617cc032820f0f3e031c0848051016e29bc04982f90ee644ba063ca5d00f22a140798a2a816f172489b802d1ac502ce04c83e50a76255a058c431091d02be2ea8a1f0afe02642e48a090c9a388450a40998baa161450f8099154d02a603c8a7f241229a204dc07914a203e42ea923900e229340b78a5306320c2451f4075875a01e40398e8f00ea026c523817501a228c2053c3ad0a7601e45538a1d15062a7401d826b01f22a54039837b0c5e1b646e6839908522aa42a88a6d014b08846ac409981320362051c16114f1026e03c80f901de289a03ec07d142e0124506409180f209a41338a1280df01bc2ea856d00de02441d2856707c901be04883ad047201e42fc85fb0be617542eb809b07ae47fc50f8a85154e00f4051879f23d229bc91c862f0cb63e3409081231482290c0b78dcf00de21ea051c09101360f5c912409b8122026c1f240a18b96090204dc5d5013615fc83680911bfa172432640919046036404f8a1f0132024204fc5d520b5026e54480790baa29ec50a803d01362a442c2857f07ae0eb429d8a8b151e027c00092390c5e1b64830409f80f229ec07c85f90bf617cc16291e91526032421481750f2d026e03c85b514f502661ea83cb152d024654a83cd154d01f601e803b14a90106057804080f301f41a28078811b171c2ea85670f56416a03ec0791fc201f404182d70be61332041c5d50bae00544974079857201f42ea8ef31cce01e42ea83a5063a28a45468a8b0f1e2a2203cc58520b601e203ec5d50afe17542b6807d06ce2a4203ec5d50ada01e618e8a9080cb171c04780910b2a1ffa022c1350089017e003801480af015c00a89f1018e005472989f080af217c480805f00ae267202fc015001227c202bc9cb124e00544f8894b069e23644c581ad117100363bf871b0019013605384e1066643b44c6841306a21db200dc3330036067c00985df032a0a0c0c2804b0eca0a8c7e2857f121a0c5c89786190f5e41b46718baf00020abc1128643167e013c07480cd016d012e045809f014a01f40c8818d00f1006e01280138692006c496801b068a004c19b860f009613842ff8fe10141012e3a8801b80ae0cfc02583450026026400d862b041602ca00dc3450026015c025833f01320cdc02685df0222006c054405780960d14009833f01320d1c02b80eb0ff60d1c04c8dcb0259012e1a28013067e012c1058fa500be1e1406e405f80960cfc1a28fa50026082c1a3833700be1d6c3b986bf228e001c3d0405f80260d14025833f1f4a2b3423a89da8097004c02b804b01ae177c56a80d70b5210f42bf83df0765015e19b8fe280971ddc00985df020d004e1a2804b067e020c307801300ae168c2d2805f0e9e249426c844d00c9017e04180130096015c2d285a30c1e135c046812f0ee211dc02f81390ede26fa046c4d9089a41d4032c83f0161015e72280138096177c009859f0a5e450c8fa4013867e25ec00a80130bbe2494416891512363b1c3d9809b0f0d012e19f804d01060eb400b84f300ae012c1a2897b011a0194763892480cb0194041408d8ae21ecc2f087330d5a1bdc2bc87571295012e1a280570692020c45089c709ee113c471804a80af020c1a2808d09ee0e9424a8feb09ee27ac02b8524811b020c046892d00ca15c2046c345067e13cc307892d066a27fc4ac897d0bb61f3c2f087330d5a24e4465915313dd021e1d283e081070cfc09880830c1e)) (q (ReplayFast.packedGroup 6 0x3e5a007c61100ea0024729800f004e022c03e8038804f391427b8027001e10cc72980090c22149c2fe8619006a114c03c4035804e1844293800f2002394c77d807509b21ebc4ba85fd02563cc48a384db02ba019c04180d90b02221c66288b2804f003c03a851d0a3e3f6c3da400f80ea032c04884f721b23a5c292843d1fb61afc04880751ca613dc86c843d021a0eb429290771c2e1844323906d02ba024c6a080090196020c00685df0a0e18cc2fe84db23ba003c5cf87c50e8603b47ca834f04e637f401a8099007e1ecc6088027025100fe20e803f00f612d43518b8880f7341c04e8b42807f026c047809d159e2adc01f807a813b2f042588f9b1605023e0478bc51819026604c809f0136027468c409f817e30240608802813b026c6338b57181e2ec40d283628137371c20c857281332d6c68d8c4918262ecc634816f01f9024e26c841108ed0246041808c811f2aec569808f16a900fe0d2803f0d462bba047c03f0d45023608b83e101b1020e03a90011cae37848ac407580ea020c27b8dd6810701d415c800905b901d63f9807503d611da03ace53001201d42fe829d09b613643f9807d0196020c3aa84fb21b2167408640838012394c3f9807500fa04148ac407d8212146486c843300f30d5c18a40758fe611da013cbc302de2b42000c001004d01ce000894280df000405a406d80020332035c0011a6501960008ae080b30004328405580021562028c001238d011e0008d34808b00043ee404180020e1201cc001053500be0008d6e804b00042ff40238002174a00dc8cd134e256c8a78992802f007c0108538801b02ec0064015894e0362006c017002a2414002897113fa1d4c39d86cd0e621ad439986bb0bb600544d1800d131e1764035400d801a006c4fe4017808e27f200ac01313f9004602281cc801b21a400b803913fa00bc0068137095600440fc86c6801b005401181350ef20032011c00d0a0e00e44a982370956009449e85e50e7219a401781f9004605ea00ac039008200544a94041805e060c01c83ad004a00544d2805913c607e404e8667120d00be01c8897118612ac020802f0b7a22d2020c7e7001900e60069073004a0eb4085400d801a004601289a2801b0034008800d002e220c168880d094e02b2008c1fd002e110c02089fd00221af416889048023110c24c90010ace00440fe89f505a21b2436586270e2e144a008c8ff01ea234a006c00d10ce00944d08955117e26440d68902801b27cc0088017075a2304067800d0a760382006c951001a21ac4fd818512510046460834f004a00e44d2801112bd00e600b803912de25dc0fe80418886129422e4039804a00444fe402f826e04ec45a4025802600244fe402380da2382008c0110ace0be4012832f121900460088a0b047212dc3e781351e3e0052008c015000e2452000c0010bf60044120804f048608a44eb401180f217ec00882a50105004673580018082004403c85d500a214ec02a80230002284c5398a631bde36dc6e6862f005e0eb42bb8585150900be03c85d71e0e01cc5288035007241b40a58a3080031754011805500a214ec020801100f217ec032824120da172c00f821f00de37bc0008a6b0556481c34a8dcd0d4e18bc169835b00ea0eb42bb85851545000603c8def0bf609042e5821f003e41b429d85f90be6175c2dc807d00020d6c04680730072052c517879f005e105c2a78a34811b18bc31b8dcd0d52481c16982a914c1000603e85d500f217ec12085cb043e007c836853b00ea18bc6e69207063a000203ec5d5075a161445540758bae01cc01c814b244d01be02a80790bf6019412085cb043e008c028853b0082004450d8a0f0b7216c403e92068047015402880410022008c037808d1436283c50a8a110122287c29d85d506320be43e4869b0dc616c4510854f00e902362ea85d704e209945358a6f0b0a023408d8a2f02ea29b2046c53b14ce47ec31786d9057e0e94534406f80aa01e40208051002217545408a7314c629ec0488a850b0a29f429d80790baa0e9453f82bf0dc236c418c82f90f910156008807900de08a470d824300aa02345408a13144e29f451883c71fa205d4541408d811a01bc114824300aa00d470d805100820044047827104ca29ac5128a67145e29bc78883c7075e3f4453481750b62153c554408f802201bc70d808d0452090c01a80510082286c5078a07142e0244047408d80de386c008808c811f16c47888a1f14420ebc2a78a18811b17e420a88fa80df0144020807900ca01bc0468a8480df01e40328a510082298c1108a13007600446f78a810baa008c028853b0b0a0eb4783862f1b9a0934905854f1e5a29fa032c0410046014429d801100ca01bc50d8a0f0b7216c4904807d943e288434d854f0dc601d650c82bf142d01be02885d50082008c032853b002201e46f7806f14d616e42d88a6f14e216142a783ad14d23c1c31786d9057e299a037c0510baa01040118065007614ec00892091b9a18bc91c83ad0aee16145518119152d019629d8041002228345268a59082e16e42d88a5714ba153c52f402380ca008c50682651499008e135802280cb01e45098a5104c2298a028c01100f217542bf856d150a16dc551404180f217ec2ea80410afe15b47e38a1f150a014452e829d04d6235a028c0790bf6) (ReplayFast.packedGroup 6 0x153c03c83a90602006201dc00900061f0c046803f087610f403c403795fe01b464e4011979201e2004c00b0012000c46b88fb01260522007c3db009d0026005800f00aa000c0088b1d00ee046c0198149216e2c4403d825f165e2c445a28049033e00dc15c80991572016c07680970c7e1b5431d807700d20254051874900760ce402e800917762d4c1be806480bb011c02e807716be18248d0806b05660c1c0dc8b5310663ce202ac003235a0484033804f07b6466a008c003002238bc06a800b235a440c093812504ae015409084928023000c007800b0022021c15b910304ad00260048788800f0024003400181ce0002051c0091fb9005e00480170001028600481028087002402140858012021204fc00901c5004e00080090025027600487b10001026e00480e4813300247334095801215aa049c8d900010246004891c811f0024420408b8012224a044c00920b9020e0048ef280fb367c0004079a1b20002038c7bf000101a62f4800080cf182c000405f8012225202dc00905b901460048216807715ec000403780120b62019c0090629008600488a2802300048f48b11165e09b45ae857b00fa47a47e3829f053a070c0a4400f80024004007800300ee008401e83050002002403b803d0af6330466e8fdd05b200ec028803702ee05bc005817918fa30d485b910301a2351c0908303006623b4008403b99ba01a466b800b00ce3b640a48cdf18fa067c1ce40378012330416c800b0292370442a4021801e000c01b803b04c2002441c800b0236016c65880e5004100ee01b826100ee000c00080090bd2017c490803b1331017e17b86ad0d8a1cda01dcec7008e052201bc009001e00dc4728c050d8a0d744784037801201dc01d8221011e1a243108dcd0c62251c05e8e94801f03e40078265006e00ec110815b128d00de005800f0006099440f81490236067c13280f9004203445d280371bd201c202dc001029201a430884db0236148c65c816f185a1234046404f8bd6000201ec009062a01da010ccb902ee31c2007c00b00d20f9c000800f0042013c07c80030af644dc66b8ca7007a251c318863d19ba207c0a48177033e31f404a80d11755013e000827104d632ec653857b226d00868818002801f046c001c0030c761a7402740038002017c5fe8089004200d42bd872b17ea003c5688c071e1e39ac001404f8002017c5fe8021006a15ec044872b17ea0aac0078ad1009e090c10f822904ee2fe2007c05f17fa03e40448c110042099400786310c7a016c0418bf880b7386c3918002801f0004004800f00b6251c03c87d103ca4382041c62f0d3a274a02fc001001202240418021006a15ec6088fdd1c5215ac14682971f8a2fe40018bf5044a0abc3a482b920da2f7482e80f115a21f4403c805f0c5e18c434e863d04ea025c18f819f032e24ea044c0090002008401a8be90af601dc0448bfd01160ae482e8ad104c22fd4182906e81170024044808301b600245fe856b18221d2415c905d1cce2b44001807910b502260008021006a022c5f4857b01122b4407c803b128e18bc318869d0c42023c5fa8fc71eee2fe2047c03b1c29022600080090592008401a808317d215ec03b808917ea0c5417c8aed1cd6478c001408b80020b245f48083004200d42bd826b04be2b445fa80899f8e39ac14f408380120b644d48bfc80fb00241688920806b400400040219822301c0ab8ad100fe000403e8bfd00ee00d460a8c11180e055c5688d39000600e4605853117ea17a4010804f17d22bac29d8abc80fb301c60881571c8e2b4201acc07006a304203dc07b19c209bc1368b1d1dce040203dc26304c2097c5ae8ee719e501e60bb817517b901de7298000807f0eac00590b6802b00fc00a89e480eb003c000407181de251a004c009000101b60208c9880b32c0457f805915f5002e00080090f22380400584dd1249019e244808c80cb0eb41c7405f875a01c202dc3ad00ed01661db80d8809b0ed406c404b87760362020c3bf01b100fe25080d880730ec406c403587920362017c3d101b100ae2598da2801b0fe4006402789aa003200dc46f001900660208064802f003c07d4013801e19ca008c0170045001e3b489ed05c62612002c4ff00190006000805f0bbe004c002400180020d3c013800712b500064ad8011119a21ec4bf877f0d5a1b1400089ad03f20d7a008c0110032264a008c03512b60b8c008800d10f628043b4801b13e1006600c8a04800324bc19f802b00022772015c95b13260cd4307800d005623344ee8587035e27c2015c60f0055004601784d518ae0044502402f925e1354017400793260b8c43d8a01140a277400388cd160e07ec09b800d05ea134c1fc86b10cf602240d4400793ba2814497899305c621ec50080ab000e27c43b48f53001900d6306892f0057011c4ee401b800e24ba00cc92f030a012c1a7833f140602e44bf831700562442008c01b02fa26b401a895b10022774497854902f2001c00689f1002200e44c940118156004411c8e03212a1aac35886ad04e6364c37d86c505423e8c00c82c921dd00e611f8283009a01b200dc8cd12b626b401a892f000e27c409e8507134e0d7c4ee86c50a921ab4006877d00360d3c4bf40359402009e497817900b22772007c00f124a13dc729861109b21e747ea8c5100b6))) (q (q (ReplayFast.packedGroup 4 0x1a5a001c07700020c1c03a8051000e00243a68029006a192473580030019000603b830700ea014400380090e9a0c04033800f0001000e09b80030b6e03da006c077060e002403a834f0016001402b800d132227b4010400d85c61da4462400980ee0c1c1a788391086002c02b8005035e203a002c0051ab60022003c34f000e0044033800b029200bc4928027004a070c006402f805e001c03a800b125600c4416402f800e2452006c00d0825001e005814901262514017800b0292019c0358027012601d402b800713a900c60038056805f002c0a4802d81262152008c00b0022046c033807d0292440c039834f21fe44ec760892c8023002c85b814900ea006c03387c3005a0044046808f08aa007c023806f010a005407f401180ee00d401f8010805b01dc3e1803500ce00b4046803f00e100b601a800b0292440c03a806700a611540238045050e47d42c0401b860a01da004c07700360022014c2b90111004689a8010803f00bc018801f1661006601a80190b01007e0268cee803300d4014802d003e1e0c01e825100ee00642b28607162d00c601c8157165500be5948ce9008233aa011c059005e012c64d401981ae03540188029003e00fc827809d00f20bb400c40098602008a001c03b00ce01dc00480030f86013c0468033007f) (ReplayFast.packedGroup 3 0xb4416400d80ee000440f806700fa00d401f80a1003d002603b8067000201f401f803480030024000802d105a0026005800d128a00040048d9d0025003603a80090136005c000800d012623ec007813b00ad003e0008009002e01d404d800d0126001c00d800f00ae01d424e89d4801f2b4c5ff826517ed0036003801b001a04ec46b824100c5003603b800700362344183809100c100260008035001239ac3249127124a001c81380291cd60ce408e864a801301dc00383070e99000e1838076800301dc003803500ea014418380090e9a39ac3248029000203dc00189550086003443e82d100bd00360058057093a)) (q (ReplayFast.packedGroup 2 0x34c00e800b038e000c0158004801700a4033800100fa003403a8017001600541258e6b003600244c08355069e020400c828b053e001c412809f17bd003600d800100122604033807d06aa0d3c416800d1cd600a4040824b00322292006c07500020024033807d06aa003404d8083001e022c0118036801f) (ReplayFast.packedGroup 1 0x1e8067000e000403e8009001a0014001874d0026044c42440058002019c03e834f000e39ac00b808100fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27000 : (runProg 6 (evenMask 217) (s27000,get4 s27000 0) p27000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4688 u50 50) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R (R Z5841 u50 50) u114 114),Z780,Z780⟩,⟨Z1921,(R (R Z7133 u28 28) u108 108),Z1921,Z1921⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4911 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1056,Z6514,Z1056,Z1056⟩,⟨(R (R Z2183 u98 98) u108 108),Z7420,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3470⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1368 95),(R Z6789 u108 108),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u127 Z2441 127),(R Z7798 u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3726⟩,⟨⟨Z609,Z5511,Z609,Z609⟩,⟨(R u1 Z1674 1),Z6900,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z4068⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z6026,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z7194 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨Z288,(R Z4962 u53 53),Z288,Z288⟩,⟨(R Z1126 u118 118),Z6650,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2257,(R Z7485 u108 108),Z2257,Z2257⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6815,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2500,Z3764⟩,⟨⟨Z653,Z5625,Z653,Z653⟩,⟨(R u107 Z1793 107),(R Z6951 u98 98),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2863,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4816 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6226,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2030,(R (R Z7253 u28 28) u108 108),Z2030,Z2030⟩,Z3376⟩,⟨⟨(R u7 Z308 7),(R (R Z5030 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z6733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z7583,Z2336,Z2336⟩,Z3613⟩,⟨⟨Z473,(R (R (R Z5346 u50 50) u90 90) u114 114),Z473,Z473⟩,⟨(R u95 Z1584 95),(R Z6856 u98 98),(R u95 Z1584 95),(R u95 Z1584 95)⟩,Z2623,Z3875⟩,⟨⟨Z693,Z5691,Z693,Z693⟩,⟨Z1828,Z7047,Z1828,Z1828⟩,(R u57 Z2945 57),Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z6402,Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z7322 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩,⟨⟨(R u71 Z328 71),(R (R Z5080 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z6760 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2394 126),Z7625,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨(R u107 Z538 107),(R Z5439 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6879 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2663 u123 123),(R (R Z4008 u38 38) u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5762 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7079,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4568 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4736 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z794,Z5958,Z794,Z794⟩,⟨Z1959,(R Z7149 u98 98),Z1959,Z1959⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4921 u22 22) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z6538 u28 28) u98 98),Z1072,Z1072⟩,⟨(R u107 Z2226 107),(R Z7440 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3488⟩,⟨⟨(R u71 Z364 71),(R Z5170 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6795,Z1375,Z1375⟩,⟨Z2459,(R (R Z7808 u98 98) u108 108),Z2459,Z2459⟩,Z3733⟩,⟨⟨Z624,(R (R (R Z5536 u38 38) u50 50) u114 114),Z624,Z624⟩,⟨(R u65 Z1703 65),(R Z6924 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2758,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4774 u22 22) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z6062 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z7202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨Z292,Z4984,Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z6698 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z7497 u108 108),Z2261,Z2261⟩,Z3550⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1484 95),(R Z6831 u98 98),(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2504,Z3824⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5634 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u107 Z1808 107),(R Z6961 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u127 Z2869 127),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4834 u53 53) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z6310 u28 28),Z926,Z926⟩,⟨Z2058,Z7284,Z2058,Z2058⟩,Z3384⟩,⟨⟨(R u7 Z315 7),(R (R Z5042 u50 50) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z6738 u28 28),Z1182,Z1182⟩,⟨(R Z2345 u125 125),(R Z7590 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3617⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5375 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z6860 u98 98),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,Z2640,(R Z3974 u76 76)⟩,⟨⟨Z700,(R Z5710 u38 38),Z700,Z700⟩,⟨Z1832,(R Z7058 u28 28),Z1832,Z1832⟩,(R u121 Z2952 121),Z4392⟩⟩,⟨⟨⟨Z141,(R (R (R Z4877 u50 50) u76 76) u114 114),Z141,Z141⟩,⟨Z980,Z6422,Z980,Z980⟩,⟨(R u121 Z2115 121),Z7389,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3437⟩,⟨⟨(R u71 Z332 71),(R (R Z5091 u38 38) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z6766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2423 u43 43),(R Z7705 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3665⟩,⟨⟨Z550,(R Z5462 u38 38),Z550,Z550⟩,⟨(R u95 Z1638 95),Z6887,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R u56 Z2671 56),(R Z4020 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5770 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z7090,Z1871,Z1871⟩,Z3115,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4747 u53 53) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,Z5982,Z804,Z804⟩,⟨(R Z1974 u118 118),(R Z7163 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4931 u22 22) u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z6562 u28 28),Z1105,Z1105⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7451 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3498⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5181 u50 50) u84 84) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1391 u123 123),Z6801,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7813 u98 98) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3752⟩,⟨⟨Z631,(R (R Z5566 u50 50) u114 114),Z631,Z631⟩,⟨(R Z1736 u50 50),(R Z6928 u108 108),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R Z2767 u118 118) u125 125),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4785 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z6126,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z7216,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3352⟩,⟨⟨Z296,(R (R (R Z5006 u38 38) u50 50) u114 114),Z296,Z296⟩,⟨(R u7 Z1145 7),Z6716,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2267 u43 43),Z7517,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3569⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5321 u50 50) u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z6835 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨Z679,Z5665,Z679,Z679⟩,⟨Z1820,Z7024,Z1820,Z1820⟩,(R u56 Z2888 56),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4847 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z6358,Z958,Z958⟩,⟨Z2071,(R Z7299 u98 98),Z2071,Z2071⟩,Z3390⟩,⟨⟨(R u71 Z319 71),(R (R Z5063 u22 22) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),Z6743,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2380 126),(R Z7594 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨Z493,(R (R (R Z5391 u50 50) u90 90) u114 114),Z493,Z493⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6867,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,Z2646,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z704,(R Z5727 u38 38),Z704,Z704⟩,⟨Z1836,(R Z7064 u108 108),Z1836,Z1836⟩,(R u121 Z2963 121),Z4462⟩⟩,⟨⟨⟨Z163,(R Z4884 u76 76),Z163,Z163⟩,⟨Z989,Z6446,Z989,Z989⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7406,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3445⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u90 90),Z6779,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2428 107),(R Z7719 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3691⟩,⟨⟨Z557,(R (R Z5482 u50 50) u114 114),Z557,Z557⟩,⟨Z1646,(R Z6891 u28 28),Z1646,Z1646⟩,Z2675,(R (R (R Z4028 u50 50) u76 76) u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5777 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,(R Z7099 u98 98),Z1899,Z1899⟩,(R Z3123 u108 108),(R Z4634 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4756 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z6002,Z808,Z808⟩,⟨(R u7 Z1981 7),Z7188,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4945 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1116,(R Z6626 u98 98),Z1116,Z1116⟩,⟨Z2253,Z7469,Z2253,Z2253⟩,Z3505⟩,⟨⟨Z387,(R (R Z5218 u22 22) u53 53),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6808 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2482,(R Z7837 u108 108),Z2482,Z2482⟩,Z3759⟩,⟨⟨Z647,(R (R (R Z5602 u38 38) u50 50) u114 114),Z647,Z647⟩,⟨Z1788,(R Z6938 u98 98),Z1788,Z1788⟩,Z2825,(R (R (R Z4166 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4793 u50 50) u76 76) u90 90) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z6162,Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z7240 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨(R u7 Z303 7),(R (R Z5015 u50 50) u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6726,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7557 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z453,(R (R Z5336 u53 53) u90 90),Z453,Z453⟩,⟨(R u126 Z1546 126),(R Z6841 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2556 u114 114),Z3863⟩,⟨⟨Z685,Z5682,Z685,Z685⟩,⟨Z1824,Z7039,Z1824,Z1824⟩,(R u56 Z2897 56),Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4857 u38 38) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z6382,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2080 u120 120),(R Z7312 u98 98),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3420⟩,⟨⟨(R u71 Z324 71),(R (R Z5068 u22 22) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6750,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R Z7609 u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨(R Z517 u43 43),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u95 Z1600 95),(R Z6874 u108 108),(R u95 Z1600 95),(R u95 Z1600 95)⟩,Z2655,(R Z3994 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1851,(R Z7074 u98 98),Z1851,Z1851⟩,(R u57 Z3020 57),Z4486⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u114 114),Z180,Z180⟩,⟨(R (R Z1047 u22 22) u53 53),Z6486,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2136,(R Z7415 u98 98),Z2136,Z2136⟩,Z3454⟩,⟨⟨(R u7 Z340 7),(R (R Z5141 u38 38) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z6785 u98 98),Z1341,Z1341⟩,⟨(R u107 Z2434 107),(R Z7749 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3710⟩,⟨⟨(R Z569 u28 28),(R (R Z5488 u50 50) u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,Z6896,Z1659,Z1659⟩,Z2686,(R Z4052 u84 84)⟩,⟨⟨Z770,(R (R Z5823 u50 50) u114 114),Z770,Z770⟩,⟨Z1905,Z7113,Z1905,Z1905⟩,(R u126 Z3205 126),Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4733 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z5855 u50 50) u114 114),Z783,Z783⟩,⟨Z1923,(R Z7135 u28 28),Z1923,Z1923⟩,(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z6518 u108 108),Z1058,Z1058⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7436 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3471⟩,⟨⟨(R u71 Z361 71),(R Z5165 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,Z6791,Z1370,Z1370⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z7799 u98 98) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3727⟩,⟨⟨Z615,Z5514,Z615,Z615⟩,⟨(R u65 Z1698 65),Z6906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2716 u84 84) u114 114),Z4082⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4766 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z6030,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z7198 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨Z289,Z4966,Z289,Z289⟩,⟨(R Z1127 u118 118),Z6682,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2258,Z7490,Z2258,Z2258⟩,Z3524⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6816,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2501 u108 108),Z3784⟩,⟨⟨Z654,(R (R Z5626 u50 50) u114 114),Z654,Z654⟩,⟨(R u107 Z1796 107),Z6953,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u127 Z2865 127),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4820 u50 50) u76 76) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6286,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2047 56),(R Z7255 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3378⟩,⟨⟨(R u7 Z309 7),Z5034,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6734,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2339,(R Z7584 u108 108),Z2339,Z2339⟩,Z3614⟩,⟨⟨Z484,(R (R (R Z5357 u50 50) u90 90) u114 114),Z484,Z484⟩,⟨(R u95 Z1585 95),(R Z6857 u98 98),(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2630,Z3881⟩,⟨⟨Z695,(R (R Z5693 u50 50) u114 114),Z695,Z695⟩,⟨Z1829,Z7048,Z1829,Z1829⟩,(R u57 Z2947 57),Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u53 53) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z6406,Z974,Z974⟩,⟨(R u57 Z2100 57),(R Z7324 u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3428⟩,⟨⟨(R u71 Z329 71),(R (R Z5081 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z6762,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2396,(R Z7650 u28 28),Z2396,Z2396⟩,Z3651⟩,⟨⟨(R Z540 u76 76),(R (R Z5448 u50 50) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1633 95),Z6884,(R u95 Z1633 95),(R u95 Z1633 95)⟩,(R Z2664 u123 123),(R Z4010 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5766,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1867 u98 98),Z7082,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4738 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,Z5970,Z798,Z798⟩,⟨Z1965,Z7153,Z1965,Z1965⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4924 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R Z6542 u28 28),Z1075,Z1075⟩,⟨(R u107 Z2230 107),(R (R Z7445 u28 28) u98 98),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5172 u50 50) u84 84) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1378 95),(R Z6796 u28 28),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2461,(R Z7809 u98 98),Z2461,Z2461⟩,Z3735⟩,⟨⟨Z625,(R (R Z5545 u50 50) u114 114),Z625,Z625⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2761,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4777 u22 22) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z6094,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z7204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339⟩,⟨⟨Z293,(R (R Z4985 u50 50) u114 114),Z293,Z293⟩,⟨(R u7 Z1135 7),Z6710,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,Z7499,Z2262,Z2262⟩,Z3563⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1485 95),Z6832,(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R Z2505 u108 108),Z3829⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5639 u50 50) u53 53) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1814,Z6966,Z1814,Z1814⟩,(R Z2874 u120 120),(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4839 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z6342,Z938,Z938⟩,⟨Z2061,(R Z7288 u108 108),Z2061,Z2061⟩,Z3385⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5043 u50 50) u53 53) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z6740 u98 98),Z1187,Z1187⟩,⟨(R Z2346 u125 125),(R Z7591 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3618⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5376 u50 50) u90 90) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1590 95),(R Z6861 u98 98),(R u95 Z1590 95),(R u95 Z1590 95)⟩,Z2642,(R Z3976 u76 76)⟩,⟨⟨Z701,(R (R (R Z5711 u38 38) u50 50) u114 114),Z701,Z701⟩,⟨Z1833,(R Z7060 u98 98),Z1833,Z1833⟩,(R u121 Z2953 121),Z4396⟩⟩,⟨⟨⟨Z160,(R Z4878 u76 76),Z160,Z160⟩,⟨Z982,Z6430,Z982,Z982⟩,⟨(R u121 Z2117 121),Z7398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3439⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5096 u50 50) u84 84) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z6768,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2425 u63 63),(R (R Z7708 u98 98) u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3670⟩,⟨⟨Z551,(R (R Z5467 u50 50) u114 114),Z551,Z551⟩,⟨(R u95 Z1640 95),Z6888,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u56 Z2672 56),(R Z4021 u76 76)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5772,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7091 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R Z3118 u108 108) u123 123),(R (R Z4628 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u76 76),Z5986,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1975 u98 98) u118 118),Z7164,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R u126 Z3303 126)⟩,⟨⟨Z247,(R (R Z4933 u22 22) u53 53),Z247,Z247⟩,⟨Z1108,(R Z6566 u28 28),Z1108,Z1108⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7463 u98 98),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3500⟩,⟨⟨(R u71 Z369 71),(R (R Z5198 u22 22) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,(R Z6802 u108 108),Z1427,Z1427⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7823 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3754⟩,⟨⟨Z632,(R (R Z5575 u50 50) u114 114),Z632,Z632⟩,⟨(R (R Z1738 u38 38) u50 50),Z6932,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R (R Z2769 u118 118) u125 125),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4786 u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z6130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),(R Z7217 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨Z297,(R (R Z5008 u38 38) u53 53),Z297,Z297⟩,⟨(R u7 Z1148 7),Z6717,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z7518 u108 108),Z2295,Z2295⟩,Z3570⟩,⟨⟨Z436,(R Z5322 u90 90),Z436,Z436⟩,⟨(R u126 Z1536 126),Z6837,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨Z680,(R (R Z5666 u50 50) u114 114),Z680,Z680⟩,⟨Z1821,Z7028,Z1821,Z1821⟩,(R u56 (R u54 Z2890 54) 56),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4852 u38 38) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z6362 u28 28),Z961,Z961⟩,⟨Z2074,Z7300,Z2074,Z2074⟩,Z3412⟩,⟨⟨(R u71 Z320 71),(R (R Z5065 u22 22) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u22 22),(R Z6744 u108 108),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u126 Z2382 126),(R Z7595 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨Z499,(R Z5395 u90 90),Z499,Z499⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6869,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,Z2649,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z705,(R (R Z5728 u38 38) u53 53),Z705,Z705⟩,⟨Z1837,Z7069,Z1837,Z1837⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4469 u38 38)⟩⟩,⟨⟨⟨Z164,(R (R Z4885 u53 53) u76 76),Z164,Z164⟩,⟨Z1023,Z6450,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7407 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3449⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6780,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),Z7725,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3692⟩,⟨⟨Z559,Z5483,Z559,Z559⟩,⟨Z1649,(R Z6893 u98 98),Z1649,Z1649⟩,(R u56 Z2683 56),(R Z4030 u76 76)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5817 u50 50) u114 114),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1900,Z7100,Z1900,Z1900⟩,(R u126 Z3200 126),(R Z4636 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4758 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z809 u76 76),Z6010,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1984 7),Z7189,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4946 u50 50) u90 90) u114 114),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1119,Z6634,Z1119,Z1119⟩,⟨Z2254,(R Z7470 u108 108),Z2254,Z2254⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6811,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2488,(R Z7843 u108 108),Z2488,Z2488⟩,Z3760⟩,⟨⟨Z649,Z5610,Z649,Z649⟩,⟨(R Z1789 u43 43),Z6939,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u56 Z2832 56),(R (R (R Z4168 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4807 u50 50) u76 76) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u22 22),Z6166,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u71 Z2021 71),Z7241,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R Z5017 u53 53),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z6727 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2325,Z7559,Z2325,Z2325⟩,Z3591⟩,⟨⟨Z456,(R Z5342 u90 90),Z456,Z456⟩,⟨(R u95 Z1581 95),(R Z6843 u28 28),(R u95 Z1581 95),(R u95 Z1581 95)⟩,Z2613,Z3864⟩,⟨⟨Z689,Z5685,Z689,Z689⟩,⟨Z1825,Z7040,Z1825,Z1825⟩,(R (R u56 Z2903 56) u64 64),Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z6386 u108 108),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2081 u120 120),Z7314,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6751,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),(R Z7619 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1606,Z6875,Z1606,Z1606⟩,Z2658,(R Z3996 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1854,Z7075,Z1854,Z1854⟩,(R u57 Z3022 57),(R (R Z4492 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4892 u50 50) u76 76) u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R Z6494 u28 28),Z1051,Z1051⟩,⟨Z2151,Z7417,Z2151,Z2151⟩,Z3456⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6786,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u127 Z2435 127),(R Z7752 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3713⟩,⟨⟨(R Z572 u28 28),(R (R Z5494 u50 50) u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1663 1),(R Z6897 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2700,(R Z4058 u90 90)⟩,⟨⟨Z771,(R (R (R Z5824 u50 50) u53 53) u114 114),Z771,Z771⟩,⟨Z1914,(R Z7120 u98 98),Z1914,Z1914⟩,(R u126 Z3206 126),(R (R Z4675 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4734 u22 22) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R (R Z5858 u50 50) u53 53) u114 114),Z787,Z787⟩,⟨Z1952,(R Z7145 u98 98),Z1952,Z1952⟩,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z6526,Z1064,Z1064⟩,⟨(R Z2187 u98 98),Z7437,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3472⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1372 95),Z6792,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7801 u98 98),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3729⟩,⟨⟨Z620,(R (R Z5515 u50 50) u114 114),Z620,Z620⟩,⟨(R u65 Z1700 65),Z6919,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4084⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z6050,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z7200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨Z290,Z4969,Z290,Z290⟩,⟨(R Z1128 u118 118),Z6686,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2259,(R Z7491 u28 28),Z2259,Z2259⟩,Z3525⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2502 u108 108),Z3820⟩,⟨⟨Z657,Z5630,Z657,Z657⟩,⟨(R u107 Z1799 107),Z6954,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u127 Z2866 127),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4828 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6294,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2052 u38 38),(R Z7279 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3380⟩,⟨⟨(R u7 Z312 7),(R (R Z5036 u50 50) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),Z6735,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),Z7586,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3615⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z6858 u98 98),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,Z2632,Z3898⟩,⟨⟨Z696,(R (R (R Z5694 u50 50) u53 53) u114 114),Z696,Z696⟩,⟨Z1830,(R Z7049 u108 108),Z1830,Z1830⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z6410 u28 28),Z976,Z976⟩,⟨(R u57 Z2102 57),(R Z7328 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z6764,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R (R Z7693 u28 28) u108 108),Z2401,Z2401⟩,Z3661⟩,⟨⟨Z547,(R (R (R Z5458 u38 38) u50 50) u114 114),Z547,Z547⟩,⟨(R u95 Z1635 95),Z6885,(R u95 Z1635 95),(R u95 Z1635 95)⟩,(R Z2665 u123 123),(R Z4012 u76 76)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5768 u50 50) u114 114),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7084,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4576 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4743 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,Z5974,Z799,Z799⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7159 u108 108),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4927 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z6550 u28 28),Z1103,Z1103⟩,⟨(R u107 Z2233 107),(R Z7446 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 Z1379 95),(R Z6798 u98 98),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2463,(R Z7810 u98 98),Z2463,Z2463⟩,Z3739⟩,⟨⟨Z628,Z5559,Z628,Z628⟩,⟨(R Z1734 u38 38),Z6926,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2764,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4778 u22 22) u50 50) u76 76) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z6098,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z7210,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3341⟩,⟨⟨Z294,(R Z4987 u53 53),Z294,Z294⟩,⟨(R u7 Z1139 7),Z6713,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u43 43),(R Z7512 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3564⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1487 95),Z6833,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R Z2506 u108 108),Z3833⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5641 u50 50) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,(R Z6967 u108 108),Z1818,Z1818⟩,(R u56 Z2884 56),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4842 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z6350,Z940,Z940⟩,⟨Z2067,Z7294,Z2067,Z2067⟩,Z3386⟩,⟨⟨(R u7 Z317 7),(R (R Z5045 u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),Z6741,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2347 u125 125),(R Z7592 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3619⟩,⟨⟨(R Z491 u90 90),(R Z5380 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1591 95),Z6864,(R u95 Z1591 95),(R u95 Z1591 95)⟩,Z2643,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z702,(R Z5715 u38 38),Z702,Z702⟩,⟨Z1834,Z7061,Z1834,Z1834⟩,(R u121 Z2961 121),Z4422⟩⟩,⟨⟨⟨Z161,(R Z4881 u76 76),Z161,Z161⟩,⟨Z983,(R Z6434 u108 108),Z983,Z983⟩,⟨(R u121 Z2119 121),Z7400,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441⟩,⟨⟨Z334,(R (R Z5098 u53 53) u84 84),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z6771 u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7709 u98 98),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3689⟩,⟨⟨Z553,(R Z5469 u53 53),Z553,Z553⟩,⟨(R u95 Z1642 95),Z6889,(R u95 Z1642 95),(R u95 Z1642 95)⟩,(R u56 Z2673 56),(R Z4022 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5774 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7096,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R (R Z3120 u108 108) u123 123),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z5990 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1976 u98 98) u118 118),Z7165,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z268 u22 22),(R Z4939 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1113,(R (R Z6614 u98 98) u108 108),Z1113,Z1113⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7464 u98 98) u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6804,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2479 u64 64),Z7825,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3756⟩,⟨⟨Z635,(R (R Z5592 u50 50) u114 114),Z635,Z635⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,(R (R Z2770 u118 118) u125 125),(R Z4161 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4791 u76 76) u90 90),Z35,Z35⟩,⟨(R u65 Z854 65),Z6142,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7222,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355⟩,⟨⟨Z298,Z5013,Z298,Z298⟩,⟨(R u71 Z1158 71),Z6718,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z7520,Z2310,Z2310⟩,Z3572⟩,⟨⟨Z440,(R Z5327 u90 90),Z440,Z440⟩,⟨(R u126 Z1541 126),Z6838,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2550 121),Z3860⟩,⟨⟨Z683,Z5670,Z683,Z683⟩,⟨Z1822,Z7037,Z1822,Z1822⟩,(R u56 (R u54 Z2891 54) 56),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4853 u38 38) u50 50) u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z6370 u98 98),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2077 u120 120),Z7302,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3413⟩,⟨⟨(R u71 Z321 71),(R (R Z5066 u22 22) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z6748,Z1210,Z1210⟩,⟨(R u126 Z2384 126),(R Z7596 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3635⟩,⟨⟨Z514,(R (R (R Z5397 u50 50) u90 90) u114 114),Z514,Z514⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z6870 u108 108),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,Z2651,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,Z7071,Z1838,Z1838⟩,(R u126 (R u121 Z2992 121) 126),Z4474⟩⟩,⟨⟨⟨Z165,(R Z4887 u76 76),Z165,Z165⟩,⟨(R Z1044 u22 22),(R Z6462 u98 98),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2126 121),Z7412,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u7 Z338 7),(R (R Z5138 u38 38) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6782,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2432 107),(R (R Z7743 u28 28) u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3696⟩,⟨⟨Z561,(R Z5484 u53 53),Z561,Z561⟩,⟨Z1652,Z6894,Z1652,Z1652⟩,(R u56 Z2684 56),(R (R Z4036 u53 53) u76 76)⟩,⟨⟨Z758,Z5818,Z758,Z758⟩,⟨Z1902,Z7102,Z1902,Z1902⟩,(R u126 Z3202 126),(R (R Z4650 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4761 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z6014 u108 108),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1986 7),Z7191,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨Z285,(R Z4950 u90 90),Z285,Z285⟩,⟨(R Z1124 u118 118),(R Z6638 u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2255,(R Z7479 u108 108),Z2255,Z2255⟩,Z3517⟩,⟨⟨(R u1 Z392 1),(R Z5237 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6813,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2489,(R Z7844 u108 108),Z2489,Z2489⟩,Z3762⟩,⟨⟨Z651,(R (R Z5611 u50 50) u114 114),Z651,Z651⟩,⟨(R Z1790 u43 43),Z6941,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4809 u53 53) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u22 22) u50 50),Z6174,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u71 Z2022 71),Z7243,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u7 Z305 7),Z5019,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z6731,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2330,(R Z7568 u28 28),Z2330,Z2330⟩,Z3593⟩,⟨⟨Z459,(R Z5344 u90 90),Z459,Z459⟩,⟨(R u95 Z1582 95),(R (R Z6844 u28 28) u108 108),(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2619,Z3866⟩,⟨⟨Z690,(R (R Z5687 u50 50) u114 114),Z690,Z690⟩,⟨Z1826,Z7042,Z1826,Z1826⟩,(R u57 Z2940 57),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z6394,Z969,Z969⟩,⟨(R Z2082 u120 120),Z7315,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R (R Z5074 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6753,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),(R Z7623 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R Z519 u43 43),(R (R Z5425 u50 50) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6876,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R Z2660 u123 123),(R Z4002 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1863,Z7077,Z1863,Z1863⟩,(R u57 Z3033 57),(R Z4516 u38 38)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4905 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1053,(R Z6502 u98 98),Z1053,Z1053⟩,⟨(R (R Z2159 u46 46) u58 58),Z7418,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u7 Z342 7),(R (R Z5146 u38 38) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6787,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2438 107),(R Z7761 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3715⟩,⟨⟨Z599,(R (R (R Z5495 u50 50) u53 53) u114 114),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2713 u114 114) u120 120),(R Z4060 u90 90)⟩,⟨⟨Z774,(R (R Z5826 u50 50) u114 114),Z774,Z774⟩,⟨Z1919,Z7123,Z1919,Z1919⟩,(R u126 Z3209 126),(R (R Z4676 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4735 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z5954,Z788,Z788⟩,⟨Z1954,(R Z7147 u98 98),Z1954,Z1954⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4917 u53 53) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z6530,Z1070,Z1070⟩,⟨(R (R Z2188 u98 98) u108 108),Z7439,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3475⟩,⟨⟨(R u71 Z363 71),(R Z5167 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 Z1373 95),Z6793,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2454,(R (R Z7804 u98 98) u108 108),Z2454,Z2454⟩,Z3732⟩,⟨⟨Z621,(R (R Z5526 u50 50) u114 114),Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z6922 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2757,Z4092⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4771 u22 22) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z6058,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),Z7201,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨Z291,Z4981,Z291,Z291⟩,⟨Z1129,(R Z6694 u108 108),Z1129,Z1129⟩,⟨Z2260,Z7496,Z2260,Z2260⟩,Z3547⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1475 95),(R Z6829 u28 28),(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R Z2503 u108 108),Z3823⟩,⟨⟨Z663,(R (R Z5632 u50 50) u114 114),Z663,Z663⟩,⟨(R u107 Z1805 107),(R Z6955 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u127 Z2868 127),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4832 u50 50) u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z6306,Z917,Z917⟩,⟨Z2057,(R Z7283 u108 108),Z2057,Z2057⟩,Z3382⟩,⟨⟨(R u7 Z314 7),(R Z5038 u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6737,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2344 u125 125),(R (R Z7589 u28 28) u98 98),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3616⟩,⟨⟨(R Z488 u76 76),(R Z5374 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z6859 u98 98) u108 108),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,Z2637,(R Z3903 u84 84)⟩,⟨⟨Z699,(R (R Z5696 u50 50) u114 114),Z699,Z699⟩,⟨Z1831,Z7053,Z1831,Z1831⟩,(R u121 Z2951 121),Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4876 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z6418 u98 98),Z977,Z977⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7385,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3433⟩,⟨⟨(R u71 Z331 71),(R (R Z5086 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z6765,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z7695 u28 28),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3663⟩,⟨⟨Z548,(R (R Z5460 u38 38) u53 53),Z548,Z548⟩,⟨(R u95 Z1637 95),Z6886,(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2666,(R Z4018 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5769,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7087 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4745 u50 50) u76 76) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,Z5978,Z800,Z800⟩,⟨(R (R Z1973 u98 98) u118 118),Z7160,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4930 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z6554 u28 28) u108 108),Z1104,Z1104⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7449 u28 28) u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3495⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,Z6800,Z1381,Z1381⟩,⟨Z2472,(R (R Z7812 u98 98) u108 108),Z2472,Z2472⟩,Z3750⟩,⟨⟨Z629,(R (R Z5560 u50 50) u114 114),Z629,Z629⟩,⟨(R (R Z1735 u38 38) u50 50),Z6927,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R Z2766 u118 118) u125 125),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4780 u22 22) u53 53) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z6118,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R Z7211 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3351⟩,⟨⟨Z295,(R (R Z4996 u50 50) u114 114),Z295,Z295⟩,⟨(R u7 Z1141 7),Z6715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2266 u43 43),Z7516,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3566⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),Z6834,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2544 121),Z3854⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5657 u38 38) u50 50) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1819,(R Z6999 u28 28),Z1819,Z1819⟩,(R u56 Z2885 56),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4843 u50 50) u76 76) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z6354,Z943,Z943⟩,⟨Z2069,(R Z7297 u28 28),Z2069,Z2069⟩,Z3388⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,Z6742,Z1199,Z1199⟩,⟨(R u126 Z2377 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3620⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5390 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z6865 u108 108),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z2645,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z703,(R (R (R Z5726 u38 38) u50 50) u114 114),Z703,Z703⟩,⟨Z1835,Z7063,Z1835,Z1835⟩,(R u121 Z2962 121),Z4430⟩⟩,⟨⟨⟨Z162,(R (R (R Z4883 u50 50) u76 76) u114 114),Z162,Z162⟩,⟨Z986,Z6442,Z986,Z986⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7401 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5120 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z6773,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7714 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3690⟩,⟨⟨Z555,Z5481,Z555,Z555⟩,⟨Z1643,Z6890,Z1643,Z1643⟩,Z2674,(R (R (R Z4026 u50 50) u76 76) u114 114)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z5775 u50 50) u53 53) u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1897 u53 53),(R Z7097 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3121 u108 108) u123 123),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4755 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z5998 u98 98),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1977,(R Z7167 u108 108),Z1977,Z1977⟩,Z3317⟩,⟨⟨(R Z269 u38 38),(R Z4944 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,(R Z6622 u98 98),Z1114,Z1114⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7465 u98 98),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3503⟩,⟨⟨Z386,(R (R (R Z5216 u22 22) u50 50) u114 114),Z386,Z386⟩,⟨(R (R Z1442 u84 84) u90 90),Z6807,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7828 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3757⟩,⟨⟨Z646,(R Z5601 u38 38),Z646,Z646⟩,⟨(R Z1787 u43 43),(R Z6936 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2771 u125 125),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z6150,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z7223 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357⟩,⟨⟨(R u7 Z302 7),Z5014,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),Z6725,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7529 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3579⟩,⟨⟨Z452,(R (R (R Z5334 u50 50) u90 90) u114 114),Z452,Z452⟩,⟨(R u126 Z1542 126),(R (R Z6840 u28 28) u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨Z684,(R (R Z5681 u50 50) u114 114),Z684,Z684⟩,⟨Z1823,Z7038,Z1823,Z1823⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4292 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4855 u38 38) u53 53) u76 76),Z88,Z88⟩,⟨(R Z966 u84 84),Z6374,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2079 u120 120),(R Z7303 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3415⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z6749,Z1222,Z1222⟩,⟨(R u126 Z2386 126),(R Z7607 u98 98),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨(R Z515 u43 43),(R Z5401 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6871,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,Z2652,(R Z3992 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5736 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1850,(R Z7072 u28 28),Z1850,Z1850⟩,(R u126 (R u121 Z2997 121) 126),Z4485⟩⟩,⟨⟨⟨Z166,(R (R (R Z4889 u50 50) u76 76) u114 114),Z166,Z166⟩,⟨(R (R Z1046 u22 22) u53 53),Z6466,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2128 121),(R Z7413 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u7 Z339 7),(R (R Z5140 u38 38) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6783 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z7746 u28 28) u98 98),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3708⟩,⟨⟨Z564,Z5486,Z564,Z564⟩,⟨Z1658,Z6895,Z1658,Z1658⟩,(R u56 Z2685 56),(R Z4042 u76 76)⟩,⟨⟨Z761,(R Z5819 u53 53),Z761,Z761⟩,⟨Z1903,(R Z7103 u108 108),Z1903,Z1903⟩,(R u126 Z3203 126),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4762 u50 50) u76 76) u84 84) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z6022,Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z7192 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322⟩,⟨⟨Z287,(R (R Z4960 u50 50) u114 114),Z287,Z287⟩,⟨(R Z1125 u118 118),Z6646,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2256,(R Z7484 u108 108),Z2256,Z2256⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R Z5240 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6814 u108 108),Z1447,Z1447⟩,Z2495,Z3763⟩,⟨⟨Z652,(R Z5613 u53 53),Z652,Z652⟩,⟨(R Z1791 u43 43),(R Z6942 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u127 Z2862 127),(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4813 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6178,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7244 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u7 Z306 7),Z5029,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6732,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2334,(R Z7578 u28 28),Z2334,Z2334⟩,Z3595⟩,⟨⟨Z462,(R Z5345 u90 90),Z462,Z462⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z6846 u28 28),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,Z2620,Z3868⟩,⟨⟨Z692,(R Z5689 u53 53),Z692,Z692⟩,⟨Z1827,(R Z7043 u28 28),Z1827,Z1827⟩,(R u57 Z2941 57),Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4862 u50 50) u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z6398,Z971,Z971⟩,⟨Z2083,(R Z7316 u108 108),Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R (R Z5078 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6754 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2393 126),Z7624,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R u107 Z535 107),Z5435,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6877,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R Z2661 u123 123),(R (R Z4006 u38 38) u76 76)⟩,⟨⟨(R u7 Z723 7),Z5761,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z7078 u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z3071,Z4562⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4908 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1054,Z6506,Z1054,Z1054⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7419 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u7 Z343 7),(R Z5149 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),Z6788,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7768 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3725⟩,⟨⟨Z606,(R (R Z5497 u50 50) u114 114),Z606,Z606⟩,⟨(R u1 Z1672 1),Z6899,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4064⟩,⟨⟨Z777,(R Z5828 u53 53),Z777,Z777⟩,⟨Z1920,(R Z7124 u108 108),Z1920,Z1920⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R (R Z4680 u50 50) u53 53) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27000 ok27000)
