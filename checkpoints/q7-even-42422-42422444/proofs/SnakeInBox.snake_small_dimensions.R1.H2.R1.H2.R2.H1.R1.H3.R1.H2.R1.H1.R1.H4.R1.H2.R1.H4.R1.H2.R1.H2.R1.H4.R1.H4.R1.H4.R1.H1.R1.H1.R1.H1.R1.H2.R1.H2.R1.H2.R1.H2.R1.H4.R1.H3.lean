import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s35619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543052295) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 7822284264148849655836) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 8043645209526441345082) (lf 15503843527) (lf 15503843527)) (node (lf 16040943847) (lf 1044916484390240276) (lf 16040943847) (lf 16040943847))) (node (node (lf 1138699) (lf 116557292929076) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 864793387331960872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448519) (lf 1053962172994633800) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 7674755346455666966554) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 900825487650652224) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 981890283426496576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558297154224209946) (lf 8560009900915381501960) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391797) (lf 8560226092389193351210) (lf 3391797) (lf 3391797))) (node (node (lf 101165808386184) (lf 128657893621771) (lf 101165808386184) (lf 101165808386184)) (node (lf 12684992669) (lf 119860458373172) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 828750301761896460) (lf 6913024035) (lf 6913024035)) (lf 3539297))) (node (node (node (lf 1597573) (lf 13691314216) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 1117004868243882012) (lf 12953329823) (lf 12953329823)) (node (lf 15638012103) (lf 8265096210403906191418) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 837769590141796363) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 1008916274136809512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085524113) (lf 1035951073288568928) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 1044936279357980704) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 981901278542774356) (lf 3959857203) (lf 3959857203)) (node (lf 14832853197) (lf 936849886690279432) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 108863999901766) (lf 3277119) (lf 3277119))) (node (node (lf 8043492070650799079562) (lf 954848888546983964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 1117015860944044084) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1044936278015803404) (lf 61029942616135) (lf 61029942616135)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 105564659515399) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 100067101294632) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1053952276852965440) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307046488) (lf 6272613645666841002010) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 647179) (lf 1008906378532012043) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 1117012562409111592) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 8486511200076538052698) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 8560226089090658467876) (lf 3244315) (lf 3244315))) (node (node (lf 14295474325) (lf 1117002668079775816) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 900819985864507444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 5903624713299868942348) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 8560226107782356140102) (lf 3457353) (lf 3457353))) (node (node (lf 103914654638235) (lf 1116987276057837596) (lf 103914654638235) (lf 103914654638235)) (node (lf 1728707) (lf 8486367065097252634678) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 6125012668180596998164) (lf 131407143297191) (lf 131407143297191)) (lf 85771235426332))) (node (node (node (lf 319495) (lf 15704883339) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 116553870114856) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432077) (lf 8486511185782886891584) (lf 14027432077) (lf 14027432077)) (node (lf 2105569) (lf 828755800259641370) (lf 2105569) (lf 2105569))) (node (node (lf 1695903) (lf 112162668757003) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 112162401255478) (lf 3288719399) (lf 3288719399)) (node (lf 14966907031) (lf 7674512142180183867400) (lf 14966907031) (lf 14966907031)) (node (lf 3162407) (lf 1044936279760633894) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 1008922874092453972) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 900825483422728244) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 7305586270103599759372) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 8117414157133615890572) (lf 7822239228152575868956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1745101) (lf 8265096208204882935862) (lf 1745101) (lf 1745101)) (node (lf 15638257865) (lf 828752501322055700) (lf 15638257865) (lf 15638257865)) (lf 954848891969896476)))) (node (node (node (node (lf 548869) (lf 9328558120) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 1053947876390469660) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874311) (lf 918844287629197370) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 8560226080294565445652) (lf 16040943791) (lf 16040943791))) (node (node (lf 614411) (lf 119852807651339) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 981886979388424232) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 9150593976835685220424) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 8560027928508030550048) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 954868683179196480) (lf 14026940553) (lf 14026940553)) (node (lf 4362477609) (lf 112163609215048) (lf 4362477609) (lf 4362477609)) (node (lf 121510733373595) (lf 8191093033839028895752) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 96762929332272) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 128658296324107) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 136353133035572) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859747) (lf 8560009903114404757516) (lf 1859747) (lf 1859747)) (lf 3309935))) (node (node (node (lf 1597575) (lf 116557561364520) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 1053958871506911260) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147913) (lf 8265123232001670463546) (lf 128106595147913) (lf 128106595147913)) (node (lf 1666396739890462770) (lf 999900282413105174) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552835717) (lf 900819990092513334) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 116561923440680) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 1117019165116268646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1117009267364134996) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 74772696776712) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 114361558040656) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 128653329760284) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 7084387493895012302902) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798918) (lf 891789697939456012) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 109962706640968) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 13691617320) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 1008918479602712640) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712007864) (lf 7453205266386399789082) (lf 16712007864) (lf 16712007864))) (node (node (lf 1187979) (lf 1035927979182309430) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 100067101294644) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 1117021365079048282) (lf 48933972369429) (lf 48933972369429)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 10256632915856606773254) (lf 119860458373131) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1008906378532012084) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (node (lf 3211601) (lf 8560226109981379395658) (lf 3211601) (lf 3211601))) (node (node (lf 103914386186381) (lf 900805692213329948) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 8043681236124437119030) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 693635710636474388) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85765396856843))) (node (node (node (lf 1368199) (lf 100064618266676) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 15703900200) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1117021363334217792) (lf 1695823) (lf 1695823)) (node (lf 17248821441) (lf 7453277323980437848090) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 954865384912748602) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1035927981396901942) (lf 4228243499) (lf 4228243499)) (node (lf 14899789974) (lf 7674521149379438624776) (lf 14899789974) (lf 14899789974)) (node (lf 3309863) (lf 891803991590617126) (lf 3309863) (lf 3309863))) (node (node (lf 12416376981) (lf 128657088667732) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 1008911876090232884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 6125012663782550487052) (lf 141302345490641) (lf 141302345490641)) (lf 3539291)) (node (node (lf 4228128799) (lf 1053942378832248860) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611940484) (lf 8265123229802647207990) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407411962059) (lf 7674593213570546450452) (lf 131407411962059) (lf 131407411962059)) (lf 981870486713761803)))) (node (node (node (node (lf 286739) (lf 102258474024971) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 8043681221830785957916) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 8486403096093294919738) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944145) (lf 6051225692985136201750) (lf 7449944145) (lf 7449944145))) (node (node (lf 1663115) (lf 126453166161972) (lf 1663115) (lf 1663115)) (node (lf 57727649128485) (lf 112163071459368) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 1008922878454530132) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 8560036935707285307424) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 981890281211904064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 1035937877001551944) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 747672310840082440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 8560199074089963962416) (lf 3522871) (lf 3522871))) (node (node (lf 85232590957989897410068490) (lf 136355146457208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 128657088217140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 747674509863337996) (lf 15772442819) (lf 15772442819)) (lf 3506545))) (node (node (node (lf 1335443) (lf 15704612904) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 1053962170041843740) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035209) (lf 9150593969139103825978) (lf 128107132035209) (lf 128107132035209)) (node (lf 15168323762) (lf 8560181045397803286550) (lf 15168323762) (lf 15168323762))) (node (node (lf 7527046280383705464964) (lf 112162400288779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361715875) (lf 15705145384) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 1053962173799940180) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122323) (lf 1008916274136809479) (lf 46732801122323) (lf 46732801122323)) (node (lf 837769598262853778) (lf 1117012565899018330) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265136760400524181660) (lf 8191246156226359771144) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522881) (lf 108857557303358) (lf 3522881) (lf 3522881))) (node (node (lf 18143888187405) (lf 864785696924631068) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 8043618185729653817398) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608643271) (lf 999876089399148556) (lf 128108608643271) (lf 128108608643271)) (lf 9060024331))) (node (node (node (lf 11074117765) (lf 116559775957003) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 126455380754472) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 8265096213702441074752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810621) (lf 828752501724708890) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 116559775957044) (lf 103915728511117) (lf 103915728511117)) (node (lf 186922882998292) (lf 1117021365884354662) (lf 186922882998292) (lf 186922882998292)) (node (lf 3178785) (lf 792724799788285990) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 15705145483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 828762948696850582) (lf 900822184887795764) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826975) (lf 7453151215494289850380) (lf 1826975) (lf 1826975)) (node (lf 3375445) (lf 1044949469739286608) (lf 3375445) (lf 3375445))) (node (node (lf 121506840682637) (lf 1008892084880834588) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646787) (lf 9150485880549023481910) (lf 1646787) (lf 1646787)) (node (lf 66527500755017) (lf 6051252713483388846100) (lf 66527500755017) (lf 66527500755017)) (lf 819740903416971292))) (node (node (node (lf 9740061023700435124228) (lf 102258474123275) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 900819985864507432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1117004871196672072) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 909828290133966874) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 112162669690938) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 828747002958528520) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 999890383050309670) (lf 3162411) (lf 3162411))) (node (node (lf 10805747849) (lf 1008926172627337306) (lf 10805747849) (lf 10805747849)) (node (lf 103366643761306) (lf 112163608395828) (lf 103366643761306) (lf 103366643761306)) (node (lf 141302345375905) (lf 693631312589963276) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 6375596059) (lf 918836589034422300) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 8486511180285328752694) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139978) (lf 7674638249566820237332) (lf 130857656139978) (lf 130857656139978)) (lf 1008892087766876188)))) (node (node (node (node (lf 1106053) (lf 105562444922920) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 9150485866255372320796) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57730333745161) (lf 1008918479200059450) (lf 57730333745161) (lf 57730333745161)) (node (lf 860209) (lf 7453178242589612261398) (lf 860209) (lf 860209))) (node (node (lf 1206973497100812292) (lf 15704612916) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10920940892388331929608) (lf 1035933474257109032) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6510223433) (lf 1008926176989413466) (lf 6510223433) (lf 6510223433)) (node (lf 3260685) (lf 891813892027105312) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1035933474257109003) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 119860459044954) (lf 105564995960976) (lf 105564995960976)) (node (lf 990912328639266970) (lf 828759097586614280) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3506491) (lf 1044931877553242160) (lf 3506491) (lf 3506491))) (node (node (lf 120407060603027) (lf 837755296490520604) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 128657490919476) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859749) (lf 7305703363693911605260) (lf 1859749) (lf 1859749)) (lf 3252619))) (node (node (node (lf 1089541) (lf 100067101294603) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360290619402) (lf 7822320312737077985344) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2039929) (lf 999881586957287446) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 954863185889493046) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 1035944469373550632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046450943836164) (lf 1035937874518523976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 1117019162968784998) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312652513886238) (lf 1044909887320686600) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3227975) (lf 1044949469739221054) (lf 3227975) (lf 3227975))) (node (node (lf 1279038238836817932) (lf 981879287236476956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 918839889314185270) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 7674521155976508391444) (lf 128108608413863) (lf 128108608413863)) (lf 126452897726475))) (node (node (node (lf 1351813) (lf 123156845821963) (lf 1351813) (lf 1351813)) (node (lf 11611185315) (lf 102258474123304) (lf 11611185315) (lf 11611185315)) (node (lf 14832738507) (lf 8265123235300205346880) (lf 14832738507) (lf 14832738507)) (node (lf 2097390) (lf 7453232287984164061210) (lf 2097390) (lf 2097390))) (node (node (lf 1302663) (lf 864793387331960843) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 15704883252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960574963860) (lf 7305541231908302716936) (lf 120960574963860) (lf 120960574963860)) (node (lf 3326241) (lf 909828290939273254) (lf 3326241) (lf 3326241))) (node (node (lf 1302679) (lf 981901276328181844) (lf 1302679) (lf 1302679)) (node (lf 136902151184567) (lf 1008908577555300404) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 8559955859918876213260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 1071984262045827160) (lf 3539285) (lf 3539285))) (node (node (lf 8117288054694580748428) (lf 6863008536317934354460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295867593) (lf 1035940076695896118) (lf 14295867593) (lf 14295867593)) (node (lf 8121032745) (lf 720657308400746516) (lf 8121032745) (lf 8121032745)) (lf 864776894657298443))) (node (node (node (lf 9740205152083120300038) (lf 105562444922932) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 1008906378532012072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 1053958874459701320) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 909811792090742810) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 1116994971229945914) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 128655344107578) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 6051252706886319079432) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 101166478983210) (lf 3244337) (lf 3244337))) (node (node (lf 87970997764232) (lf 1117012562409111563) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685107373) (lf 1035937872303685684) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564843680) (lf 8559982881516640485388) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440993)) (node (node (lf 10805829787) (lf 8486340029205837201436) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 1117021362663129142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071985919098699946) (lf 101165002588180) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 128653330571292))))) (node (node (node (node (node (lf 90117) (lf 11543052299) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 8043645193033766928412) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8265006138411358617658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994831) (lf 7674737328758622568468) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 106507) (lf 116553870114827) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 900822184887795752) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 9150566955237920948296) (lf 14966989007) (lf 14966989007)) (node (lf 3547567) (lf 936833390794637338) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 900825487919087680) (lf 14026940557) (lf 14026940557)) (node (lf 3288719401) (lf 1008911881190768704) (lf 3288719401) (lf 3288719401)) (node (lf 1558295504352788506) (lf 828752500516749320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 1044928579018358826) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 123158993305652) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892579) (lf 720652910354235404) (lf 1892579) (lf 1892579)) (lf 3424615))) (node (node (node (lf 1138823) (lf 13691346984) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 8043735265026314502172) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 8486457139288823463994) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 837769595577647158) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 1035937872303685672) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322191048) (lf 128657894506592) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244303) (lf 1044923081460006944) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1008922876307046484) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 101164197281800) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 1044943977549987910) (lf 3309887) (lf 3309887))) (node (node (lf 8043618172539944263818) (lf 981870486713860124) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171361) (lf 128658296324148) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616103) (lf 76971720032268) (lf 61029942616103) (lf 61029942616103)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 105564659515403) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 102266124582952) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 9150485886046581620800) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303956185273) (lf 828750302701420570) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 1008906381418037302) (lf 647199) (lf 647199)) (node (lf 103915728511147) (lf 1035951066443415592) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 1053965472737525850) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 999889283538681892) (lf 3277083) (lf 3277083))) (node (node (lf 14295408773) (lf 116561923858516) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 112162400288820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 6051198665889813790732) (lf 15101321435) (lf 15101321435)) (node (lf 3490121) (lf 1044943972181147718) (lf 3490121) (lf 3490121))) (node (node (lf 86322065875085) (lf 819740897712701468) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 1053947878135300150) (lf 1859779) (lf 1859779)) (node (lf 1071984270166999238) (lf 6272586620770541846548) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 94568469200907))) (node (node (node (lf 581639) (lf 136350985674872) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 119852807651368) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301325) (lf 1053965470992695360) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105537) (lf 7305676349792728727578) (lf 2105537) (lf 2105537))) (node (node (lf 1695919) (lf 112162669420602) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 954863188104085558) (lf 4228259887) (lf 4228259887)) (node (lf 14899888326) (lf 666607517547266056) (lf 14899888326) (lf 14899888326)) (node (lf 3211559) (lf 1071957877524906022) (lf 3211559) (lf 3211559))) (node (node (lf 12282224791) (lf 1035944471588290644) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 112163071459380) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738332016672) (lf 8559964867118130970636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391835)) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1302559) (lf 1302559)) (node (lf 14295867525) (lf 8486457137089800208438) (lf 14295867525) (lf 14295867525)) (node (lf 136904835915977) (lf 7674584206371291693076) (lf 136904835915977) (lf 136904835915977)) (lf 954848888546885643)))) (node (node (node (node (lf 155659) (lf 100064618266664) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 9150449837458353291292) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453641) (lf 7822320309438543102010) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 8781587009179482718228) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 119856096297012) (lf 1155211) (lf 1155211)) (node (lf 57727649128487) (lf 1008908577555300392) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 1053968770064498760) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 6494001599448057430048) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 954868679756480523) (lf 11879587985) (lf 11879587985)) (node (lf 3288670225) (lf 954873083708735560) (lf 3288670225) (lf 3288670225)) (node (lf 122610245066955) (lf 828753600028393480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 981901273039798324) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 828753600296828940) (lf 15772475619) (lf 15772475619)) (lf 3441009))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 9150539909450900865052) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638077641) (lf 9150566947541339553850) (lf 15638077641) (lf 15638077641)) (node (lf 1859795) (lf 1044936278686892054) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 900819985864507403) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 119860458373160) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322158224) (lf 136355146989688) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 954873077803057163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1008926174841929818) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 7453376393276635529224) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 1044949475108126800) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 1116978477548240924) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 7379535399074901999670) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 8191246158425383026700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 13691617291) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 116559775957032) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 128656552230976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140754200363192) (lf 720660608680460314) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1187975) (lf 128655074705415) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 105564659515444) (lf 103915460059277) (lf 103915460059277)) (node (lf 186922882998354) (lf 1053968771675111520) (lf 186922882998354) (lf 186922882998354)) (node (lf 3440925) (lf 828759099599880230) (lf 3440925) (lf 3440925))) (node (node (lf 1252017190627065862) (lf 123158993625184) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 100617327796375) (lf 128655074705460) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 828743704692031500) (lf 1827035) (lf 1827035)) (node (lf 3244369) (lf 999910174259609674) (lf 3244369) (lf 3244369))) (node (node (lf 121506572230797) (lf 112160655441948) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 8265042165009354391606) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 7305604288900155785236) (lf 1908841) (lf 1908841)) (lf 85771235524636))) (node (node (node (lf 1630343) (lf 100059182432267) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 136347495333928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 981896882375311432) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 792718202718519322) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 128655075672118) (lf 7449468971) (lf 7449468971)) (node (lf 122059885166742) (lf 675614716802023432) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326247) (lf 8560181054193896308774) (lf 3326247) (lf 3326247))) (node (node (lf 10805764233) (lf 1117009263874179079) (lf 10805764233) (lf 10805764233)) (node (lf 102816351084699) (lf 1035933474257109044) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 6272586616372495335436) (lf 123710025113761) (lf 123710025113761)) (lf 3162463)) (node (node (lf 6375612447) (lf 9150404801462079504412) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 747678907909849108) (lf 131407411962027) (lf 131407411962027)) (lf 981870490002604060)))) (node (node (node (node (lf 548883) (lf 102263909990440) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 8265042150715703230492) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333810761) (lf 9150485882748046737466) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944113) (lf 6125012669280108625942) (lf 7449944113) (lf 7449944113))) (node (node (lf 1155085) (lf 15703900167) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 954868679756480552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1035944476218802260) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 828755800662294560) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1008911876090232839) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 128656283631688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 8191102041038283653128) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3359035) (lf 936845485422542896) (lf 3359035) (lf 3359035))) (node (node (lf 102815008792731) (lf 94568469299228) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 1117009263874179124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 828755799320117260) (lf 15772442787) (lf 15772442787)) (lf 3391859))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 9150566931048665137180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476249747592) (lf 9150620990736868098106) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121147495) (lf 8560199059796312801302) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980775231620) (lf 112162400985142) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 136353133035560) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107586627) (lf 9150566961834990714964) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 29139004465157) (lf 1008916276754251848) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 1035951071141085280) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1044943972181000254) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 900814493943660572) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620096901280) (lf 8264979114614571089974) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 128108608643239) (lf 1044912086343942156) (lf 128108608643239) (lf 128108608643239)) (lf 100064618266635))) (node (node (node (lf 1155205) (lf 116559776407636) (lf 1155205) (lf 1155205)) (node (lf 29139809902627) (lf 15704883240) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634058124478159274122) (lf 8486457142587358347328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181671612) (lf 7453223280784909303834) (lf 17181671612) (lf 17181671612))) (node (node (lf 1302667) (lf 1116992771199516683) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 119858310889524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832804051) (lf 5460866824533992112136) (lf 14832804051) (lf 14832804051)) (node (lf 3211553) (lf 8560081975002093977638) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 136353133035531) (lf 12282159251) (lf 12282159251)) (node (lf 101167352037526) (lf 112162668757044) (lf 101167352037526) (lf 101167352037526)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 1071971067906162768) (lf 3391829) (lf 3391829))) (node (node (lf 103914386137229) (lf 1035913683047710748) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295867587) (lf 954875283403079734) (lf 14295867587) (lf 14295867587)) (node (lf 66527500754985) (lf 6125039689778361270292) (lf 66527500754985) (lf 66527500754985)) (lf 837755301658050588))) (node (node (node (lf 9740205138888510980100) (lf 102263909990452) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 112162400288808) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 101165405241370) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 954865387127341114) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 1044926379995103270) (lf 3195179) (lf 3195179))) (node (node (lf 12416360585) (lf 1035947767908483083) (lf 12416360585) (lf 12416360585)) (node (lf 846779546229620890) (lf 954873077803057204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564942032) (lf 7305604284502109274124) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342687)) (node (node (lf 4228112407) (lf 7822257242551085383708) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1053965470321606710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 792714904183635988) (lf 130857656139946) (lf 130857656139946)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 109960223064104) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225552) (lf 954875281658249244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12101532535098593321030) (lf 128656552181818) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 663601) (lf 693636811892932630) (lf 663601) (lf 663601))) (node (node (lf 1206980094371930122) (lf 136348502523956) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1400875) (lf 128655745876008) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1035947774753685594) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293453) (lf 909828290536620064) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 1035933476740448320) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 123158993928288) (lf 105564995944592) (lf 105564995944592)) (node (lf 999919527894007962) (lf 7305703361494888349704) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522875) (lf 12348751934) (lf 3522875) (lf 3522875))) (node (node (lf 120409073885339) (lf 864776894657396764) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 1117012562409111604) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908901) (lf 7674638245168773726220) (lf 1908901) (lf 1908901)) (lf 3375481))) (node (node (node (lf 872488965) (lf 100067101990966) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 9150620974244193681436) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 8043681241621995257920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1693419988264484952) (lf 1044917583902081046) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 981884780365135883) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 128657088217128) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 1053968770869805140) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 7674737337554715590692) (lf 3326231) (lf 3326231))) (node (node (lf 10182981059645083369476) (lf 1035937874786959432) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 169328347742228) (lf 136355146727544) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913153249393756454942) (lf 8560289124092278980616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260743) (lf 127550328864830) (lf 3260743) (lf 3260743))) (node (node (lf 1279039888305586188) (lf 1008900885000749084) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 8559964871516177481748) (lf 131407143526599) (lf 131407143526599)) (lf 85764591550471))) (node (node (node (lf 1105927) (lf 123156846174304) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 105557411659816) (lf 11611185285) (lf 11611185285)) (node (lf 13758980237) (lf 8486484164185122619456) (lf 13758980237) (lf 13758980237)) (node (lf 2097374) (lf 7674593216869081333786) (lf 2097374) (lf 2097374))) (node (node (lf 1433735) (lf 864793392365174842) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 136350985551924) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967005383) (lf 630578720528236552) (lf 14967005383) (lf 14967005383)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 1499287) (lf 1008922871206674439) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 1035930175722176564) (lf 16711622839) (lf 16711622839)) (node (lf 53332287299617) (lf 8781316788803793485836) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 8117414157133615939732) (lf 7084369465202851627036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1679561) (lf 128656552149046) (lf 1679561) (lf 1679561)) (node (lf 7047028777) (lf 7305631310497920057364) (lf 7047028777) (lf 7047028777)) (lf 864776899690758172))) (node (node (node (lf 9731907717) (lf 109960223064116) (lf 9731907717) (lf 9731907717)) (node (lf 1035923583015338118) (lf 1035927976698888232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 84668301426714) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1116994970222805003) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1116994973712973882) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260721) (lf 1044936280029069354) (lf 3260721) (lf 3260721))) (node (node (lf 101165808402580) (lf 1117012563684425818) (lf 101165808402580) (lf 101165808402580)) (node (lf 12685107357) (lf 128656282812468) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214430625952) (lf 6051252709085342334988) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3473761)) (node (node (lf 10805829783) (lf 1053944577855537180) (lf 10805829783) (lf 10805829783)) (node (lf 13893181639) (lf 7379562422871689527354) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 1044936278552674324) (lf 1957999) (lf 1957999)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 155653) (lf 11543863336) (lf 155653) (lf 155653)) (node (lf 999887088878043286) (lf 8265006121918684200988) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1646665) (lf 8486367067296275890234) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8560181044298291658772) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 221195) (lf 116557561364532) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 112162668757032) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 8486511190180933402696) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 1044919782925336602) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 112163071459339) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 128655746760768) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350219) (lf 7674584199774221926408) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473717) (lf 101166881636400) (lf 3473717) (lf 3473717))) (node (node (lf 50029859676187) (lf 1117015860944044043) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 126457528238132) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925347) (lf 7305631306099873546252) (lf 1925347) (lf 1925347)) (lf 3457383))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 8265096193911231774748) (lf 12953329821) (lf 12953329821)) (node (lf 128107132035271) (lf 1053958873520177210) (lf 128107132035271) (lf 128107132035271)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 864791188308672523) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 128656282812456) (lf 102816082665643) (lf 102816082665643)) (node (lf 8265082710607389065360) (lf 1117015866581385312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260687) (lf 8560181050895361425440) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 112163608911944) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1035944474071318612) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 1044936277747367944) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1008892084880736284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557105825) (lf 1117019159478976564) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273252903) (lf 7453376395475658784780) (lf 57731273252903) (lf 57731273252903)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 109962706608200) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 105564659515432) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 954875284074168384) (lf 129207314784459) (lf 129207314784459)) (node (lf 17181909224) (lf 720660606935629850) (lf 17181909224) (lf 17181909224))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 128657893621800) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 8560289139485441769508) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 116561923440651) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 954863182198259764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843423) (lf 6124985642184786214924) (lf 1843423) (lf 1843423)) (node (lf 3195211) (lf 8560289158177139441734) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186389) (lf 837755296490618908) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 918844287360761910) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 6493947549655459119124) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 94568470110236))) (node (node (node (lf 1122439) (lf 136350985551883) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 123151745187880) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 17249018081) (lf 7453250302382673575962) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 954865384644313146) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 981884785868357686) (lf 7449485359) (lf 7449485359)) (node (lf 14899888278) (lf 5682272789415183171592) (lf 14899888278) (lf 14899888278)) (node (lf 3227943) (lf 91265371193382) (lf 3227943) (lf 3227943))) (node (node (lf 10805764245) (lf 1035944469373550603) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629418) (lf 954868679756480564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401054597152) (lf 5903651734897633214476) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987)) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 2214846491) (lf 2214846491)) (node (lf 1679493) (lf 1053958873251741750) (lf 1679493) (lf 1679493)) (node (lf 16712016073) (lf 6494001592850987663380) (lf 16712016073) (lf 16712016073)) (lf 954848892238331932)))) (node (node (node (node (lf 286731) (lf 100059182333963) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 918844285615931420) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745223) (lf 8043681238323460374586) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 1044916484390453268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 123154631229492) (lf 1269899) (lf 1269899)) (node (lf 57727112241161) (lf 1116994970222805032) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1117021363871088712) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 954868683447631936) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681310224) (lf 981894681473007688) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 7305658325498614562824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408183) (lf 891809489148756016) (lf 3408183) (lf 3408183))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1008922871206674484) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 7305658327697637818380) (lf 15504007363) (lf 15504007363)) (lf 3457393))) (node (node (node (lf 1335435) (lf 123154631229480) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 8265123215508996046876) (lf 12953329809) (lf 12953329809)) (node (lf 14027399305) (lf 8486511182484352008250) (lf 14027399305) (lf 14027399305)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 900819990360948790) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 123158993305640) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229187940496) (lf 8265123246295321624660) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195157) (lf 747687704002871332) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 981894678989979720) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1035947772606201946) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 7674737322161552801800) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 127555697705048) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236557) (lf 94568469397532) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 918836590779252790) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118569510) (lf 8560181039900245147660) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479))) (node (node (node (lf 1122437) (lf 13691617419) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 119858310889512) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 1117004870659801152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105565) (lf 8560009910810986151962) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 128655074705419) (lf 1302673) (lf 1302673)) (node (lf 103915728511141) (lf 109962706092084) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522515988) (lf 9150621011627589025888) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3490077) (lf 7305703377987562766374) (lf 3490077) (lf 3490077))) (node (node (lf 1252030384766599174) (lf 126457528238091) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101167352135846) (lf 1116992771199516724) (lf 101167352135846) (lf 101167352135846)) (node (lf 14967070879) (lf 666609714825691148) (lf 14967070879) (lf 14967070879)) (node (lf 3260753) (lf 1044946171204403274) (lf 3260753) (lf 3260753))) (node (node (lf 88521223348365) (lf 954848888547082268) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 8486403093894271664182) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 693635712381304852) (lf 8121032807) (lf 8121032807)) (lf 819740903148535836))) (node (node (node (lf 1122313) (lf 100064886702132) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 837769590141796392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 1035940077903855688) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 101165405028378) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1116992774689718326) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 5903651732698609958920) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424553) (lf 936839987864404006) (lf 3424553) (lf 3424553))) (node (node (lf 12416458903) (lf 1117009264881107028) (lf 12416458903) (lf 12416458903)) (node (lf 103366643826858) (lf 128655745876020) (lf 103366643826858) (lf 103366643826858)) (node (lf 141302345490593) (lf 6493947545257412608012) (lf 141302345490593) (lf 141302345490593)) (lf 3211615)) (node (node (lf 2080595991) (lf 7084387479601361141788) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 1053962171786674230) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 765693306419363860) (lf 131407411765419) (lf 131407411765419)) (lf 1008892084880637959)))) (node (node (node (node (lf 548899) (lf 105562176487464) (lf 548899) (lf 548899)) (node (lf 10625612834976808796176) (lf 8486403079600620503068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852041) (lf 954875283671515194) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449747505) (lf 6272586621870053474326) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887580933094851559428) (lf 15704580148) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727649128457) (lf 981890277923356712) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 128657089200212) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 1117002670294368328) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867162) (lf 6494019600652427411464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391803) (lf 8560226095687728234544) (lf 3391803) (lf 3391803))) (node (node (lf 120407194837147) (lf 85765396955164) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 1008926169741606964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1908963) (lf 7453250294686092181516) (lf 1908963) (lf 1908963)) (lf 3424627))) (node (node (node (lf 1597603) (lf 11543150603) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1117021362931564602) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 936831191771381782) (lf 8121147447) (lf 8121147447))) (node (node (lf 139275) (lf 954863182198259719) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 981901273039798312) (lf 129205167022243) (lf 129205167022243)) (node (lf 1745107) (lf 8486511196778003169364) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 792723700276658212) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 1008916274136809483) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 128657894244448) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034767) (lf 936823495189987336) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 1044946171204288574) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305635348) (lf 112161730035740) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620096835744) (lf 9150422830154240180278) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131407277777095) (lf 5682272796012252938260) (lf 131407277777095) (lf 131407277777095)) (lf 102263909990407))) (node (node (node (lf 11074183301) (lf 119858310889483) (lf 11074183301) (lf 11074183301)) (node (lf 10773132748219717271556) (lf 136350985551912) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027432139) (lf 1053958873922830400) (lf 14027432139) (lf 14027432139)) (node (lf 17248936159) (lf 6494001596149522546714) (lf 17248936159) (lf 17248936159))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 123156845822004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916693) (lf 5682227753418909384712) (lf 14295916693) (lf 14295916693)) (node (lf 3244321) (lf 101166210334758) (lf 3244321) (lf 3244321))) (node (node (lf 1237139) (lf 136353133191288) (lf 1237139) (lf 1237139)) (node (lf 100617260679318) (lf 954865381221548084) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332690018385) (lf 666609716570521612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424597) (lf 8781695128555888640080) (lf 3424597) (lf 3424597))) (node (node (lf 121506572181645) (lf 128653329858588) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679555) (lf 981896881167351862) (lf 1679555) (lf 1679555)) (node (lf 57731273269289) (lf 6272613642368306118676) (lf 57731273269289) (lf 57731273269289)) (lf 837755296490422283))) (node (node (node (lf 79791760605864921497911300) (lf 105562176487476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 954863182198259752) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 8265096218100487585864) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 999900282681540634) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 128655343173643) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 981886984891613242) (lf 11879702695) (lf 11879702695)) (node (lf 1549291054346960968) (lf 7453178234893030866952) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331))) (node (node (lf 12416458889) (lf 128657490919435) (lf 12416458889) (lf 12416458889)) (node (lf 102816283967642) (lf 981894675969933364) (lf 102816283967642) (lf 102816283967642)) (node (lf 1013431976714698912) (lf 7453178237092054122508) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375457)) (node (node (lf 6375596055) (lf 8043618171436002656284) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 9150593966940080570422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857655943338) (lf 8560081965106489327636) (lf 130857655943338) (lf 130857655943338)) (lf 1035913685531148316)))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209168) (lf 1008918477186793500) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12101532535098593320968) (lf 1117004870257147962) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7047094321) (lf 8559982887014198624278) (lf 7047094321) (lf 7047094321))) (node (node (lf 1206980094170578948) (lf 136347495333899) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10994520702000933650442) (lf 112163608395816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223377) (lf 128657491853402) (lf 6510223377) (lf 6510223377)) (node (lf 3326221) (lf 101165807894560) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 128655745875979) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 15705145516) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 792708307113869320) (lf 15101305051) (lf 15101305051)) (node (lf 3162431) (lf 127555697705022) (lf 3162431) (lf 3162431))) (node (node (lf 120409073868947) (lf 900805692213231644) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1035951066443415604) (lf 175926223028256) (lf 175926223028256)) (node (lf 15571108004) (lf 101164465504268) (lf 15571108004) (lf 15571108004)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 102266124582923) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 1117021360918298652) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 8265042170506912530496) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161192) (lf 6051252716781923729434) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 253963) (lf 981884783653765174) (lf 253963) (lf 253963)) (node (lf 8633913990596238000266) (lf 1117009263874179112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1794259) (lf 9150621005030519259220) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 891802892078989348) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 128656283328584) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 837769590141796404) (lf 1499191) (lf 1499191)) (node (lf 1576312652513787934) (lf 5534689831825006821388) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293511) (lf 8560199086184591867974) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 1035922482765021212) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630403) (lf 8043645207327418089526) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 5903651739295679725588) (lf 131407143526567) (lf 131407143526567)) (lf 85770966990876))) (node (node (node (lf 73735) (lf 126455380754443) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 109955995041832) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 1053962172457762880) (lf 121509793849485) (lf 121509793849485)) (node (lf 1949918) (lf 747682206444732442) (lf 1949918) (lf 1949918))) (node (node (lf 1695879) (lf 900822189384204346) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 864791195556511798) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 5682263782215928414216) (lf 14967005335) (lf 14967005335)) (node (lf 3227941) (lf 101166210547750) (lf 3227941) (lf 3227941))) (node (node (lf 100615985488019) (lf 1008922873824018516) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 128655343173684) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 5682272791614206427148) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227993)) (node (node (lf 8117414157133615939724) (lf 7379517370382741323804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1745097) (lf 1117004869988712502) (lf 1745097) (lf 1745097)) (node (lf 66527500509225) (lf 7674566191972782178324) (lf 66527500509225) (lf 66527500509225)) (lf 900805696441352220))) (node (node (node (lf 13490069641) (lf 13690634251) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 128655074705448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 8265123239698251857992) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 7453376403172240179226) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 900825490133680192) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 828750301493461000) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309873) (lf 8560181056392919564330) (lf 3309873) (lf 3309873))) (node (node (lf 101165137297544) (lf 1035951068658057312) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559213) (lf 1117002666804314164) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 6125039685380314759180) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 14966595743) (lf 9150422815860589019164) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 918839889582620730) (lf 15503794375) (lf 15503794375)) (node (lf 7449927727) (lf 936830091722735636) (lf 7449927727) (lf 7449927727)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 286725) (lf 3489988619) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8486367050803601473564) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 9150449853951027707962) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 936830092259754004) (lf 16040943823) (lf 16040943823))) (node (node (lf 352267) (lf 119855827861556) (lf 352267) (lf 352267)) (node (lf 57727112241189) (lf 954865381221548072) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 1053965471529566280) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 6125057710773940551712) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 954868679756480519) (lf 11879456905) (lf 11879456905)) (node (lf 35737416572945) (lf 1116998272247857216) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610379350171) (lf 738665111585325064) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 1044936280431722544) (lf 3506485) (lf 3506485))) (node (node (lf 50029725442067) (lf 1117015862219309152) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 15705145396) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859779) (lf 720652912099065868) (lf 1859779) (lf 1859779)) (lf 3285391))) (node (node (node (lf 1335431) (lf 116553870016523) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 8486457122796149047324) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614601) (lf 9150539925943575281722) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 8560081966206000955414) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 864791193341919286) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 1117002666804314152) (lf 129204361732267) (lf 129204361732267)) (node (lf 941365585509941392) (lf 128658297159782) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 954873077803057159) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 128657088938068) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 891787497708175368) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 1044946176573243466) (lf 3375425) (lf 3375425))) (node (node (lf 8043618172539877081226) (lf 1035913683047612444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 136355146301492) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 7674737324360576057356) (lf 61029808136231) (lf 61029808136231)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 109962706092043) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 109962706092072) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 981896881838440512) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181909176) (lf 7305631313796454940698) (lf 17181909176) (lf 17181909176))) (node (node (lf 81605370723245044590002182) (lf 1035927976698888203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 136355146301480) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 9150621008329054142554) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 119860458741850) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 981884780365135924) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 8781695123058330501190) (lf 3178833) (lf 3178833))) (node (node (lf 121506572230805) (lf 864776894657495068) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 7822320307239519846454) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 828747003763834900) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 85770967089180))) (node (node (node (lf 1237127) (lf 136350985707640) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 126450682724392) (lf 56628540137507) (lf 56628540137507)) (node (lf 990906280989769868) (lf 9150620994035402981440) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17249018049) (lf 8560054946807259938842) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 954865381221548043) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1008906383632629814) (lf 3154468903) (lf 3154468903)) (node (lf 14094483606) (lf 7305586267904576503816) (lf 14094483606) (lf 14094483606)) (node (lf 3260711) (lf 7674737338654227218470) (lf 3260711) (lf 3260711))) (node (node (lf 10134659209) (lf 128657088217099) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 981890277923356724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 6051225687487578062860) (lf 123710025212113) (lf 123710025212113)) (lf 3490139)) (node (node (lf 2214846487) (lf 8486322014807327686684) (lf 2214846487) (lf 2214846487)) (node (lf 1745029) (lf 9150539923744552026166) (lf 1745029) (lf 1745029)) (node (lf 136355080093896) (lf 828753600833699860) (lf 136355080093896) (lf 136355080093896)) (lf 981870489734168604)))) (node (node (node (node (lf 548875) (lf 100064886702120) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 7822320292945868685340) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964745) (lf 8265042167208377647162) (lf 48933166964745) (lf 48933166964745)) (node (lf 1076488969238724782) (lf 5903651740395191353366) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1400971) (lf 126450682724363) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 900825483422728232) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 981901280690258004) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 747685504979615776) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 981890280943468608) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 1008916279237279816) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 7674593206973476683784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 8560181059691454447664) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 136355146301451) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 1035944469373550644) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 7674593209172499939340) (lf 15504007331) (lf 15504007331)) (lf 3482023))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 8486484144393913319452) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 1053965470590042170) (lf 15638012041) (lf 15638012041)) (node (lf 1728691) (lf 891795195497594902) (lf 1728691) (lf 1728691))) (node (node (lf 7526974222789667537028) (lf 112162400952374) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 126457528238120) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 8486484175180238897236) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 8191102056431446442020) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465171) (lf 981894679258415176) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 128657491591258) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 891787498916200456) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 1044957171689521246) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 819749700650844188) (lf 15944730714125) (lf 15944730714125)) (node (lf 869298094524989600) (lf 7822257256844736544822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407277777123) (lf 936825694213242892) (lf 131407277777123) (lf 131407277777123)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 116559776374868) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 123156845821992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 8043735284817523802176) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105533) (lf 6125057707475405668378) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 128655075401782) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 13691617332) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 1117021365481701472) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845))) (node (node (lf 1252030385236402182) (lf 15705145355) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 101167352135830) (lf 864793387331960884) (lf 101167352135830) (lf 101167352135830)) (node (lf 1827023) (lf 7305577262904345001996) (lf 1827023) (lf 1827023)) (node (lf 3342673) (lf 999913472794493008) (lf 3342673) (lf 3342673))) (node (node (lf 103914654638221) (lf 981870486713958428) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758963907) (lf 1053952276181876790) (lf 13758963907) (lf 13758963907)) (node (lf 7047274537) (lf 8559982885914686996500) (lf 7047274537) (lf 7047274537)) (lf 819740897712504843))) (node (node (node (lf 40134926016521) (lf 102263641554996) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 128656552296520) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 900822191598796858) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 6125012661583527231496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 8560226090190170095654) (lf 3457321) (lf 3457321))) (node (node (lf 12416376969) (lf 1117009263874179083) (lf 12416376969) (lf 12416376969)) (node (lf 103366643826842) (lf 1116998268757737524) (lf 103366643826842) (lf 103366643826842)) (node (lf 123709890896033) (lf 828747003226963980) (lf 123709890896033) (lf 123709890896033)) (lf 3277151)) (node (node (lf 4228112411) (lf 7379535384781250838556) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 9150566945342316298294) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 8560054943508725055508) (lf 129207851638955) (lf 129207851638955)) (lf 1008892084880637963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1053952274437046300) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874249) (lf 981896881435787322) (lf 57729796874249) (lf 57729796874249)) (node (lf 860241) (lf 828747003898052630) (lf 860241) (lf 860241))) (node (node (lf 9887580933094851559428) (lf 15703900171) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10920940892388331929636) (lf 1008911876090232872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6510223439) (lf 1117009269511618644) (lf 6510223439) (lf 6510223439)) (node (lf 3244301) (lf 101165807681568) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1008911878976176192) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 116561924161620) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253801626) (lf 828755799051681800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440955) (lf 999895880608448560) (lf 3440955) (lf 3440955))) (node (node (lf 102814874558611) (lf 819740897712603164) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1035947767908483124) (lf 1581121) (lf 1581121)) (node (lf 15638225061) (lf 765688908372852748) (lf 15638225061) (lf 15638225061)) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 11543863348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1053965468576776220) (lf 2617548835) (lf 2617548835)) (node (lf 1486230763019452426) (lf 918844288031850560) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986798647) (lf 8560226081394077073430) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 1008922871206674472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 1053965472334872660) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 101166076330020) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 1008916277022687304) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856916) (lf 1117015864433901664) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913153249393756454942) (lf 8560226073697495678984) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 114355115524158) (lf 3211591) (lf 3211591))) (node (node (lf 1279039888305635340) (lf 954857689472204828) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027619828400288) (lf 7379562420672666271798) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (lf 116557561364487))) (node (node (node (lf 1220741) (lf 119858311290970) (lf 1220741) (lf 1220741)) (node (lf 1315073083908046852) (lf 100059182432296) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 121510062301387) (lf 9150539929242110165056) (lf 121510062301387) (lf 121510062301387)) (node (lf 17181819102) (lf 828753601236353050) (lf 17181819102) (lf 17181819102))) (node (node (lf 1695883) (lf 864793392096739386) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 126455380754484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832803989) (lf 5903588682303826657288) (lf 14832803989) (lf 14832803989)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 981901276059746388) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 981886979388424244) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018337) (lf 8191020978444014092300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 1044957166320730200) (lf 3490133) (lf 3490133))) (node (node (lf 6936696433977169445004) (lf 1116978477548339228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1745091) (lf 1008918478931623990) (lf 1745091) (lf 1745091)) (node (lf 8121032777) (lf 828750302298767380) (lf 8121032777) (lf 8121032777)) (lf 837755301926486044))) (node (node (node (lf 9740205152082650513412) (lf 105557411659787) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875364007) (lf 981884780365135912) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 8486457146985404858440) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 1044936278955327514) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 128655343837242) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1008908582655885370) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956297288) (lf 693629115311538184) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3309867) (lf 792726998811541546) (lf 3309867) (lf 3309867))) (node (node (lf 828750302433935496) (lf 1117012563415990362) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559227) (lf 1008916274136809524) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 693631314334793740) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408225)) (node (node (lf 6375858207) (lf 8264979100320919928860) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 9150620988537844842550) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207784521898) (lf 101165002375188) (lf 129207784521898) (lf 129207784521898)) (lf 128653329661963)))) (node (node (node (node (lf 1335429) (lf 13690535943) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 128656551936028) (lf 10805829789) (lf 10805829789)) (node (lf 14027399367) (lf 8043735281518988918842) (lf 14027399367) (lf 14027399367)) (node (lf 1657385142991847472) (lf 828753600967917590) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 95117487743109) (lf 136348770959412) (lf 95117487743109) (lf 95117487743109)) (node (lf 1342097980609806346) (lf 954873077803057192) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396644407632502259728) (lf 1117012568046501978) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162383) (lf 999900283084193824) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 136353133461624) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 891813890416492552) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 936857586492899398) (lf 3244351) (lf 3244351))) (node (node (lf 6862900449933387776138) (lf 112160655343644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 128657893621812) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 101164465717260) (lf 1892455) (lf 1892455)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 102266125246522) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 11543150632) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 8486403099391829803072) (lf 129206509478091) (lf 129206509478091)) (node (lf 206716307161176) (lf 6125039693076896153626) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385035) (lf 1008906381149601846) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 1008926169741606952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728707) (lf 1117021364676395092) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 936838888352776228) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 1117002667811340360) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102422429726) (lf 5682263784414951669772) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342663) (lf 936857580050448454) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 128654404452380) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 127008828350631) (lf 6051225691885624573972) (lf 127008828350631) (lf 127008828350631)) (lf 85764591550475))) (node (node (node (lf 188423) (lf 15704883211) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 13690634280) (lf 1368103) (lf 1368103)) (node (lf 14832771277) (lf 9150566950839874437184) (lf 14832771277) (lf 14832771277)) (node (lf 2105593) (lf 8560036932408750424090) (lf 2105593) (lf 2105593))) (node (node (lf 1433759) (lf 112162669387834) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 900819992575541302) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 5903624711100845686792) (lf 14161600663) (lf 14161600663)) (node (lf 3309861) (lf 999900283486847014) (lf 3309861) (lf 3309861))) (node (node (lf 10671546515) (lf 1008922871206674443) (lf 10671546515) (lf 10671546515)) (node (lf 136352328261814) (lf 1116994970222805044) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315872) (lf 5903633720499123699724) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277145)) (node (node (lf 8117414155484147122316) (lf 918834390011133980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646725) (lf 8043735279319965663286) (lf 1646725) (lf 1646725)) (node (lf 16712016103) (lf 720657310145576980) (lf 16712016103) (lf 16712016103)) (lf 900805696709787676))) (node (node (node (lf 900799099506311300) (lf 13691346996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 1116992771199516712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 8486484168583169130568) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 8560181047596826542106) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 900825483422728199) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 954868685662224448) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 7305631303900850290696) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 8560199070791429079082) (lf 3375413) (lf 3375413))) (node (node (lf 101165808402568) (lf 1035951066443415563) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953559197) (lf 116561923440692) (lf 12953559197) (lf 12953559197)) (node (lf 6913024067) (lf 6272613637970259607564) (lf 6913024067) (lf 6913024067)) (lf 3514795)) (node (node (lf 10671579287) (lf 7379562406379015110684) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 7822284280641524072506) (lf 15503777987) (lf 15503777987)) (node (lf 1648378493358686254) (lf 81369766543380) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p35619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d6087908389060392370c6e101311ad617b83188d470174063805d0d461e6435a9083029142ce1cc8214a163021c81e4739818e1a8c3cc8739210d42be39a8686a15b01740448679211142ae3998731073d42a682e821aa14f0eec21d4ff985ce3fe2852c10f2141428e39b87458f561d12850c08f05e60392227c091089d1a7e02e80c70d3e1ea43438075000e3fea84fc0c70d3e1a8c3d487990d0e1ce4039800907e1114e0488452a13b01a417a80e4a13701e484cd0430435424e0f780852125425e068909581c60c5a374c33f0dd1424e08c9091867e40f2817c0c70d461e6439c902ea11f00ec04c508d81a20c62840c0f308e64202844c46b00ba0eec844508b80ba422620583f2a10b4214063508780ba102c1fb50858d46410403a46a98d52031a0a5c05d0295420e19e8278a1030a54208867380ba19ca83fc69f018d3fee7fd826c8f271eb43c98628a0fb0174142803f00e141ee078828905c21ba283cc1e3019a037c1c99003872e0c62374c05d20561dc4374826b0022001c801502b80ba1a3c35c902aa0ef01740a747218f0e1c82804c0c72012086a83ac0cd01be0c62360d0250d811bde3b886f6a027023c8095073847e0b5a39fc7250e7d1b8637080c6a0e30144164906f847e0972350c6a1018d15c6063849f0ae21a7a836d053073d41ae0808312a0d3410c10a506780ba03a404a807320cb410434b50638232052214ec36305391e36034878ca0c3021c14e505f852e1bbc3d14495892a157238ac7ad0e29417681286d4a0a30404828505b82160c6282cc74f0e4a1a7234dc6f70ee21a6a82bc2f5063140de0458101059e40da82ac2310af5414e3cf872aa0a30b3c18b504f85ea09e2826c7050ddf1e3c37746818d021d5a3c6c2f50f19412e256855e8ec71eb43b150498c6a18f41a0828b07353f86184839a8e273f84389479f8f421e7a353c6a7018d1d4e3d68752a08f0c8419b468587361a14389504586420cd2807c48501c919ee07e867a8de7031c80786f28de31ea437846e58f321b92821c6d520831e64345503980c20a2481c503f80be052a81ec05f02a11ebe3d78712a0773f9431e5039807a01c234ac7ab0d2940de02880aca0631eac379502180c240c2370c69f0f521a4a33dc08b008e02b233cc73f018e19ec354466d8dc21ba433686790d0e1cf481050358d46031a339c0c70d3e1a8c33686730d0e1ce4810d02100e940ce3cc8738a06308ec136502f8b4e40b61dd83f8a05701c40028148a053012c7c95027812211fc0725023a046031a812c7990d69408e35a87990d45054606386a30ce61ad40a846fd8cf21bf2810c00907e5407e3d486b0a00f017c803501d80be00fc078901b80e23fde0638ff70d0d1b0e3c386c2a0331cd43684fff9ffe1b8280bc1ed029140563d486e08d7f1eac35f5013847e0afa39ac7a90e69404606386a30ce61ce41f8500f8f561a82806c6d1042d402e06390099fee1b420d1c08d0345401e08c9005818e1a8c33986b502951ade35b87870dcd400e0a4807120031ac47ffc7a90d0d1ab63d586ac9ffb19e43744ffb8dd2031c33c86a6834f02340d34ff9847609aa0d3c123034d3fde3d4869e8f1b08f413c467f8cfe1e327fac021006a09727bec04d1ef93fce04681a69fe30fac2734fb786ae056c194834e8e2313cc24c85d71f6d1a0e34187109fa73f4c3894fef848e092431840a386fe14bc05145e38bc619127f6c7570c7e1a0634087a49fd708b407245d18c66174431d4fe9831206d27f3c533093215727e3cfc70e253f963ce87018f5a1c0233ec79f0cfa1cac1cd4fe38efa1a04397839c8e4f090c01b46858d0a1c9a7f0c6850e4e0e727efc39d06863f76393870b8f5e1c2a7edc55d0ea61eb43bb4fd984220e727ebc4b51fab14b40a084d88e071c0c1ce867d0e553f4e3d786fe9fa30c7c13283408f2b1e5431447558f421d523b0c7610f5e1b1a7e7c1270c613f363b3877f0e313f2e3d787609f931d847e3c7af0f353f1633e870f06853f0e1b78371065a0ae27e0c6cb1f7f1e843814fbd849a0bec15c40a38452028c0ee4fbb86fe194a7dcc2f905713ede31d8fb58aba12b63cf87a10ef1128e25180d109593ece00e803307d13ec6120823f06e53ebe11f82c7056d15be1e2856e9f5b024424383c508a53eae7d58d35081234ba7d5cd331a6e10346964fa986f20dca38ec7a90e393e9e3318fa586fa194a699c413080e34ca000c009000a0004236840707e2052c7d1c73b1f431e1c35b4f9f88063e762d886309f37035c06e80368487090412186309f3318ac272464b8cce192a3b5c7a90ed53e5e06580d904653e565838379180d3e4e032843100fd3e462b58f8f890612aa7c6c3191f17037c1194f8980ca041c03f4f8780ca10bc03f4f8582163e0e1d383189f03127c39a85718f521d1a2b7c091090e112a2b4c5710ade194a2b3c5690ace194a7bcc091077e3de27bfc48100d6107c1de84029efb0194084842d00fd3dee0328481084e100a7bcc45508fe112a7bbc52f1eeb0e043294f738a5e194a7b8c2fb05753dbe12282b69edb149c3294f6b824204a40ed4f69825206827b3c62b0b8e170c17e82789ecb17742798640897718d431f44b9897212ec01b4f638c7e188c19a4f61864a0e141b24f5f848a0be41404f5d84ca0a5a7adc4991949) (ReplayFast.packedGroup 6 0x223c3f9852f129946364b9917912c9223e8c480850112196c299888f0d8e3f2c28089730a422532447c085010606e4447813512ca14ac4a65189a31a23c48c487f3010a021c42e8fa7111e2464190917d06d21ebc363518d8ca60de442e518b855a17ca8c4c653070221728c3c36911e14616156836ca30723c4447918186420da28bfc23f057145f6042808322f708440db51798962140a8bbc0610e7a40cc7fe9035001a09b28bac08b01fe03928b9c33122e3007412e40a38a5e028c1bf80e5011607728b7c5210a3145b688c8214a2d7014c0575127821a449a8b4c6950e6d459e1dd841122cb0fcc841d0af00e93e8e0fe810d21051eae02f87ab1f460522349c04100be03ac8b28797203e1a4a8b2c1b1012d458e2c585f0a2c30b8c1cc86a7076e0e428afd0af00e5457602380ae8a9315248adc4bd0a2545660ff8123033d15e62868f688aeb15e43268574a2af041c7c3c04d1f0d455625a8242a2a707cc19f8148a2a312f428e85410a25453e08e81f9037a067a8a6c10f062d435e2c990d6a2970cfc1ca51498a5a194a8a3c6650ca545162a28572878f0f241e386308543021c174836305413ffe7ff826ca2870cfc83186b704d545061e183e8874b07448a083ad074a194a8a0c1cf0ad20c6418d80e3015612a289fc481080544f625884fca27708dc83e8fff04d544e60878318a26f1084201513588de1cca899c3a10ca544c633085450cb544be7ee839aa25b06bc04b512b8bee1fe2833c47920cd41fe83f86b2a2530bdc18b46f380ce1bca847d08f00e5449e2b58232a24b198c32c51238a56194a890c36303de063286ac23921a9447e2c585f6a23b156c24f511b842e446604b86950da541a601d81ad20d1445e2c285f6a22b1abc34b5113882a156c03c9043042d444601d8070a21f0c841b24f9382123e4a886c52b09b1442e343901f21d9442619a87010e520e6a883c55b042d441681f86b704e119d67d08674a2071204252508b81fe422a880c20702f143fe2cc8630a1fb0ef41f450fb8e661aa4343873f00ea43e600483f0a0bb417481f500d8e66403287bcfb104b943d60d481448d8340fc360818ea14f429c35550f3804e0972856d0ad00f143c624790ef877a100a876c1ed023240fa875c48f01c9435686a829ea1d31d1c24f50e7824218c2872c697208201c2871c10308c202c2870c6950131437e293823287870f0c86ec3c10c61432e0389001202d42e632f8646a16f19842a28656a15b1a1c853d01f207d426e38586fea12708dc12b508f8d121a5404b508b8ad212aa840d025029141fe818829ea0f71b9c7d090168d4701a4351506783e2401a816c05d21351b8604186e09ff701847fd4f9f80d63e7a80ec08921013eae23990ac8cdb018c3364f8d83ce407214ec087053934ce04490a68a7f11f429f47ad85da424a3d5c47520591ea604190668f43172c7d5479982163e323cbc1e721951e5603590b88f1f01ac85b414b83ce052a3c4c1e720f51e1e236908a8f0b020c8474783882a34ca03ac05d00e901c602e807080ef017403b407380ba01ca03cc05d00f10636042818c84d7018413540998106026204ec08301390a7e043829e831f02140c74191810a06421fac06307e90fce03183f2886f022421b43f180c60fc21fcc06307f10fde03183f684e30184138426d80c209b2137c06104dd053602f814c829f017c0a7414980be052221cc0890871025e04180968137020c04d443b811210ea3bfc7a10f291df63d087828e1f1e8438746ed8f421bb2364c7ad0d9119c63cc86708ebb1e643ae46af8f321aba399c7a920fd19ae3d4866a8e631ccc398471b8e661c6a384c7330e111b3e39986ce8ee71dfc3be47678efe1d9a3abc77f0ead1d0e3bf87428d9b1dfc36647718f1e1e123a0c78f0e811c9639287728e9f1c943a7476f8ee21e2236fc7710dbd1d7e3c3876e8db71e1c3af46d78f0e1b5a337c7ab0cdd19de3d586da8c531e5c31440178cee005a33ac675002d19c633880168cdf19bc00b466b8cd6005a834c0f100ba41a286dc36303de0ba41c84ff980c23fe280bc11900be405a827c069209d3ef60478fbc9f73023c7dc4faf811e3eba7c8c10d1f21112e048844a8167022c05940b1811602c213cc06904f11136048844c88a30244228428180d20a0213ec06904f909ee034827a84ff01a413f42bf811e0afa15bc08f056d0ae604782b88577023c15d4f6f811e3dba15ec08f0579100e0358402815f022c05740ad811602b203fc06500fd3da60468f68834302340d0419f811a067a0d2c08d03493e260258f88a05304248144f5f80d23d7a86cc6610ca541a68348070a137156c20a909aa1af164401b503988c2129a345c68b0f321be418641d981e640e20ebc1d90ca2075a86ac6dd0de9434e17180f707320c32868c66906fa3db2867c087219d418e0f78061067e418a358c11903da1a1c3d486b10295433e37a829ea19b0de41b84723a0560ede3b88722875f0edc32783ae8d7b1ea435e4095810603b402180948dbb1e6436e8256a19704540a450c985b2431e0808318a18b0d5c18c50c3811a080485a50c1823a00da85fc2f5062d1bce0fd80e48d4b0ff427340c7818e1a943c3876f0a6d0a8637982a09ee3023c7b850bd80ca012c03f50bb8d4a031a85cc42900fd42de087848101c9)) (q (ReplayFast.packedGroup 6 0x198c8fa4d17870a345a834c091011a12f428c4e938cc61f6a6c9c7e509de37e2459c09102ca00ac0b4887f003602340a284b50a3222cc43687cb030a198c43c48b3805621fc00d814502ce05940b4812d11c6051c6fc84f31165345e331891091670c84045808f116618d47ef8385071e0cdc37f87090e161e9c1a2863d1e360d8c6c98d171d260a348344f1b811602347218d6f19e203ac6c4c03b12ab01cc8328784916722b41ec88b290ff238c0a3808b011a36244aa887f0c9a193c78d4fdf8c6a0c9419b909b068525664ac84ef12e121fe43f837f044a0eca78dc1dd02ca077a43fcfd70116023c6fc8f1b07020b5c16c8fdf05fe094474d91f90ca60e6c29787290e02411443f48b9917213bc46151f9921a13bc48b4fdf81160234294822703b93c6e6fc8fd71e363f7c8fbc90d09de47d689889169fbf18d4192808b011a0e1467e8343040e1c340eb8701025a0cdc41b4f1b9fae22e42778e9fa262230a74dce4d09de24341c288b89c9b245c1c288c29bf3023c0468e731df20d8c78d4cfd8c6a0c941c28fde92ab36244aa864f070233f26c4c08b011a05b40b481d699fb191c43349558116023467e816502da25540ef4cfd811602340eb81dd02d22556326852f0c8e2552471c08b011a33f43eb88e302d205946c488fd0c8e193432781dc9b1333f43eb88e310e6228c18f812d1fae23a419b87090f4e12ec2778df891c733f43eb88e3070220fa471c08b011a077c29788e29af304d44394cfd9af233f43318d889bef022c0468d9e9b1335e467e8d8111fa022c0468d89046205944778df71b3d36261d9837d107d360633386469af335e447e835d1b02236a6bcc8a30c6a21cc18f816902de05b406a802d011a204c13c8d791b123a6c0d78ced1c7e0a141468e3d0b36393274dccdf066e3a6c6e94d899026022c66b8d7d050a0a346bd859b1b1135e64098873011635e40d581ad066e334c74d8d449af3204c439808b011a3a7c0d88d6919aa0a141468d670b3635e274fc08d1d3b337419b8dc11d371c2414687a70c793a666e481b11ae13a5e0d581ad1a99361e0d78d869bef13cc27788dd11d236761ec88e29b0300ac0b4816d11460354045802d011a204c13c83310cbe1964898865b0c8a23bc26e82110c6216bc47982651afa38fc0d78dd299fb33f485c88fc99fb236c4518091011a33f40c2851b897a152c28d4cfd8352034c0649131046523b67368d9d035e37da0c2c08b23ea1ed41c2818511d91ed66ce81ad1d2d06168fa81850f6a02440458081071644c447782111b023a6c0d784fb1bae3a7c0b384e119fa3a7474c80e909e60eec2399010a3eb02347218e6d04220e146fcd13111dd367e6fc8e73035e367a8f9c2f9048a09ea8f8c2f523d502c602980b0a3df056c25a84e509ce123489b51ed8496093431851eb847a09ea8ccd199070202ba8f4c3c1096a17841f4466b80c208dc3355137877a44da189c10b074e0c4a8f3c5a707ed479622684530a42460a8f1c08908ea1cca8f0c2951dc1477e17681f720690956142823704a9477608591db83fa03928ecc2f3062d475e24084a6a3ab0bcc16091d3847e0ada8e8c4b109fd473603391cca39f0eec239840f22bf457c1f851cd80d613a28e5c48f0cad472608680ff1aa5420e236840b20c3420c1fb469b812e1a6c83051c78b820a0204ec1af0139471620a87a8a38703a401d80969cbb01c403984151cd60a2472e512d8d661a5489651c181ea11ac80251bf84760a7a8decf791aa1073e0e78652a377045408c8d3ea373151427251b7824e3fca337c66f0d11401602f9004a36b016401b458d8b1a18c28d9c2df04720a7a8d8c47b0b420fca8d7c0e301a209ec00f807ea337121c8cd502383ce408c0a7431b820202c218ac31b019e0c528d6cfbf0e5546ae193836ca35314bc05581e0a34f14a42bb51a58cce194a8d1c11d033d46862f286449f5f0bec7d7519f8cce46761ae8646a3370f142015199820602c28cbc05308b60efc1f451938a3e12dc26c518782b613aa4c5c62b0b3a01641e083e8931312d426c497f8e2e3efc823497382b60d3a4b2c2ad1f5125362c285f0923314842228512918f1ddc2ae485d82b613923f9c589006d1ee63b2875509991de63bb87790ea61e7c26686210c7d15ce4a685730cc62464330897f118e1c64366917d0fe61ee404080850112020c42e8989015625944b98445222e35d415583d507ca066401b4965918e1c643b38085011245e41f0896491e316242c38036918f231c478854b12e523c62b988c70caa0214043919710ba26242c286310be60c741569186918f15cc32f898b0cc225fc0428089232625cc478896522f213bc3b2879f118d23c61f0894c918f464c4b991970ae6197c4c5864f0976231c8cc8631233623c432e836d0bd626228cdc085010e0da4311863ea3330214043831d064e461a8cbc5730cc225fc32f898b010a022425785030eca1d548ca84b512c9465627784caa327262425e85730c9a144c222894ca323066c8c1c4bd0a29223e2fd86568ae725342b987690e36223c4bf852710ba194c042808706f2460a8c7c3790ca54626829839c8ae715cc8c48972a31b04d40dc5189911e25fc2a1865a8ae7223c4bf9189010a022428085030a6612bc2718f7f0ae5462604280890a3a14948c6488fa312) (q (ReplayFast.packedGroup 6 0x324048808b0aa62134233895110a613bc479495187b212aa467c3250c6a233c4618852919f1f14402801b005a02342638df911e613bc42d8231119e097441b8189026a365c6e282831b7d23ce41b813511df0cdc38487a70c7d23563bc855e814720ec31a837f1ade372442d885309de18fc3ce8753044a022c04681dd03ae148c0968d1710ad008e06a802d04f21edc41d80d701a6008c04683a907420c4c46a87c50146213246ac1a9071a37e432988c38a5621323dbc091011e230c46a80d5005a09e41d383a906fa0244045808f011a445c32987b703ae0e343fc47b78f6e25446fc47b781ae03540698023011a028c476438d9afe1edc1b1838c91ab0df4451c08b011e0b5a409c83f11de06141ae887f114623543eb837d0c6a0354045808f005a023413c88130bb2367c3d186ef11e6094416b82ff074e0a5c3db838d067e33940d581af1abd23ce1be87b491df06141ae887f114620fc46a837d1bf223cc47786690a4a194a479c813025a23cc3ce870110e6375618f833691ab35bc46a88ef04a237540968873063e0ce438487a711e6204a6eac37d0116023c04681d7074e0b5a6e4c08b011a14b46e1c14103bd35be1bf808b011a35ba479c63509763d9431e84ef11ba174c47488f3096a1a926dec525131136de6e881ad1a850e36045808d071a1eda6c9cd9306cd232631a8633119136d63ce87012089368e3d38d9e9b271c5c3cf8d9e9aff023c6c98d7f035a06bc6ea4d7f9b26022c0478d47035635fa6cfc5d90c7935be294822b03b9345e25884cc91c70244046851f11c533966da8d3d035a36da491c4cd12370cdc488c7090eb1238e25b851891ab0dfc3da48bd803600b412e487f8122023c88b89908f6b022c04782d88cdf393c19f8e108a370cfc67282851c210e366cb833f1b6a383c0d88d5c830b21fc0c2866f071a146c6c087b50ffd20a6331865a8fa314cc27f47b5811602344148e6d02ca1ed228dc35d12221ffa1c6c66f030a21fc471802b028e0354064808b011e00b41c683250a3624443ff83310f961f441a1870d0e020cd412887c50feb0c6416a47d18c6e1fd432f86590cb6191426e85af8b5e18c228dd0b90ffe023428d897b031239b21c6c0d301921f4446a89110c8e1934332906904660e3445e491182da05a43db466f830a21fc471802b01a60354064802d011a146c4888d17031235bc89882331c9a248c32f86590cb6191432384dd09c205bc0b48e9f04f20cc431885af1b2e018448d88a710da08446de8ced1c8e103c337491b870a2064132891a9b2f022c0468e3f1b8206c46b4492391aa0e144914d6f8cc635ba68bc7d10ffe0e143ed8e93233924464bd88bd1a2e0e14323835d1221364e045808f011a35ac72081b11b85360e16b80d501920c626b8c47322cd06160c2864d1adf196432d84dd011e035c06a8091005600b488b860f066235962c1863092a314ac476c091011e445c4a8451b8122023428d48cf8122215c8a8885a9187445c46748298116023447647b7811602346b88828871b02343e888a7118606241088e44830b41a443f88e3030a1edc3f5838d1ac9256631a91f8871b41a445e89891ade44c44b889591b060e3474f4d838116023c1b18d97035e37b26b7c08b1ade35c411889591bfe06bc6d14d719d2e37640d78d829adf022c0468e7b1b9235c44ac81b1046239126b2c8e310fe1fac45e8635064a051c0458911070a33f41a18e9706ce22e638a870c8f6f06144c4887f11c61edc45c913101a603241198d64917322e46b791311d3535be0a38d6f0312022c0468dc91ae206c467e91f69adf18d41928091011e1f943ed84b1070a0d0c38687930afa44aa45cc635064a051c45c87db070a47e245cc1891d3e05b46fb47b78f6e19a411888b290533a6472247b7830a262443f88e301160234414816d1b261edc45c8d9e8f6f26240b68d9323f618d41928189028e3f141c6c08d02d605b44c48091011602041c6838f1bee13bc27987b70cc6196c2708cf11ce235bc6e38e6f007a03a403984731fed364e6c987f0905306144c4887f11c6359433188289acb1f4445c81891d3d20a61cb8989028e0354045802d011a390c0b782792402062474f882912c2223427881351a7e33747ef8dbd007603a4039838f213120a60c48e9f011a18d4192898921361edc44288290cb613842798e9d0cdf02440458081011e0234099812f240635946ba8d6919aa35ac6b9820f0cdd480e0488081011e02340d88e411c9233b471f8e4701d219be039823b077619ba74fc08b011a3a7c6e6509b89de3fb484d52018fe21f948ffc4b109de12ec8fec79d0ea6132a721d1fb1b260624045808d1c8635bc0d88dc6a3f702343f88961111a062409a8dc6a3f30d0c31f91f58d061e9a7e2c3671f8a1c5a84dc08b011a12c427784cd1d3f392c0d88d769bf300ac00d8144916715142bb4185a0d222cc6fc818506fa215a6fcce9f11c621fc6fc87d09d3f22cc43f88e3028e3a7c6fcc189005605a40b288e310fe059c00d802d0662051425a8df89e3712ac2334df981ae00bc0468df91e3633c42028419081e39dc7cf8e6e9d3f04b474f87db06fa1f1274fc3851fbe1f2a459c8b30ca506160b2816910fe22f40c287ea916741a44598e9e830b06144884e9f82ca05a443f8e9f213644c43f8509b830a) (ReplayFast.packedGroup 6 0xfc87287849e9f0bfc14490689e2f3c5c7a7520b83e61ba2904c52707d1481e03580651a3e348c2038d20a40b33cc1bc819ea4070e8489c520183ce086a8fdd03b1ba93af675e91f78a8a47328d4c6010cb144ae0cd911f864e0dba75ec97d22561e0c4c1895d09e2019475e840500d639ec3d091a90c813af68958783130625742788ebd080a0374065840b0822447c06e80cb00d2166c2558eed105720ac75f4ebda2563af44be84930f06260c035806512ba13c48fb89629d7b44ac06e80cb080a12ac75e51f98f3a1c046ea4ebd80d601a40328ee71d7a34b28fbcd2f1d7b46e42cd882b1d75258e03580691dd2258c7734ebb9d7a105475d51b9a372105420b8f42a3733cfc20c8f40a3531e743a984d090570a14415519d8ad605e28a8c73b20663e8481a800b207d44ae2a9912b080a037406584ab22a1459e2c1859ca2cb18ac27347438e861e928a8c4990f0601948b28d34a25744ac2e5849922a2103c7239166a2d30bb43745167a2a2103c8958499080a1e0c06e80cb00d212ac776859b1d7e0a144195151893210143c1915122cb13cc276897d12d9454606e80cb00d64592895c499080a0374065806b2256454420c916589563cfa8a8c40501ba032c03584ab1e8144ae20784110932101406e80cb223f12ac7a84fb58e020cea723cfb50c8136162028e7a920306c44804d739ae6391c0d78d849ae706c40d58d72a22b12d48865109888a17c2676c33f05da408a33cc67907f1337e0f6900699af1e74380833499ab335466f8cd3035a337266accd519ae06bc6764cd5836206ac66a4901812e445409c48bf802a001c8b248258d0e1cd41f8480ba2d2025a3c1c783101642e41ae835b0cbe1914412882b0bca126440d482580d601a44128901081622fc774490180d2019445f8d10904b036c0658069117e1794480831906123b423c1c825233e1e0c74dc35b21711e0e405849300d6019488f87829d170c7c88447839d161e0c4054e978e021ca449cc309073d1e0e0358065117e1e0c45482651d2e24e245fc5df1d36126445f4e8b9016124c0358065223e258c06d80cb00d22404499855b0cbe0c6418489251d163e5c7bb8844a23f1794219506980d601a40328d0d1d520a3c766496380d601a40328407082a3432405d0b9233e197c322835b101620944b19068a19f01ac03384e6a0d3036c065806b00d2019483485e51a1e3b9c18c840f1d9e0c2448048258cbe191441588250bca206a412c4ed12fa20924b1ce9b219e177c45f84ed12fa258a867c59f04ca22fc276897d116d3a6e2ef85e51d35202e85c835b0cbe19148cf85e51015426e14182851a393cde0338f371c69202e06e80db019601a40338065063212ac69a8e351dda3c4c144880b1e6f0cfc79b506981ba032c834497d80d6019c25a84e6917f22fc132897ca0d317942554f17a2723c5a7ffc38123513f1638083369f5f04548024fa58cbe19127cdc0db01960c62758c37707693aae29186529d3f24448234d059d560a346824e9d85120a147584e9b9152099449c4e99850a34da74bc06b00d23a4e2c185c69cf7037406584aa9ce301a403383529cdb1a3439d840b07e2395600480728bdf17b42f785c28cdb19b41364e4f9fba0e72726c62b0c5e093a722c2bf0572390e1938e4186f20dba708c52303c1383e11b82ef04d937fe7cd84029bf3123c2014df78b1617e26f6c5b923d53766301858b0b85375e22d8dc9877e112a6e3c671219d14362868ff28d373fbc13c418d86c6371c0c6800500221a6a6e3c6c50d861bdc34c829d000e025a6e2c37b1ee51a6e16f869a9b87017c0fa86a69b2f03fc0df80ac9b2712fc1e686309b030b9c1384d7f83e6052221ec521087a1522360c1ed023206ac3604d6f81fa01fa6afd1890c811ede3308dbd116605943db4ce586ee46aa118c06700ca08c40bc495180d209ec01680e4924713fc479c761036d238e1bb8652919f18cc31d48c9896a18c2461c6691f4922463108623124521b62c291171f5e17c2430c585054e17ca42dc38101560b5a42bc3d107be00da429c0530165192e048808f223d028e0118d810c9620ec051837d0122022c047911705ae0b6417f82511322232431e879d0f461c04377904510da22447ae8808909b160c41fc3fd0b8d192e048808f0c96176488b88308c97008c2e5864b10fd20ee048808f222e23da051c0a3107d20de7ff8074902714cc2b040a38146219c33380230c8d201601682788f8b0cc431847b7896a46e2337c091011e445a314c6290eae132a28dc52f08cd028e011883b0146214c28d87c5064a18d4045802b00360234337885b106e051409a82311bae371c0d68d4a8cdf024404784ef0c7e1e74426866f0f2615f42fb88608cdf024404684af096245bc42b451b8c6a0dfc6b7885b0a3612c44a8852310ad146e277808b011a18fc3ce8753099a04b40ef852f1099028e01180d5011600b404688e310ae09e440288c3014620ec1928635030a02340c48e171cae0cfc6c9438d8f3a1c0482340a38f8a0dfc6e14023830a0d7443f88130f6e20ec19280d5003600b40468279100a008c05187c5119e23cc1d1825d106e0e3409681731bf20cdc47186ff10ae1ebc0c483670cde146c72a828f19dd23ce19288f310b619a432949518122023425784b10a32215a479c63501ae)))) (q (q (ReplayFast.packedGroup 6 0x2a8a69cc10706311436094850c9a6f1adc0a74d2d846e0bb41354d2781fa457268ec4b70a29346e10091a299ff18c41e1858f006d33ae2da8df899d317b48f24ce7848a3ee266dc591088617c266cc03d01e601c24c1c23d0501257615682d2906708941bf882b8cc60eca3d9c62b1fde15ae17a827a813b40cc1f8405b80ce101475e809d00b615ac207840b1c6a39ec033805b013a3af42b5840f00ca102c71a812d240e467471c456b80ce01940968ceb080e15ac67447a18dba1a5a335c4b1099515de3b985648937143c0d0415183ce0542118c041036203ac8b641d9896247f202dcebd013a04b4034805b081e102c24d81d90f423bb41188f9b1e2603cc14482e10b363afc79b913a83b3126c75e805b022a481c2a281d88ac706c40d58d7683b3101466c8ebd025a358468d92090aee0274208840b1d7a00f420780db00d23d5c7788db11e963c5c04183bb03b21a1c335859b1d85126e903809d0936365c202805b081e3af4205811519b204b4034806700ca1e0c0bc82070ac61e043988d851dda20ac48f87b322663c4c0ec8687203e454c1ce482b80d23bb41d38f13051220ca3d9c0d9019600a400c823319fe339a24dc40501ba032c255805b013a1044205840f00d6019c3d084e90a66391c0348eed0b3620aa02dcebd025a016c8fb84050052006424d897d07d115ae90c856b080a037406584a5093744543c1895d09da13c44c1405b9d7a04b4033806500b605e20a8c0f72009016e693805b080a4824330914480b7019475e8cd9022a02746938d3508da34a403280d901961ecc1198cdb00d2344402d82ed067e07cc0a8849b01f6252c68e8cff2265336e041808519b606fc67b47b380d20194688805b074e347469482e101f60cfc0f9815106ae1eca695c39f0aca1dcc39743a38746194a68dc0dd019640e268ac6df04ad336669c8d2719b133ce0f38963822a40fa355c1f5207d15b68298640813b027403586ab0ada101469b856b1cf51aae2b6809d1d7a10140358d150d563c3420a84191e163c3c0358d2b1b3203a40348ecd12c61a2483e859b1d65258e074803d21c11aae202856d1d7a027401e806b0d5633cc69589630512076434486770b36424c75d4cf380d6101406e80cb003233cc8dc84a5233215a2355cd2d022a01ac03486ab1a36106477581d90d0e407c8a98f329ac300a400c8d3188aa3de4697d19307d11aae69680f31a2a00f4202806b0d56258c0ec86890d2a02646d384151b511aae09680dd019600a400c86ab094a36f41f446ab9a5e166c3554d2f88aa03cc01e80710d0e1a2434a859b1b1a0b8404c8f9100d6016c6d58da503ea478a696c0f3007a01ac202806900ce38847178289082a38b403886890d2a34ac04c8d609a5703740658019211611848cc4d279b0a15ae2b591cc9a3703cc035806900ce38bc7748f3105120b849054313859a0c4a68ac3a71f3533fe06c80cb0a5e437a679c4612371339e29683e899b33af4096806700ca05da427c52f0fcd1aae7a7806b20d20a14759456da4323af2189c01921e5027603580651d7a347c04e8d2e85a306c40758096813b101406c80cb0052006435584c709da13c41f4831324320274293823306ba260a04ec09d0ca60eac7cb856d23990276032806b00ce339c08a80691a1a03640129217207e1ae41db809d19e6067c1b08d2705da452a04ec06500d6019c6738115207e1acc34a802900320fa40348d0d0196021404e8cd9232e11840568d2b1a5a0b2c168846b1a36345407d9006813b010404e4313880a1aac2638029003201ac03283e909e213b40338ce7022a04b406d81a90a5e213c66c804119fe34c467981df03da0e0481f86b30d2a025c076831299ff01940358cd9025a33fc0f080eb240934c60e08653240e01ac0328d310ada365e3c18982909f1014014801907d214bc034806b00ca34340338ce7232e11840558d2b1a5a022423591331a360b8407d900503ce07b467f8d9719e51aae032806b00ce04b406c802524361aac66c884f19e606840df8178909f0194035812d24361aac66c84050196006442780af015a486490e846500d6019c274911512ae062447283790ca60eac2b68f96a43b44543f0521980ca019c0968178909f019403580670d563364096884f02f1429e2968988909f00a400c81d113120fa4055884e8d570194035806719ce04543558cf303da429c90c46ab80820194035806719ce045406c8025034206a409c86ab0d5e407c34b903f016e025a189c3131a35486e0358067232613a42a0878312bb2574279896ca43301040d78138a42f0194035806719ce07cc6935209805200642929208a40b0194035806719ce079c08a80691a1a481410b86d5204a454c693520580d601940d88cd901b2032c0358065004a00640d481ab240a02b2480c04101d6240268ac2e105ce345290ac33d029d1e2619f8788a42714dc39286baa2673e6c1d4c3a9226548463d38640a41f0dec0d047438e86106a906d03f0d761c9429e4ebd9d7a481e29991cc9e4318f47f283368aef19a432983a30aed34e603592071a6f34dc207840b1e5134de79084151e3d1e860358065241a1e8469c84071a6d4836207920c9a7301ac03287a11a71483620584111ea1439611d8ffaa0430b9c8104ea9850a44ea6c6cf4f01e601ac0348ea91b1a) (ReplayFast.packedGroup 6 0x42c01b819703b94c2e29490d891674b242804029a61a4c3c15685850bee17cc24588b307020244225802926154c3e2978fa6a61b148c7d3530b8c1203940c9837091670e04050831105ad08ae334822b1165401e2948227200d41a6332854520d11ee625887b909fd4c261bd819306dd4a8e951836ca60f2d8c1ec8b60911f14cc4475305a0b2127a981c62d0b854c067e591d0a5ff153c32b52fd9222133a96fd2df0dfd4bee11480e4a5f3060c0ed52f786b6191a97ac2650b554bce32f8f0b25e3124432d52ef8a9e0fec27450eb80d643aa976c2651da14bae02c825ca5d317947d252e78b963e92972c5fb0a664a32971c2fb22494b8646384fca5bf3f2c27f4fdb9fb619aa96ec7730f214b6e1848a4ca5b3014c0ef52d78bf64a3215cc2b90cbe371458e52d586b6192292bc31d24ad4b4e25e8630a59b160c96652d185fa09e2967c35712e54b361fe85c2a59713fc964c5330cb520fe2c185e1107d3fb67f6866aa587056c1aa52bd803e00d41f442b985722c7287bc4dd0c613cde2a58f3685730f6c59d92c90a5e0ae46c383e506f64af487b859d259624f627784f1161d0ae62978f1b07ca0f5449e837b0c5a162415c836c927b2cec1bd83e5259224f4961859c9ec7132c3ac87570e121e947b1493d8a5e179c2e58f1b07ca0f540cb893ca597172c320879d0ea619ac597493d927a48c49498641095e47f2964cfd7164d4b1e31a863317c54b162ec85cd15854b0e837825d065a0db2960cbf509da2f4295fc31f0c6a0d0295ec62d06dd4aee95d8c50a22733142588cb896e72dcc5be8ba109da2e4a5b9d2bd222613cc5b952bd96ee13c45c652bb89e630e295ccbe109e22f2a78dc08b0122032406b8f1aa56f4a941b642b985724a9a95ac49916e1113e22792b38912122c94647758aba1dd428042b981b60ae2958c5d70bb22972957c5d716f54ab63318652a5570dbc1b8808f25494aa6046808f06e14a9e1bd92a5006e065c1b752a5865a0cbc01b51c1811247027e1c371011e198c7e1837125470bec32c52a186da3c34318529f877e113294ec5d70c81449e89384fea537177c324422984520ed294cc31d06694a5e121825ca52b12c49215293806e0cb467f5291865a1624318528f877e1142946c65f0cad4a2e25a84e2a513193432d52879f6a1902942c2110abd4a0e0968988a503163c318527f8c5609d42e450538422414a93ec62d06d9412e825863ea4f70c9c4645279825a375233ec67d0c7949de1938374a4d30bfc934527580620ae248dc91b09a149ce1f585a8a4e313bc5ce526f98ea177455b47f38b3a0f943f9526d89e213bc509526b8a2218c266bccd7097549a6103839ea4cf0c7c19a526586ee447a931c12d24514986277925f826a48a292ec051015d496e17f82d2a4b313bc914c89124513f967f2863aa4af094419a5255a24e133a2c6c3270b193f267e4917899af0c7c66b50c1812213641df90c0a4a700cc229525186fa4692927c21109321592926c3852339492e32f865a927f016c49f493d80b624f2924cfcd06d1491e17982be918f1d8c4635245821201fa921c4ef232a1902920c0311fe548fe2778640a47b0bfc1cf506da0da18fa91dc21f01c90f361e68452a32b1e743a99194a473198c32b523589160bec91a5237831239ca91ac2bf006a114a919c15b09d148c627784f1190d233e2e688cea45f055401b522d8bae18ea915c1ff02460682914c63f22771e7438087532275489e08684aaa44b335c320522384420d741d94fb59f6a1e7290bc135242d488601b832f243f1304318521d82c2486e260812aa42f0844905cdd5235b46b41cf5053873e414c31e47759f961dd2904cfbf0ec948167e4863ca3cf0ff46c651e589de1342013c02701b60afa8efc31105b5471e2b284ad895a19028dcd1811fa641128d3c61b073d468e8fc84baa33b462425d519983f20392811c05f204521ee02d887aa32313b42778a18a2db0bcc18c4db59b6a18fa8aecfc106751f7602d87dc9253016c4945153842206d28a5c24505f20afa8a2c11d0289450e0fc8232a2771334893c627066d444e27684ef16f90636171818ca1e703ac88d50e181ea444a150c1ef054140b607a902c99d3122c6744e6d81ea39b286fc4bd10b9427e03091dea12703c410b508381ea420a3d5c1f50f55422e17691429f5703d47d54db1821636c283ec043013141a611391a684ab00fc12a503988f6479a803c66111653ef6174829c9a6711cc699453f83ee14fa7dcc03b0f5138861238e209f0b080424d42d180820b427b7c2f71f093d5e08390be9e9f0bf48e34f4b8206466279bc52323213cc60fe91268f2f017c3cb4795820e1e523c2c0e90f093c5e1bb836e8a1b080428647b38b661eca6b7c0471add15e610085789e1b17ac7de4f0b8cbe1962778c2f91edd3bae071844c9d9b169c3364ec3810a021c8c04ebd89220bec0724ebb85fe0ed2759c5cd0c7939ee2ef86449c8f08f413c4e39864e0d32717c2f504fd38b684f8003001e457a710c34704f936c61d382329b5708f413e4da9801e0fc26d3c44b222d36962c2859c9b3318bc1a84d978d0e01ca45fc48b05f617b4307466d917e19b26c0c23b1b01363625e854b09c5361e2a591829b0b198432d45638ac6361c7254d77821e042c2ba4d618b06170a551c5cd0bb2)) (q (ReplayFast.packedGroup 6 0x519616c9463820202baa30c36b0c610c8e191812f066d517e8328784a8bb04d44cb545b822a0532a2cc46d07ed515e31a903b24cd51560ad8178a8a703c403954518e6a1d6a97dd39525f5513e85793bc82c7058c272544d85c209b2a25c69505a131d663a813514255126230916aa88f03bc40593bca88b07cc4b151898c6a4622a21c58b0be5510629591a4a5eb18dc97a543f8b1618042f9525b870a3d841cd829b24b545261c09148a87b4fa42e443cb8796142c229543b8c02170aa1cc057131150de3009124a86b197c73d5375a6ea00da9c1c491270550ce2a8865a86df08041b754318c021712a17c4bd269d4e8613293a0a85b3f9c32d542b8612292aa14c05d01e60b7c85d468ba7fa0a3c3455427896a056c27354258a3e194aa11c51d0a520682a10c65105ad507e0b48988a4d712d442e4373a4d60dcaa0ec6351b3d506e156837106da18b40938f850bed5066371869520f94e2604782fb2711505e0d881ab1ad109be176826e9ccf021c0428e669d9b11ec7665415874e1ad2a09c0e900e950460f480f90d514bc6978860ea81f0bec15f540d8c6e09948c246859ec20e143424dcb9b96353a6efcdc11a8935e66bc88e89bb7008403f4dd39aaa37340d68dde9b97376c0d68dca9b8337040d68dd28f43010c3d0907c900b201407253fd807e4ff2a05c29500f1502601f80728df71b5c37d539985124e62a03d1ed056d50162448dc8a80709142db827aa80313e40d053ff85c640229fec28f00e14fee36b821aa7f300ec03953f7819a0384253529f88fe4a7a9fac32506cd4fce100819ea7e301641eb8036a7df021c0428d6aa65700d4019932aa153079c8548148a6530e0499453ed8cca15ea883c0f9220d4fae2c185df0b394fa612282f904f14f9e0839056a7cb45dc1f993e3801e00547fd511d880e44729ebc47d08e2157233ac34527ae017c33a53e1888a45ba9efc2fd04fd4f769d289b4a7b7147c6c353d982b605fa9ebc341068a07cc81f53d58912112a9e9c62f09c91db629b818f0d7e1db29e8c221075d1d0e3a1863aa79f112428953cd8982139a9e5c05926b54f26332864485670acc15282b8839f07440e753c789b647b2842c05d21094f167f7827ca78716e489b53c1807a045c0d580f1031e4dbc03953bf811e0be407253bd88e60eec1f853bb822e07940c7424d85760adc12685f0a773155c0f59092a76f048c7c253b583ea05229d9c5850be54e9e9d387289a3b147c68e53b1a592157a9d7c0f300e94eb63468072a757162c8c5439185da0e429d4c38527454e9e38a93a2a74b04d46ea53a386420d9a9d0c3250681412e277904a89d701ac03384bd0a9613aa8c2c325070a0d024a5c379230924ce02d893307b6252a738c3571ce14e7e31784e6a73b170499b52238cce488a736c46d1cd948d62f6923492bb0de44ae507d81da41f29b3c51d26cd4c562919314a737199497b4e5d81ea397283cc2f120f133b60308ceca2c307a48b043a582060e928a8c05f22a14e66373868d00e2001c136515f9cda102c7d0814b002600148af5397810a337a8d6d1ad208d4e56188830f01c91ede29287b6a727183432c5391831213fa9c7c25105360b529c6c135208d4e2e02b83e8a713043480753878c320e7a7e0cfc1208d4e1632c82fb25460dc409381a0a313462431e538385ee47729c0c15b02f948c69188c7909e632da9bfc2db05b20c3c15f537d85820dc28efc0a123bd4dee2f98ef10b914de60b0937789ce4d4c2725375a67a487a1a8c15306a14dce317834e831b03b40c652c18a464b029b8c59d0b0e0fa29b7c6bf0d114c9625884cea5834c9428c85490402039295cd2b925814db62c482590b394dae1958ff2a6d324a402d84ef12654d9e2a09182a6cb193c0f05241a4820ada9adc09126b54d8e99e92d2a62b066498a536185e60bdc2f9535f819e0ada9a2c5850b3a01649a2535d847e0af2975c24125d545c60189170a6b70efc01b5349a692303c2788c20a69313bc9a45359956e099465a522f82f2019c917534f8796112a95cd2b909e64d3a381c70306694d5e6918f0505123b729aac1bf038606029a9c48d08054d460ca85149037016c68c881aa69f2f1c5e584ef17a14d3699e8630a69700f40394e9d83ce401268ccd191a063a74753534989e6302a68fc409082e347a9a3cb0f09de2c2a9a2c5850bee41bc2ce53438cd62caa99ec3292679438e02990e2a6832c5459b84ed16514cfe1af8180a66b05540bb4d19a66a346299ec32b006d4cee24184a4a673016c40d533785fa09ea99ac28f0506342a999cd251e0e0a24770533190ae4cbe260832b0c614cb60ad885d09d212fc201451b8156146a1a9c15b06a54b069608be6a5774aec6218c5709da319295dd2bb09e213bc61e4d199d963a7468c532b86620f0a716c0631c594ca62949146a1cf047c873523b844648ea993d04d1d960a3468c53258a46144a991c321063e2eca990cbf10b9e29e298fc729263b469c2b0531b82c6081298cc631024a139a98bc3090c3d4c562628514a627058c2755311870a3a2a826c28b052a342a5adcb5b14b2099459e402987020ab4014819b06e100a62c282ad0be617dc24580291b913d768268f5ca61b0e0498540298052161415685f7012217cc1c080ab0a5e0f9442d844305b20bdc12c83190196) (q (ReplayFast.packedGroup 6 0x37c02e9023067a391c9f4827f1a86351c2dc85b71a9e356c23d94eb208252b4a045023840a356466980f11a9a037c8de8d43051e3524a918d5b05e254846a785b904f647cc6a3949d010e355c23e9022aa47033406f85b722520c648f994dcaa43078c178847b22a2408c043800f1a8e0fe42cf91f2a37b08142cd8d58840b334c0788d4d01be036406982051ab654a4a9682931a86352c11e8e4723e2548c1a3833d0b3e16f46a78631082254846ab82011a7e405c35d8fa10e7e1a348da8073098a00243c383f31aa611cc8de552daa5208146ad8cd301e235340f180df00ba54b419e878d1a8600fc9ef827927d201c42e082351a8e1a1c8208d4f05d253ac37884791aae080414e8d3eaa5b334c07881e32a5a350c01f907700e154b61028d5b19a603c46a695231a9e1044a9080791aae1a1c100901f2a57405c69f552999a635340f180df1a920b8ca93833d0e45549e6698d4d07320b8c078868b9c8e1a2c6a14205840a5422815d3fd1a85081666980f1040a34fc1008d572a3e353406f80d901a640ac1498d431a9608f4723952123e20d1c6a785bf0c6204a48da502b9aae11f4815833d0f1a350c7c69525a7d2021c6a3502b9a9a03c40f1902b076e41e2391c0f107320a543918392aa47037c2e091eaaa4303c40f180cd01be104423c8e2d05c60ba46a48d4721970b0418b4205aa3e078c6698085040a353c2d0847b082219cc3518293047a350a102c207028e060c102949d2a3e037c66986a308e211dc6a98d5121960f1406f80d91046391c02c8f7f26b64cf42df921e8d47046404281e301be1a8aa8fc2f11a99432e6a1803f0526432ca8ec33d04f1546e4118d4d2a330b8c1788d491ab6043c242909caa2f167c84355158912355aa89c1f329d54316a67817b020e0bd48625511820e4312a87c2f523e209fca738d42aa1b0eec1f94f7b801605226edc4271bb63deaa85c6111aa554263098d48aa0f18746a95505880a43baa81c1f300be0cfc8829035207a1b940088270a20b002c0069104aa030b7417a8d451a9a08ec19f907ba0f609c27c7cd5b019e11c423d847d08ee354c6a78d571aa2510c1fe8fad0a823e3a841c5b71ab2034406680cf0192420c669810929e252e6a698d52a10717046a785b71ab2039c01f8411052601d434386f1210646cc6a45083821e354c841846d08e2353c2e08d5aa107043c6a9803f0b3e52e48418d4ea973042c6a080e700ba021c2e08d5b05d63e343998d3d03d652e2a7fc23905ce0a1413654fd821e354c236846f2972353a83bd00120ed53ee236846f1a9e52746ab54e383ea07ac69e8d4102d6538c66954f9883203cc343940aa9ef16fc31854f58026005481f86b704d953ce39d873d1f423ff481f801104d946be21485b9235e100aa78c065020e0392a77c3610352067aa76c1e905c61ccaa75c08705d240d2a74c16d1a95429617082e71a9242946a354e7850a352c1a48d44a36b0f0c8da54e58c3a3562801d0030435500e16e82df05c20b946a38d452806356aa71d4cd1a9203ec147803f00ea1a1c39a94e11ab6122c9de8d50a9c318546a454df820a472466994cd051e00fca6853e7848a08f49f394dd86fa0b629f3c245047a4f9c16a54d9847a350ca6c801f29b7108c03f54d9848a094406881050212041c6a482d5084635546a98d410ab600d4201949d0b7215d46ac8291149d535e30a8d52a9ab0e9c6a554d38c3a3522a68c0f500e9533e0ba8d4aa99b101c6aa54cb8692352aa64c077051a0a4c6a294c79c8e350aa62c4232909439604390e4a987184c6ac54c185160a0c1448d591a86334c30a90291aa552fe07d82ef051252f62058ecca53f115494f548b8a1e3eb241bc5a3106e522aa5dcd3d297313846ab48378006003441b46e98dd234f2a5bd4a91a9552d61478d42a96740cc1fb54b182de52be66994ad881e3552a54d4a9294d52ae30a8d5aa95307a46a654a782da3502a52c16f1a95528e16790e2a9431084675549f870202840f0549d89b63fbaa4dc0f1042952661bc836ca92f13bc5b484ef026a2812a4acc57141604d45b753518a464d424b4c7f912d204d444c4df7810e37daa49c1e7029d36260748d88a923013c0a2548f8e8a10daa46c0570289522e177828d0d3d52268f991f105b14cce80291511d73004c1f84d039a063ae477082851a49340e999828d050e340a999cea70526342a743d327266533e6743828d19f133ee149828719f5521e0839485809a01faa41c4590a0a50127e1c2111fd126461bb8fc2904726441ed8822a9030df4046835726fa008a4c8c9912902176440e54818bae2642a3fc4bb1f8e3d826e9c5631ba53f363378830904726442ec88229c7b022c047864f05b137de174903c9ba33f342814dbf8122023c6fb4db79b6e36fa6bdcd7b1c7a06bc6e852e7a0664ef27d4c3db1e35372e047808d064e3ea26bec1af1af9264633792e7132135ce6b98dcaa4ef023c0469276a8fb172c322547b835a085aa3cc08f011a51da866c08f011a4332a3bc37706e150ee2c5943aa8eb466c89f8466a8e700d40198330a8e3160ca1e546f827e05540be402785b20b6c01390a0a8db00cc261916f27e6144a97dc38125f551ae1bc946b05524adaa35c037033a4aaaa34c58500660ab4197918b222e3ea4245819d0895519e156837912ba) (ReplayFast.packedGroup 6 0x1bc6a281571a7a353417681e303fe34fc04280d31aa607ec6a080f90406355c030846d21761d7c14ec5590a79055e6aa80d31aa611b40378d4502ae3504a6781f919a634fc6a680f50f59055e0698d53080e11b407c855b02ae1aec0aec74f093d055e0378d450a8e524a069c0d302ae10b466940d382ae334c066807f0042007485e815d01b2034c3f993f682bb055c66994cf1a8201bc6a2829d1a920b8407b815c853b10c407080cd01be0c5c89c84ab21a24fda0aec15719a610c40378d451c8a355c0ae83b7010a002c69f81ff1a7a353414e833f19d9391672282031a7939161008d3f1a9a01bc6a2833f20c633b635b8cec82bb11e40ae8d4e99db35340378d4502ae334c8148d43046e10c406f8d2d04e20a0c2cf8d4b1a92480c89c92230bcd0ede0ab8cd3294a34f40ab8cd3299e35040378d4519da353214ec1e3207d055e0ab8d4c82bb11f423a8d5b211635420abc1571ab201bc6a281e301be0bb40ae8d3d03fe080c0fd8d3f1aae350404280f1053a352472290db0da20eda86dc06f1a8a01840f191e30e66354423e84791ab6353c212908b878a33aa722c39722710a760ae8d3d03f6350407882031aae01bc6a281e305120e6414e83b78436155c6aa429d82ba34f40fd8d4101e207fc69f80850406355c0378d4505da01840f186d30da240c43998e4508f2356c14e8d4e82bb01bc6a2833f03c6053c0378d45067e0bb40f180df0d720edc7fe815d0512352489c8427872e0e4a0aec06f1a8a0cfc0f180df22d234b47fc80f31a86351c6a482c12299055e0378d45051a109c0788d4103f607e469e8d3f1a9a0cfc0ab908b0d723e840038ffd0d1a05742cf826e884f109c0378d45051a078c86d8d4f0b4a10449f2923d85da353286dd0db1aa202242138d551f1b01bc6a2828d1f1a355c20c80792082427e84f8d4ca1b7107c86d4ce980de351403081e32036021469f81ff19d146be14682ef106d44868f682bea1b703840669078884f01bc6a2828d01c2033405d8f8d1aae11d46a88427080a41e622a84a6884f39146ad80bb1f1a355c23c8d4f084e408e34380789f1b01bc6a281e3040634f48b48d4c9c8b02ec062806f1a8a078c23e8d57040633a63748d4c8a8f0cfc6a644278de202ec0378d4503c6353414e8d57040645a469e429d817603140378d4503c614cc23a8d51078a1ba40ff8d3f19d2351c11d829c874303dc07982479a82533c669415d80e201dc07a84111aa63dfc6a7415783f607e4a958d3c80df055c0378cd329960e82037c15d02ae07ec6a080f103fe34fc6a6806f01be01c434386f12a5a532c0ab415d82ae037c06c80d3007e350c11e8279069605748da415780de34f40ab8d5b084e334c1238f8d0a8d1a8e2dc827a848f34f403781e301be334c2a380f11aaa053c7d0868d00f201c420c840f007e35646a78ded1a85055e0378157084e440411e82451a8e091c03780cd1a8207e469f83751a9a352c1b1941505aa290a2a3cd411a9a07f46ab81f91a7e01bc06f854704f2055c19e8d5b202e11f417886b90d460edc07990788a8f35046a681f91a7e01bc07080df01b2034c123823d048a351c1ba8363247608844cc8a8103761b343978a43247a0b52213c3a1299e01bc0bd8347084e53641e38157235e356c6ac90c52a11109ea67817b1a7a0e8419e8d4129261acc35c86bf076e13a41d08347067a533c6a0806f01be08048dd8427048a47cc72281570b1654842e14427840234fc6a68d4706ea0d8c86d91210422151c54543a183c6037c13c93e9046a351c0ac8d3d074208046a68d3f237640fc35990311f790e8606f827929b20564274406f874234f4a52806e87430e84811806e8743037c13c8035003e09fc066806f00fe0e848d785c1084e3564a858d5a8743037c13c801f019a01bc03f8405299e35049f48d47010e08f46a1827f03c6353ca9185b71ab20a446a58d490742354c07c846d26663d5e1748d4c8743037c13c93e9047a44e47ab83a105b1548e6a780df04f2007c066806f00fe4fa46a38087049209fc0f18d5b08f60bac2e18405299e35042188d5301f24cca811d0232a4303347c35023828e35648628f839a923df4a83420588f6356a037c1e301be334c03791eb04f647cc13f8d432a42351c19e828f29ce356c04382eb1a9234f47c191392046354c6a094fb01ea07e48dd903c80df08146ac8cd300ba078c06f85b70b72356c6a7847b00de34f40ff81fb1a9a34fc6a082f1010a03c435090312a4654b613c93e9046a3ef46a35529862e3522a91c0d901a609d4a73834b02ba46d46a1406f840a35642db8d5b0b72353c23d8cd300de334c06680df04f208f46a1828f1a920c647c1ccd31a960a3c6a483a720463502037cd4f1ab6167c0f1833d029e1aec39f83f707f201bc00780132a3e40f2102ccd3019a037c14982951a86352c6a48e47069234f41028f831a81055e06f827b0b6e35649ce8d4f04f20cf42cf81e31aaa10340ab8d3d029e1aec7d0873f0d1a0fd41fb800908da01dc6a98f7d19a554866a18293051e3564a918d48a37b1aec39f83f6a0f341e46a44f8d867a4fa46a382eb010e037c13c823d1a86092400f827f0bf6078c0668f8d00fe53642028d4f08f64ccc07c8d530862170a7c6ccd3040a3e346ac847b0b72353a811c2051ab2334c0788d4d03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4724a0a810f021235043438d49203e405c19e9526a38305540f181830b963e3417e94a71a7a07b4042805f19d242ec7d09509202d3e3698185c30c5604aa1e5c4811aa5078e0f181551a7a0f2c2a38d4487970f2c0f1833d006217042dc904f1f193e3e0aa8d3d005601bc8e043cb80663e3c20183cb083e354a8e0c10f1a9a427419f8d448797055469e83cb210307cc6a643cb80663e3c0aa939919a6091c20184051a7a33a4089903f210247047d084711aa21a346ad83cb00f2351414694a11ab14e660198f8f080610a46ac86111ab61e548a68d48a48b13040aa853309c942060198f8f080610140aa8d3d19d2044c81f90051f42000c9d64f8f82aa34f4674811308d2123424384811aae35446a981f50112091c80241e382aa34f4674811303c611a424684870902355c6a88d5303ea0224123903c83c700749e181e31aa63e3c9228cd29f1f3e3c6a483a100664f0c201859f19d23554a8c8fa10d1a4e646a285b91ab21064a054f8f83c6354c01993c308060094015806f2102043c3c7900f21423e3a0f1c0332786100c2cf8ce9048e4f946ab8d5503c6334ca8e9519082a352435c8fa12a2e3ff43468d4500e6001c138551d9aaa33a4a8c86b91f423ff420a868d1eae547c6a253e5848e00cc9e184030b3e13040aa8d3d19d2044c0fa846f207a02148828d3f1a8a049ca7b53c3880a54647d0868d0846334c9f28d452a2e35247abc3a128163d3e9e18d5887970554018847108de356c6ab8f4f1eae0caca4583cb0255545e018806f21020bd4a8b53e58846334ca8c8fa10d1a1ae47fe840519d2547c9f28d49017642029f2c40519d2547414693e4aa3b547403a551f851246eca8ec00704d554660aa8d3d02260532840c1551a7a017c67481130066546417b82f505e6356c6a28d4d1a8e07cc0439081206a091c6a9951f084a35642d1951caa3f100c2cf951d9afe1adc6c0551982aa34f4674811300660094015806f01ca1e3ca7880e70216354c6698d4103ce052481e8fa1010a000c3468d3f00e6049c0948405082e3e7c6ac5517a0ee356c2e0827aaa1f0bd4a84c0312a39486e19e827c9f7b0cac90d46c58d8a1bdc7de51af8832355234fc69f235e167c89b8d58a9cf1a9c3b785fea9b301bc145828d1a9253c46694fbd84763ef22f4c5e90c61529e012802b00de039c12380e5090a354aa0acd53021e04246a48cd30822502a9fbc03104f53d5e0188f4f0bd24cba674cce91a9a0cac7ab82f105d2356c6a385eb243d33a667482dd006209e27abcf572a3e356a673c32b0246339a7abc2dd00624fdc15f8f571a8d4fde01582dd004a33a4019801d00624a94260827b276b16f43184ce79c82339c1ba50a585de356c037848521490fee8cd8cd3082a15541fd8d49276a4f962108d58a76b091c9da940900f2350c14691f11a894ed6237824702bb057434843fb890e44dca724249a93a355c1248d55048a007c9e180d1090e0fec2fc93b500fe334a9dac555082a42dc643527f865249fc940507788e211ec23b8d531a9e3544048878ea0570bdc0728319092220a2391cd4103ce0cf407380c91a920bf4037806d02223534a8c83990e460e4c6ac871f0b6e41048f5902a8f0f07cc3c3907701a7091c06980728f0f07cc02f824700060024002803f0292350c35d902523e21cfc2cf87871a9e17046ad93af88e20bc481a406180c2351c04386870e66488e6a592039a9a07cc69e81e9294d46ee14493aea29b5394a5590ef891e436e2da9136a15311ac24f4795891e01bc17b94f10036208c3ca8d58a01f0bdc807509185060a2c6a190291ab11ce639c908b83ee353239cc40b048e11ec03182eb010e42ec39986a91f421a1c39f908b0e72169c6a291f11c5e350c19e803f00ea543c69e8eb927691ce604382eb08f6018c1238738a117018c12386a90e7e545a831c59f07ed1cf617a831708da12241508d5121121cf43b790631a8e0bac2ff506389123544844873f0d22102c12382c127d2350c01f80751a9a539c1788d3d03e63eaa14fc2eb053d0a862cf82a11a8a0bd418c831706fa5222150c46d048e018c03785a71ab6124417b8d4d1ef642840728d47011a08ec1508d3e9ef70bb40338d3d03e60cfc7cd839707261c7c39090251ef642ea7c6cd491ab2184c6ad4e45a2a20fc20f1c3bd26a6078c6a285c10b72356c6ac86111a6f3df46a941e389c234f49a9859f1efa354c722824703c635642da8d5b05de33b20f1d4cf1a82078c9a9859f09c234f40f38d369c8b3df46a994cf1a82138469e81e726a6167c2388d5b19d635640f18d379a9a0ede19f8d3704dd078e143828b1a863e246a441579ffa3602069c4151aa901be6aa806f1a8a034c6a9815708de355c6a682031a7a0cfc0fe8d41040246ec123855b20c642a20abcd4d01a6354c12381571c8a0edc6a0806f1a8a01840f182ed21761b5c7c68d3d0406355c2ac821b20c7033406f839707320c646a44f8d80de35140698d53048e0bb4a814e4581a6354c123806f1a8a021405f8d3f03fe34f4676d5031a990ede0698d53048e01bc6a281e303f607e469e8d3f2376353404282ed2121091e07a80f9048d055e2cf81571a9e0edc669842302ae353c07090ee876f0edc0378ce9a47a35121dbc59f02ae353c0378d4501c2355489b8d59051a3e340018ce882af) (ReplayFast.packedGroup 6 0x18446ac424984921a8a74eccdf00de2542676c06f091a33b417a8cdf12a133b66aa8415091a3524270949d1a7a3d5c343901f04fa0cf4840814e99d301bc84e8cdf9c5e043c6a987879a960cf41a48d3d0f0e35322ffc68f0dfa353466f8d3d069205b42ff81e91a81337e3438d4d0d1e1bf480f81f3242a17fe07380cf0bfe0a04a7d91c921a635024c1c03f01ce514c03a8d41051e042c6a447ad85120e8482080788dd334f40f986e88f13103c6a78481226d1c8e23f91628de300fc17283a11d9a01d46a2868700d21bc403782e523663b346a393bf1a89151e6aa8d590f5a042466987891a9212146a585470e46351414482e11a820e844c180790d1e1bf418683991a991c8e06785b704fe0d243918d3c8f5b35546ac8d4b0f1235243d68f7d19a6151c6a083a1090a260c03c868d0dae10ac1d084850956154c6a681e905f11eb6242806f0f563514144909119a5151e242806f299e04346698547051235143d5c2fd0b6e25422a3cd55021a0e8424287ad19be351c34386f10a8e351417e87aa99bf533c669848500f2260e20790db1a9d151e80a8ff902da151c69e47ada99e334c037938900d6016c6a78079215e4ef46a885ed253d1eae03780690b6e4efc8f58d472366350a3c4c2f7021e35642429139062e3e9c21586c5894e149c2554427884e3532345c0f129d2350205dcd3d10460e846a482471aa601bc03686b90f1e353c20880bb016e02e43458d57216a120c0348d4529b21694a7a94f307e51a2e69e8823074235241238d5300de01b435c878f1a9e104405d80b70d8a1a2c1fb80690b4a3512362c4110e761cfc7d08691029e1aac19e800529911ae666980f11a8253a469e83a11a920bd46a28d4d051a0bdc6ad85a3016e0eda345c06f01ce091c6a98823074235248078d5b0f1e03946a7847f08ae0eec6a845ff80ba3d7c4c18d471a86021c174803f203517a639a93bc88af10448d8445383d6478a189c55705f30e6410d41e3828e05e20c8c10f201d006e6a08cd30036078c6a48d4d00d6353c2398d51017603140348d451a96032c234833f1d52350c18991330ace115c254401b803601bc0c882f72169006e0ab802d003600bc04888231aa235642398d4f0b6a10946ff41e380d2078a0c8cd4119a6352417c846900de03940c88d450e4635341cc8cd305f202ec062868a85f30bf40f1cd4503231e246a641578066078c6a781911a7e049c094815708d211ec23c84731ab6355c6a8850f0bd2114a0abc1911a7e055469e8ce902260094015806f248a355c0ab86b91ab617fc24880e505f2354c8e490c31a8205446a442f985f21eac6a042f983c6353ca6686b91ab649146ab82f9299e334c0aa8d3d19d2017c0ab86c50bfe420487d42f98d72356c17c8d45248a355c012802b0f563504a67938319a60a246a447ab82ae1ae46ad85ff248a355c36281551a7a33a40898e9c8d73055c9228d5702aa34f417c8d450d8a33a40f186b91a9d055e17c8d4503c6353c0aa8d3d19d2055c3d58d5b0d73169c676415781c60be46a281e31a9e055469e8113016e091c1d08d531a923e3c17b82f30292356c6a386b90b4e055a3d5c2f91a8a055469e8ce902260bec6a68d4703e60cfc85842f98f560be46a3808719d20bd46a483a102aa34f46a681f3022640123d5d2451aae064469f8129024e055469e8ce9022600c436287ab1ab64ed42ff8281067a420481e47ab8f56078c6a781551a7a044c01887ad19a6102c9fb859f07ee1cec7d08279067a35fc6a647ad82aa00c413c90c529c11eae9228d570d8a055469e80250056354c7d18d4103ce49146ab81911a7e055469e8ce9022640140448d510edf143c7bc46c5804a00ac03780e7048e03942418d528bff064469f80330062021c0448d470bfe3542354c5a7298216ca2ffc48b0bda0afc0ce84528b6745dc9f183f8832306442ff8d5b02aa34f404281e31a9e33a4012802b00de0bdca5385b301ca043c6a9846d19bd16ce2ff8d5b02aa34f40f6808503c6353c02f8ce908d2122c24286a91aa2354c39f83bb299a0fc20c8cd491a9a06441d085b31a8a055469e87ad03c6353c0aa8d3d004a00ac037846908da03946a981092392334c3c48d4083230e842ff8d5b0b6635140aa8d3d03da078c6a781130066038c17d8d4d1a8e0cfc1b186c52732064423984f91aa2182422945ff8b6635140aa8d3d0ede35241d085fe8edf1dbc0f18d4f0b6635142d381551a7a0bcca808d468edf078c6a785b31a8a169c0aa8d3d0ede151c3d5476f82aa34f42d98d450bff078c6a7847b03da33a4042805f0d4e1dbc2d385fe9f1b42246a847ab83c6353c0aa8d3d02260094015806f01ce091c0728d53090611fc6ab87ab1aa116ce01885b31f1a0e842b58d489f1b060c2d98f8d0062486c9cc4f8d83c6353c0aa803108f6356c17e8fbd050116ce0aa80311f1a35642d982470742354c6a4904f05ea455c89c832b069e334c1d380f11a8116ce2cf8d4d1f1a35642d985b72382078c6a78d5b08f64e660aa8d3d010a07b40898ce9207947060f18d4f1ab611ec0aa8d3d03da021402f8ce9022600cc018833d2a1e35241d0827927d21a8435480e31a8e1afc39f8363032213e42f984531aa20eec1fc4f8d8306078c6a781551a7a0094015806f0b963e3417e94a7238211a423680e51aa6)) (q (ReplayFast.packedGroup 6 0x1a9c6ab868ba952370c69e44278122109c41745f99a8e021c123840919a6017417b8d5b1a9a480c9d744278b6216d42fc883087e73e4c6a440d79a9201bc03b8d5900c212041f98d4501ae01ac8508d470476109425586c50a8e356c15084270dc640c414f4427862a102466994ff1b02350c19e82cd1a96451c1af43f385ea16e44a840d780ee35640308481084a109a030c0771ab2035c03083f30856109e362842687e71ae403b8d5900c2035c1f98d510bd310ac83c43f39a9e01dc03085471ab611ec15083bb03160fcc39b903106320bcc6a3823b053d062e20494ae80c3035c6a782a100de354c0308d510316351c04790a1213a35140338d3d0812334c840923d1f55062e6a782a10812334c6a980611aa2062c6a282e70bd23eac175d4b71a79062e345829b1a9e0a842048cd31aa601846a890890e6e1d1406b80771ab201bc03487b305ea20143d5909d0bf233946ad808d05d634cc69f8fab031623da345c0611aa2353c6a9868b0d73415c6a2468b8542102466990890e6e40c411d86b5053e356a030cd4f1aa611b42048cd30816091c06b82a100ba01843458d471a96353490194b329d51a2e0378f9b2141018606b806f012242746a28d4f08da091c2048cd300ba01846ad82f701ca3dec6a645e988da1024669824700ba352c6a69203067e53ac3728d8080c311b42048cd30816091c150805d05de1b7c1428d431a960e9c6a08d4d03d23e4c6a3806129d640cc72a83f281af353c07185e90632425423482a100ee1024669868b1a8a53546a080f101ae354c37c8d5b0922122c35c8d571aa240cc044909e8df3102466982ef0dbe0a146a18d4b0582351c90187391f563d5a06bc40919a653546a080f108d2038c06e80d700ba01bc2a390b508fe42946ad8d571aa207ac044902e8dbf1024669824729791ae62048cd30a8e122c7c68d528d17425432880771ab252242db8d5b0d16354c39186b927d21e3416c46b98ca2055c03782750856117c251942324ca166c9bf468b8812334c39e8d570e72351c3c393e88bd3038c18c84278752352a1e5c40b29a10a8603b8d5905421ad46ad83cb1a8a169c6a7859f226e038c18c42a1879635142cf80771ab20a8489483171ab6038c2d391371a9d0a8615080770796351418784271aa6101403b8d590812334c22b84018b36350a150c0770796351418784271aa6167c6ac85e70802353c150924a88af0a1411b803f29a2095c214c6df0d1d100603b8d590b3e179c0378401091a4b5c2478d5a880301ac20080e4884f167c6ac806f0a8e356c2d38d4f09021e3c2128401805e100a1e5c59f05ea47c48f983cb1aa644e4a6e83168797167c8f98d4700de10046ad82f512a20f2c6a7840919a61ce41508d5688030bd44a880d700d240aa03bc40919a6208c03b859f085210046a28ce923e21a2c6a1803f0796353c2d084111ab601d424586870bd235421e5c2f50812334c74e83ca880301dc411806f0b4616946ad8d4f01770bdc875407780ee102466980691a8a0a3403380bb1a9a0bb4374407790461024669815700ee0a341498d451a86352c3c6823d068e46d203bc6f91ab6208c2048cd300de01dc6a28ceb214203946a386b9204240543438079081246bc66940778f2a1be46ad88230b961024669806f213a11a42008d4f2606104469b8d5308fe120ca8d8d511aae0eec22b873f0d22109c3c68d43007e01da213c40919a60eec22b873b0e42022420882f5067a422c33980f11a82109c82d4d379046055c1238d371a8635c611e91b48f2b208c2048cd300de1e546a28ce905ea47c46a1868b1a6e353c3c78e9d1aa534de2048cd3082200fc23490608f2b1be46ad88230812334c03782ef19d642840728d470d72408480a86871a6e353c23d87949a6f5414204807919a533ae17788230812334c03780e308d21a2c3ca8d4f0f1e542a3cac4110cd91a2e2048cd30d1602ea37cc8230812334c037819105ee354c072824708d2123c24584911a9e35446ab9089011240cc30584291ae200fc6a191f1213e3512214c40919a60a341498d4523e2350a204c6f90b3e376c21484091a9110a669b842929c91be62148d590f2a1be46a784291ab2413c6a285a51f06102637c8d4f19d6356c2148d591046533c6a0806500de064417b900f1aa603946a8824708da102424883bb1aae0fcc2ac8f80a1231d2c24f504f99d6356c2148d591046019403782fd266e376c07284851aa64f9c30e95289bb710a46ac8795820e0424a5c46f9885235646758d5b0f2a352437c81092a0d1be66758d5b0f2a352424784291ab2208ca678d4100ca01bc07282dd05fa0bec6a28d471a9a0a2c11d8ddb0b3e09b437286f921a5376e6758d5b0f2a35242148d592a0e04246ed4ceb99d634da808cd491a863e4e17990ca9eaf54546a84ceb9eae10a68088d5b1f26353c21483bd19d53e4e8ab8d4928063e4c6a98247299e3504a528d3d1aaa3ef623681e7080e3ef40079332a023455c6a48f9329ad3ef62038fbc9f2701347c9500f89160bdca784fbd83ce39127d1cd4f1a8a0b84031824708d218546ad848b092235446ab80890776533480881eb1a82533c66993bd0e7e1a4403c4f8f85fe356c2458d510922355ca6683bb0112018c1238469047a09146a18d4705be538c8084e9d9d3a123c6ad82491eaf) (q (ReplayFast.packedGroup 6 0x9a453c4077805e1cd400380150216043c6a980e70812334c205846d20724ef41fb8d5b1aa2167c45f8d4705ce38b4a54818080c300bc39a8007002a043c6a980cf0812334c66f859f0d36137c6a794fd210d00be6aa80070812334c00a802f1a8a1a1c0878d53019603240ab84151306350c3c6823d069646d2017c6870812334c017828d050a00e62008d58805f001c00a810f1aa6039c2048cd31aaa105403c40158812334c6a4802f1a8a0a2400a8d4f09be3554030868729f2356401c914d1aa500e600380e7019603242048cd302ae01e49fe80710f12350c01c83ff0e4d01866aa840919a601dc20a80611aa501de00a8d4f09c2355c6aa840919a635240178d45000e039c3d6874b00c2354c2378555093d01863b580151a9e13846ab8d551a9200bc6a282e10812334c00380e700ba04346a081eb0aae114c6a8853d0a7211f420f84f91ab6466c3008fac802b35240178d4505c21024669828900c21a1c39a9015031601dc11d826d002a0fd203bc409000e53a408840618812334c6a4802f1a8a0a2400380e71aaa103c03c402f800e033c0ad802f1a9e137c34d402f82b6352400380e7019e1024669802f0d0e4ff4a63402f82b6352400380e7019e102466987351a9605b4a588e4702224ef46a18d51051e4ff42ff859f07ee11ec6ad929f210617b46a340079a9a001c03b829f1a9d001e0178d47011e001c6a980771a9e01ac030806f01ae039417d94aa81af018403b8d4f000e354c24794aa805f001c6a980d700ee353c030802f1a8a0b842048cd305120e8402e808721ca40d42cf83bd04de37e4a55426f8812334c030802f1a8a10143d6400781ae01dc6a7806b00c200bc6a282e10812334c14483a100de120400385471046039417d8d47054209bc87242a180ee0a846a7426f8b3e3dfa003c0771a9e0a841378d510112001c030802f1a8a0b841d0826f1aa202242048cd301ae356c03b8d4f09020a2434f82eb1ab2167c3c48d54800f035c030802f1a8a0b842048cd305120e8402e8ffb000e406a175cd5b0c260182150cd4d053f07cc0fb94ba84df356c06b80771a9e01840178d4505c21024669828907423534137919b080a10946ac86e9106e13840fb8d5684df167c01780771a9e01846a680d71a8a0b841d095031a7a138432e40d780c200bc6a282e107421024669828901ae09263748d4c81af030c03b8d4f0812334c030802f1a8a0e842708d551aae11bc23e8d531ab6151c20c87ad1a9a1b546a5816d0626350203bc0770186035a03bc02f1a8a01dc6a9823b00c20b842048cd305120e84a56866c848f11fc2f4423b8b4e091a06bc0d700ce0924239823b1aa1092603b8d5300c200bc6a282e10812334c14483a10b661aa4123c5a50a8e356a11dc0771aa61024669806f204e52b403b8d5300c200bc6a282e10812334c14483a11d9a356c2a382fb0b4a351c81086eb202a1cfc34383f5001246ea06bc0771aa601840178d450812334c69e80d70b3e08ec6ad854708223534144833f04de1b9c80a8fa10d0e35fc00291ba847701840178d4505c20e8411d40d780c200bc6a282e10742035c6ad823b88f61aa206bc0771aa601840178d4505c2102466982890742151c2d28411203a354445f8d4720424054811407787d601840178d4505c210246698289074201bca5f8fa3081611b46ad80771a8e023c17d80e500ce34f484087b101ad01de03b8d4c81af017487d4077805e3514043846d0812334c205806105c20a241d0805d21f607cc175402f80c200bc17e8d5b29ae00bc030807705fa356c309842b1ab101de01782fd1ab60184a6180771a9e16e489f83c921ba38846a54077805e0bf46ad80e300c2102466980770b36350c0c586f080ef1024669828f080100be034806107421024669805d00de01dc6a990271aa202240178d4f01ae11cc1dd8295051e151c6a18d4b1ab647ac723834905ca167c6a68d3d03e619e2017c0771aa601a4037848101ca00bc4118d590b72109489f40d780ee354c03480610812334c03780d71aae120c07288230a8e356c11d84050de2350c8f58dbf106108ee2048cd3295a207206bc40919a652b4239808900ee354c03480610742102466980d70a8e356c172908b0ce642142cf803f23d6350a06bc0610812334c037882301ca12146ad85a105ca422c80e407780c20bfc03b94d31ab101de03080770b6e52aa03bc0771a9e018417f806f29c209ec7c7895080ef09242dc806f091e2542030c40919a6352403b8d5900c2035c6a9823b1a8a0bd42dc8e9c8477035c6a98d4900c201ac037823b048e11c42358d5b1aa20bdc04880e4848f488c11d82ef1a8e0b9c043840919a6352c06b8d53048e3524030806b0542017403790350dca360419e829f1ab60bdc35a80e528f2008a14fcd4905420bbc6a382e701ae354c123840919a60174911808729cd08ee1778d4704760b9c2048cd31a96035c6a982471a92018402e8469091a123c6ab8d5b053e52a40fa8d3c853f021c35386f7053d0bbe2048cd305de0a1480842ef81ae354c1238d4900c201ac150806f1a96109c85083f308d21234243848f1a86355c6a88d5b046e022470782ef1ffa1a2c7fd44279a96035c6a982471a92018403582a100ee35642048cd300ba01bc6a3808705ce40843728ffd0bf2109c0728469091a) (ReplayFast.packedGroup 6 0x182491d45b9864e25ca212c42509de16b61fa8b0b07b62c5a2a3d3730d4910962a9854686170fd418584250aa613bc2a3d34107b62c7a29ec54b105114e631b834088a7152c86f442795fa0c24523442587f60c24204c5e5148d10062a584bd12310fee8cf85e515f90c2e1fa8b0b149650ac185830315fe179452583f50b960fec5928ad108022b8c1ab912506a63edc99b4401965218cc31e879b0e161e8c3b8879d0ec6099418f92bf068a07cc20085fb224910060a38b290c6621442d685ab07d64ccc31284e908f211cc2a584fd16410fee1fa85e116150fd62a9840509da13cc9a0919f15fe50ac276855309e610149a084992172467c1ad83150bbe292c57185cb164a18dc13283fb0bf62c9c2c2894d251a152c7bc83f487f7187c3c586ed0efa0a6420785ac87eb292c5928ae304ca3b3c9f493df0be62c9a1f9c06f0c564f821e4d2f718ad0ece236915e8743079c10b43958b6e4f7a1c8c66307660ec49c18658869700c401a87f325790cfe23c855707e2514427a4313a772410ca2942ef80aa01440ef42eb823a0682160c11d03f2068215ec0ff009f013c05742a18bee0b642458dd6852700d415b82bd05f6336a146c2ad06f20b62143c2a1050e33e414685591a090a36757828d1a110a1e67d8293050e344c2ac8d0e85430a847448ec50ab23b02150c2a105820a1474885591de90b0668085591a750a8674c8eee849317646cf830920bd01ee14a82490c6a2fa48928c590c66330455f83090bb219742a886590c9e193431182a10c821e743d387010e6201ec5ca8337073e04b41038d65040a076c4c48a2d026a32b203dc295049218d45f4912518b22afc3198cc10bb20a8432087a70e621e74380815b061219742a8854f12e224cc311862b098212fc26d85c924fe09dc01b8b9501ca01ec19b839f025a4402150c635052a2fa40ad82490cb219343198cc112e224cc14f8cad09e231f41fe91650bc2170a14fc4b51312509c0a1813f07fe4cf467f4295849242da137c38103b509b625f83ff09cd09ae78e8efb06c639da131c5e11d2635c48b34249849244c46614261a41e0db2124c6330c0244c46604245812212248ed423b84023fca102c32726d5078e99b85f28317164486e415780d235c2069c43d097a0bdc307854b123101de09a8e9f09a101d615685f680df11142fb406188b64a3a01cc37f076900be3269364803703e489a401580a64d6a008c101058a4762005c45b0161001e00a840902f2002c003810b1a920b8c6a6400b802a001c073840919a6002c00880392392006c1248d44802300bc6a4840919a60a240088d448073102400a81e31a7900460178d49001610246698011296900be00a80070812042c0bc401b8036353c2048cd308de11c46ab8d5b0b8233b200dc0151a7a001c204846d08f611e46a991c91ab6006c6ab4011847a001c067840919a609ec0088d49052a35646f685b7040a353a008c007019e01bc08790771aa6356c23685c11a9d002e00a8d3d000e039c2048cd31a9a07cc0058d45067e00ba005c0111a92002c6a6840919a61e346a1803f000e005469e810f1aa607cc073805d27d2351ca75904101a50046005840919a60044147828900ea350c11e8d448023001c073840919a6017400a8d3d1a9a07cc01c90350dca40940308d45067e01dc0088d7e80c3002c2048cd300c200fc6a1823d000e035e067827880c3005469e8d4d03e61024669805d000e039c80d80398016353400a8d3d000e033c0438003001a351c01c8d43047e01d40308687202a01dc7238d4480ef0cfc1354075800e033c2048cd3051209e46a24061800e039c204807119a500e600580151a7a35342048cd3051e00e46a2833f101900e6a92800b802a34f46a681f3000e039c065840919a6055c19e80391a8a035c04380890016351c6a882452796350c0308d53021e062c6a4406182ae021c6a382450112354400380cb2796350c0058003067a005469e8409092601846a4811100ea1a1c80f8d7e80eb1024669828f000e039c068807529be01da0c5c14920024ff206bc33d002a34f40f9800701ce1024669805d0e6640d4368902501ae005469e81f3000e039c2048cd300ba055c0378d532392043c6a08d49202e0e648b08d3f29de526a06bc0151a7a07cc2048cd300ba001c07387330d0e034406580c902ae124c0308d490222352c1a38d711a8600fc14794df210a01de6a784171e9d0186204878719a500e619e80151a7a35340f9800701ce1024669802fa2d23aa41468038802b01dc6a2823b005e001c00a810b1a82039c2048cd300ba01841428d431a9a07a41768733010e351c8ea818b072e035a11dc00729fa00520c5c0771a8a10246698061050a350c00a82c10629018603b8d4500c20cf4017871d000e00540858d4103160d846a681e905da0e520c5c0771a8a00bc80a8061067a3fe46a3801523aa350c6968d4c81af01dc6a28061067a00bc38e8007002a042c6a083611a9a07a41c84077a996018603b80611a8901de00380150216350403b8d4f09c2355c0f5810f1aa611bc6aa855b0812334c20a8d77005e039c02e80d704760ff45508bcb126a062a11dcac317e215cc0c5c2610e65035e0038015021635040878d5300ee353c6aa855b09c235dc6ab802f01ce1024669805d0b3e0fec6a8845304c6)))) (q (q (ReplayFast.packedGroup 6 0xde41c08d0513ee47fc4fa4d438ca20de41c08341025a350c4c489f29a8719441be837907020d043418635025a34144c48c210422350c31e864f259219441be837907020d0434186170ac21e0439893869a870d0468283790c9e0df41c086510d06308410887a50f4e1dcc3988d41873e34fe32d8d3d8a66186c2b04d3b89761e943b98cfda5924a12341c12d13da2d3c09a898917fd0d061be83811a0a0d043419497112a18d431f879d0ea633f409a866b16cd33f61c0837d0cd6280a341cd0506fa0d0409686510c9e33f44c486350c7e1e943b98c510d0650b461c4cfd8ca20df431c8d0513124aec341c3db18890d061c283250c6a0df469e87151ec24fd4341839d19fa1cac876870f0d660d0481882e7237d1a0e1928635070a18e469f83430d061c3c3d3872b1a7534fe103833d025a051c1af817a9a7b0e1431a87290f3a34ee1cd8d378c3218f24acc385064a12ec8ce89590f3a1e9c0f5811519e61c5439890251ec24fd41cd86d5010e0b7c0d586c101ee054429a82168d6f18d41c283251fbe0cdc79086ff0e121c0438587af0f4e1ca495f90490b9a1ada696ca7514ee2e8c4cb4d13861229da684c309135534162a28d0493670a6c4d94d058c9e196a680cb9b1fd2275a67dc6191e4133e68d089ee99db23c46744b4b803200940328b4a99d70c744644ce991922e9c99e4cdf92fa12d41ee88f102361394669d35322c92e9e1de942697470624449c13511252e7e9b688569733062496f904697232ea49d28b4e970f15bc9a784e696f70f245b78c5f292a29a25b6ce6b06c63bda5aecb3d13b204d45d74b4b828a05f20c6c1af03191bee07b830d0df6086a592cfb329192c86074911095b311ac37041b5836a1b2c3638fbf1f96449a534ce9f1a2d260e7df898293ab3fbc96149b385fe0b524c1d495208e2dba4b9c0eb013125461c293f4876f07cc1db491993fe13b450248f78c5a0d3a44cc32b10ad1a4e7128df11b361a4c74a4897a9ee0d5244ac64f0dd5224e7e085fe908b08344fd81351849207625e854b103920de323941f09cd0bb617682e91d8d20c64c4882f92fa1eaa40ed18322b21392140cf5f05020bf49d9480585be43523d9c62f22411ade9fa836521da1adc81047b18a9e472a3d6c12703491d0e2eb87428f5704fc0a180368a8f07942a3479583ca4f023c7c0f91f791e2e220946c8f130de4a0d422986fe08a23c3c08728511d7e079940a8e7b0dfc8ef418d83de063239cc28923c11cde0878484852b154c14a47278b1650c2391c0e927f11c7601d94128df306ac9dd46f786ae4f4215ec1cd05790b060de82c08de3020c9f741a783fe069a376c10328911ba61be937e8dcf0ca494046e5a426258a362c0ff22d519e620f91028ce70154393454781d651ea29fc27d04f60cf416e903c8a771714201449d88fe41e2109c53b0ed61b42106c213093a083433982070dda14fa106d131173e151c5b6820d0ce71b94362449d8ce619e45d39131173e1b9c5c884ef0a8e2db424b86e527ae1ba43d18a690cfe4c5a109c679174e44c45cf86e7172213bc2a38b6d093a084c37285648ddb151c5b686730cf22e9c8988b9f0dce2e4427786e50d8a08444ea8ad90c821e7438a86ed0c4e12c45cc85231e6e361c5ae8183070e0d9a376c679174e44c45cf86e7172213bc33985470c821e743a98b6d0dca1b1410889d5099a04b47ff8b868dcb19cc33c8ba722622e7c3738b9109de12b229fc6730cf22e9c8988b9f0dce2e442778893112e42ec3af853f095a1b1633c8ba722622e7c3738b9109de1b142b2453fa2622e7c2a38b6d042227543728b870ce619e45d39131173e1b9c5c884ef0a8e2db4374879d0f461e943d387530cfe1dcc398855d15b23ffc534812d0612345c30f853f07351ba63398679174e44c45cf86e7247e2e42372d131173e1b1624c86c516f51b7e1088d2a8ce719cc33cc65f170e19e47bb8ad88cf3151c5b69131173e275410886790c8a29a41848d2b093217945bd4679a2622e7c32f91a116f613b43738b908a8f151c3728b7b0cf22e441ec8b868cf3151c8988b9f09de1b7a2a3cb870dd22e9c33c86e9174e151c4ea853d17322b648988b9f0cc6452494a8b908dd7152c32d430b8cc60c2a374c54713aa2e1c35cc52f06fe46922a3cb870a8e14cc41445478dd21e743bb9131173e157424c919f16f62e9c35c88cf0c6a2e8c5a5835702b6151a374c6e71722198c0d4889511321d8c56c837d1f4e14845cc84b1105214cc2a8854f09fe4e540c48b5d270a3fac1da46e787c22e1a372d131173e13cc36fd19f174d1b161ed8b868d7348b41ed8b7a8d5347cc1b646a78af2139a34fc275049d1a6e29390d88d1712c468b84ff025a4be2339c673174d19e61ed92ae8ce71764534466d826a13422ffc1350369121624284aa8bf34b0422380e50a9b15349a845e98c02458a2d6c58b0b1e0afa212c12506610f1ea3983c688130ad412743fb8c023c2a1fac32106710e4618490aa86170e4432d429987ea0c2c21282990b590d167ee8340853310248cf83fb21720d6c32183150bbe172c2a985e5159a2b7c5888265242e26cc14c839b12720e142ad8f0b15de0e546e284a31d9d0a661328637063e212442285530e521cac38086ed0e1e0cdc14c940d068a04b40368aef028e05e49798f0b0572) (ReplayFast.packedGroup 6 0x4bc1c089950e3e174c436c1b713a51fae38f856d0c9e06243d685cb26da06dc44c8659266e4b0a3d6c4b10c821c86493879c8e3f04bc1a0838113860b1c5a2837d1a0a2cfc5a4821109de12cc2ec8a568afb1eb40d1922b01c2080498988970805082e99e80370b262322097c12d0ca22624682889506fa0e04097856d06420d0431c864f0afa313c484890d14022eec0c4820b257606dc5498c530ba618cc31e879d0e2a1d8c1c9c369072622ca105c37d025e0d042be8bbb0ada2254627838114020624486890906f2082c257862118aa161438f8631077e4cf41f293d50ade461a38fd11710da369414d85cb23023f1c31d420b86fa04bc1c0857d06822eec0ad856d112a313c50081891a0a31441bc864f0fd64cbc0d289270eee1e7410587190ece13fc299865718aa18044678c52872710d414d911718a9082e0c4890712160c849d1836905d24b242ae855f01f2082c0d883930e3e1c8481290bb0f2e11ac6ae8c4508b63862493c76325951fae2c28c548afb0df444a8381025e04d450184b11a0a525c2b683210fd609442be85cb12b515f68b3859d140e15f431986288fd70df444a8381025e04d45018d05292e15b482287070eae19aa163c12d1a89098e56c8938825f098c09a8d050ca204b409789890ada0d0432782c704a2411438387090e021dcc3d387290fd6286c9648926943734144998961156e06dc65a89b38c66174c31e492784224c723f5c13517c229d43f3c21112710b1e09782c70f8317848b342c784c604d4096812f0ca2262416385cb1b4a2aec2e98cba858f19444c48d05058e0f6c55442c7858e1cac3cf863d0c660f6c64943658556445a163c93904220f6c648426387021944096812f1312098c1ed8a1a84c704bc1318d0507020f6c50e41b78bc206da131c379112a0e0432783652866068c277856d068218e41be8263132e0d7c73983631df20b1c16193e90f7b3adc78282831db9098e09784ef06ca1f9c1c0815b0fd6098c4d386331fd9098e1c087bd0f820ff4352862f0982098a3f5c12f09de0d9449387e786f222541c0864f2866068c32d854f0cb215b41a0812d0fd61f9c4f1815b134626cc2598207073205e403e902b01ca0bec5b64365826e13bc097856d06820e0463a87c10f7a265c69b85cb06ca06dc4d34365864218cc31f879d0f4e1c0438a873106ca411269bc4ef06421904912879d0f4e1c54398836586ca20141cd4c7589de04bc1a088950702249c4f189b30c821e943d382910ee61cc42ae861b073526ce44a83810fce1fac2e585d3036e28ba493c5d925290a4632792c8836f4db42c19330825f0e040978135036e22542b68321052228442eb922504a2249c44a83810c7228c44afc5e71b49249e1c0892714610a460978135036e0a444ad49278c9e46a2148c5d7070217644ce412f8ca204b44c48381025e283c2eb8291036e19043d28773070219440968989025e283c327942c896719043d287730c9e4ec2097c291036e2254328812d1312193c108812f18e6175c32087a50ee64ec2097c1b70ada0a44108812f0266194409689890c9e06246a483870712257c2eb892b124e196c2998ad909660e7c6a5917a92bf08441908641244a1e743d382510d921c54398917b06d20e7c04989b28523194409689890ada341444a83810522257c65681891449257e6828651025a26241c08c75036e225409a8a2d0ba2256e0ec864092471d4c33545d18bba2692148cd050ca204b44c4838118ea06dc44a856d0c9e0a4409a8a2d0962196c29984ff0eca3efc3cf90450c82174412885cb1a850a462b688951a0a19440968989070206dc63a83210c9e32b432d8533156e1774320879d0e2a1d8c1b48501053610d411cd117196d06de328812d131215b4682889507020a4463a84f1195a28940c481b727461c54394839b06122ada0dbc2910ca204b44c483811a0a31d42788a25025e04cc2b68895195a06244b083410c724ae40ad936906f2193c1c394330cb2068c0db820703620e640bc8d6f1ada041c81541b7912a34141c08cad12b6257c51281890c9e196c29984b3064206dc0498923073e1ca438087150ec608e2491c64f0cb614cc1c08d05144a225465681891a6e460438b87190f3e1d9c4914d3785fe0a6c16a8251208a1bfc3848fcb0f4e248e27f86211a6d12ce19086cb0d8e3efc7e587af0473411427f8369096608e46e342918ca204b44c48895070215b4190864f09de13cc5078c73124e04cc10881891a920e1c1c4865b0a662b641cf8d4b22f6248c36586c70c423efc3cf87af0c7a41141b4829121a9352e17f85330702283c44a8c7303120c84049861b0ac21ddc3808715208a4e3c1b44ad984221ca439786c90ec61dcc8bd85010ac203bc56c4d49a74e0e726a3c61b0ac9351632889889a87459c51a456d825a19444c4856c96af175c8e3456d9a8619441be837907021a0c44a8d050c9e15b45ac89c516ae2d5425884cb0ea61ddc67e456d86f20e046a188950ada04d44fa84b1133217648fe86408adb0de41c0865106fa1a0c6a18379070227cc6828c2104222a1c2ec856d1271350e1bc8381025a19444c48d051a8e4d241bc83db18290d06682838106f20d046a18d451a8f13bc4fb813516b135166a1865106fa0de41c083410d0634143278d45026a34ec5ac4d45912a)) (q (ReplayFast.packedGroup 6 0x411c38487a706820e4e279929c8683083c12a812f112a0e0432885a907261adc311834107ba12d43ee87df0ac627721a0d0470e0e1b343288fc307ba24b449783411791188e107812f04aa0e4c82387070d9a16a444a83810d5a3f0c31146ad825e083c2d483930702496412a86b7208e1c243d387e50fc2283c4f081b7144e26cc4d046238c9e496482387070ee6288c10886199a7e46b22b1d42724d6158c1de86e726a50e4e44a837d070216a41078255025e193c1c983dd07c230da1c9d259208e1bfc3d78fcb0642313c5008189072516a61078255025e341444a837d0b5230f462c83dd18a2185e25892fd208d16a66828933041e09540978895208e1c243d385a90c2e062463e89710d6e2fa40db8cc113662afa30bc20f025e095482387090f4e3414499838114261fc435b89e5036e28d44d989a48b5316a4107812f04aa411c37f87af064225446828933112a31f44b8807b17d23c840db92c48b53083c0978255208e1bfc3d791811f96341432785a90536196c2998501086a445c64345a9841e04bc12a90470dfe3f2c682864f07ba0f6c648856d89624b2a12ac56d06f2341412a857d87c230622b6c20f06f2341412a812f184248a49a484b387b6306212ac3790702083c09782550ada12cc27789f3042215f45d78635063e33ec905457d8ada0e041bc8255025e083c25984ef13e615f46118633150e174c18490528afb0de412a812f041e34142b684b309de239447481b7269112ce1c08379245227cc10884b28adb09541bc820f025e0df492c8bfe89ff0ef49a9425586f2083c097837d04aa13fc2b691a3175115b61bc812f041e19441be825509fe236c46b856d180a18cc4778ceb131204fc0a188f08adb19441be837904aa236c46b829e8ac72624a1383bd0f5513fe2798bfb07b22ff212ac3790702083c097865104aa13fc27989ef07b227c227fc7d30fae262409f814309fe1e743808337063e33b44ec44ff8fa61f5c31f84bb0c66276414f89f884ab083c097821104aa12ce259839f20da1ca43118fc48967186410886410f4a1dcc6a3425589e612cc328898906f213cc09f897d0422083c097825505fe482c1ee805709fd0956279897d0422095227fcced175512ce1bc8d9d11b9095625a865113120de4107812f0ada0954214c1bb060f024c09f8379265619cc3d591ed05a909563658fbf1baa0f745d5420f825e34141bc837d0ca2193c183820f16b22d3c12a8b55131210a42798b5107b22d4a214c87310de15b469d8b3c86cf14cc942425589de1de467e420f860e341444a8381025e0de4328820f04aa2e545c684b1031218e426787510eb23f2c367917909fe06e421a853301262e0c2338367085206946e68b7309e236242168cdc885313040aa84e486cf5234260811b09c909561838d05112a083c5ca8189111a0df45b489330ca212d44c4813f028609541b3870d0e521e742148ce916920c948248a648853223449988f086cf1c543b193f506ce2d2431387d110b909564468933070a15b45a4420f9a0a22541c0837d041e09542148b7509e616a2214c3d917010956183889506fa083c5b382111a0a04bc5c588970ef2159430b84b2841f0c1c1be812f0c9e06242b182112592083c5b284ef0f71083e327837d06f204bc18388950702158c108887910ea083c0c48651096a262409f81a50ada4cac3d586731fde15f4273941f02ce39cc7288e5719e213cc12a8429281115f61be88790ca2262443a856d06f24cac3d5864f0cb243bc9b6456d828612d4a138ce9077a18b44ea87aa8ac73fa436586cf0d9a1d543c0872f099235045b292c90abe13cc98344c989de345a183cd050702274418384f309de27244e683d913950c1e1c08379138a0df468289d1132a1f1c3e5830709921e747b289b310da2722264c65106fa0e040978379138a22544e783070f8e1f2c3a98d17139a0d064c49427053e050c1de8cdf19d10c1e4e389950c72270c1af8635070a12ec3cd87a70e161cc48c2839b05060a2c75b859b1e5904ee08290bc825f0b1c6828381025e0df409d8823111a21e444287cb042213bc259413b86f20e0444a871f09920c1c6828639058e04bc5b9837d025a056c09d820702f216a46b78563139a27244e8899503b23d9209dc71f02b60de41c08895060e341431c82c7025e2dcc1be856d06821c8432785a9027648da183c1a5025200cc2be413b8312392c70d8175022a053467b86b31f4200f4356868d02761fac18387ad16c10c1e0c483070f5a2dda183c189060e01cc3d6c5dd0f590c1e07a83070dbd1fae01e8a5b14ca336403880f50dbd1c860978d050c720b1c5b98381139227442eb84b28b532d9c5ca89cf16ea298c10885dd096513260968d0507020df4264806500ce3e5c0bc44c98e3e0b1c6828895070204bc1be856d0c9e1fac44b85a9171a274453284c903121c844d981b7173916a60ad84ef16ca273453086590cb617ec4ad84af0c4a188448384e70d4a1e8c1f58b8f0ee2174c2d4495b8a6608440c484ff07221da2483c4af0c421a9431e85d3171d225e5ca84ef17151fae1638d05025e22541c08897171a27443f58b94912f1c7c1638381025e0df4483889716ca273453082110966174c0db8b8e920f1c7c44a8381025e0df45b389cf14c6084425985d3036e2e5a44bc7eb12b6) (q (ReplayFast.packedGroup 6 0xde40d282c3060e22540db8c1f195e2ad4108864f25ee17745ef41b7826e0c1c10888950c9e0de4148813525ee0f248d6938d0e021ca40db839c87932ec45448309242d04de44a8d050702193c3288379034a0b0c1838291026e33046148abf145a32b49c686ff0e16503497b8be8826f193c32882c3026e27dc61084b1026a4bdc99192fd066d04de32783c9144a28d4258813725ee279482389a50dfe1c2ca0641378fde1fb4190813702624bdc4f28637070a2694a06870d0e1e1c0438a87930e56499c7b085810afe19c437a91b307350f263278189079232d497b8be127521c5c55b870f28190c1e14881a5025e341444a838106f20df4328864f060e300c62c8a0518ca0b0c62883c9a71a04d425892fc860f0c1c44a837d0c9e19441bc8381034a04bc62f82c3189e30045018291234230ec276938d0e0e1dcca16430786fa04bc18383c918ae0f8462643c98c9e19441be8379025e069418382c307920694183837d0c9e19441bc82c318aa0c1c327865106f20e040d282c306fa3c2c44a943303464bcc32d8bff025e1a0c0c48909121a18240728bbb18a62a4c9ef82652342161461c84991cb63cc40818e3f1ad2505c6e08693a1ce5232341ca0b05862802183cd0506fa0e0414883790c9e0c1c27686830d6e1a4c8d089188d6f46845fd469383122e8c9c6855726021bfa341c37d025e3e541c08a0b0312131c32792c923a2260c3b2430785220694097889507020de41be83070d063e540c48a0a8d07193c1be8381112a0694148865106f21a0c0978307031246844ff84990cd61d4c3bb92c90ab91a0e97b8682860f131c328864f060e1c3434992f716f63e52349c4b10d060c845348135026e04c49648a0713b61f648e886370eca266c3bf82650b0219d62bf86748d0727b43418b910c33244468b43078962249a148c1a51a0a22541c0837906fa1944327829105860c1c5b28b6716d2119c8d08b61093213b430c88c723a11866299924a860f193c32883790702069414882c31a0a22541be83070c310b0e1618644860f193c18392f714ae29945318a590422062412a43078c9e4bdca3e830685874bdc25a883705864cac349430786121adc1838729073e0e6c108838516910c1e38a8307172a2d240c48950860f0c24108839f0e5a1cbc33f877323420c1c24c86e78c3e4b942b0430796ea062418346b796b22d5410891a116a20e4e27683928d2710849a9461986f20e044e281a513a60a44327899506124bdc4e185e3870a44bca0645dd870a393ca06446796ce271c0c48b4e860f27241088306858712d4161436592a222e4a06430796a22d8412a8b408523341444a8381025e0de41be86510522275c5b78ba104220c1c3bb856109322df41ed8b88860f2d7c4eb8b9b03122dbc5d082110d921d8c68091d1025a26245c9429f87c22dca0d2c1a5053d0b1e10081a2853f193c32c86010419083e38b87190eaa1b343b38d170bfe155c8e841a586fa04bc10781a50c9e19643008c68834b3414097820f034a0de432882c708ce12d41b28c3111f223f4108829f176a3754905870705fe1b340dd830713110a7e107812f06f20d9423388f911fa0a7a1b2c467058e34140978895041e06941b28933130e33140c48563053e2fd22b1cdd51fa62542233c2c71a0a04bc44a820f034a0de42338c311856309c10885630e520e7c1848a8c8ac712c43a984ce88cf193c82386ff0e0e3f2c3668341031233141b2c211208e1c1c3b9864f0c310d068a98cc522264b2a163c12f041e06943278135058e19643008cbe8597262465c42c38c8e507c2724255870a1c4c4a841b7870a344a0d2c89507020694097820f146506960978d050702193c1a0864f070204bc12a81a50bc61ffc3fd81b6834b193c1be8379070204bc44a81a504aa158c3ee85dd13fa1ffc50c849902b60a7c515919114d204b42c189ab1a124cbc1c98207147a28841f282cb05860f547bc8365006d0b0e2c183e5067a1944349846705860b341ea935b269a09d472642cb8596465c2fb462382f201fc08381091e25177632792f704a90a7e328829e8ac74bdc4eb43938612126469542558c9e0e04682812f04aa0d0673d8a3884ab193c1c0812f04aa39ec4eb42558c9e0df41bc8381025e069410789eb04aa27f44f583851a123a2c128916684ab0e0409785cb0c9e0df41bc81a513fa0e14684868507360a6c39685e1147a510c33f8a190bf6126430f420f8c9e39ea0d2ce7b141504be682838106fa04bc10782550682158c0d28a05071a266a0d2c341041e0954097839303490e361c68f64834b158c1a08255041e04bc682889507020de41be8c59031206942ee8a96834b245c62c8933080a0c8431c86510c9e069431192bb053e2efc356c6351e41188e32790470c461bfc3108fcb2595069663086330c720694311cfe5208d069620292bb096a262409f81a50ba2139ca0f81671cde103c67845d1877a1ec420145a9a84e13fc93545638682083c12a8321025e225432790470dfe3f2c2b183930b523c84310807b03124b2a2d4c5d706810e4e82387090f4e0e4a2b1c20f025e095482387090f4e0d0468283810ac616a47b29259134116a62e88a2509e219022b1c20f025e09541a0805b0d6e0c8468283810ca2158c3f885d113ca3c84319829f1469158e107812f04aa) (ReplayFast.packedGroup 6 0x3c3c77e8f3308e203ec0f98df6829b0534236805f0d76409439f93bd1dfe3c4479a83c981f6544a174c4050b3e0ba41e4853f8d761cfca2c43c98a6a16f419e80c5009608f4032901728b6158c6e742e98a6a16f413b859f067a05240628423080a012c11e80651d4a38140ba83d107b614fc2b18e7f079207b480b86bb0e7e3cf423582e887930244245844b11320f22174c1151e86019479e82e91e8a12440fe91750bba03bc6d6456387a2023442b8129269914fe0a3808f11320d3a174c4fb0aaa1b920a4c0c508463df420281e705d215b419e814923e6167c29f87970d76409439f86d50ac63d0c88381a9036236b4164867a8ac7167ca2c453f9c0a11b43414149880a3df421182e90ada081c0a380c50a7e0524a88817a829310147be842305d215b429f91eb0b3e0cf407c81e7018a012c0328563022a1e5c35d873f02921776a2c8efd1e663cf42358df68a7f10147be842305d215b419e80f903ce0314025806505ba0bf417a85dd0ac6052429f81151e9a3d0c7818f3b08e637da2b6c0f903ce017c11e93e90f1a09e46d582dd05fa167c2ee853f1e863c0c79d8f5908da021ca5993ae8a7f03e40f3805f0ab61e3c77e8f331e8e021c1cc847120164802174c1e7018a108c7be823d1c123d0408a82e927d21e3413c8f011e2a0b7417e808701ee401423d8f5485d33df420284231e8203147048cf30d761cfc9de8f49009601940a4c23d26b60cac1df859907b606741c986312766131494740c59efa03140b98f2a818b031408e81130ada19c40f385ef067a108c2028149204a1b541748f431cfe156c8838547035236b407e83db009d0ba608981e7067a052435d873f01f2047411e846d20c647cc733853e818b019411e93cb0ce217bc19e856d08463df4202885701aa47ac2cf80c51e823d242398682818b0314040808d02e619c42f7833d0ada108c07c86751e45031606a91eb0b3e023c33885ef067a15b42118405018a0ba4341c3f70e763e84a4942e99dfa0ba4799467583ce11b43c7903d02323a122eec5dd1e1d19c60b381731c5517be211823d00ca36ac0b38f670d49177678a878f1e3115b60b881731d41158e7008e0d1c1238146fa82e30f1d14d62118d60892b11948b5422f80ea122c8c54111845e0442228c6f926de0b2a214c593055617ca1bac379055a0b5a130c26106e90f26034803704f613146b2439389164cdc6e484c52769067604893e923e64cf42f7914b08a2339c095c19d098a04aa1c4c08f1d790e1e06680e109550d166698f9886834d0449e826881af035c03f4307897a139216ac6592706196a161c2c303ad0b2e01e80f100e10b0e70881a68523021c16f903484d30a6459142679a66428c9de42638cc600e2129c2ad276506d62458dc8834b150c6c2413783063522099c2ab0b26093a097c38106f2194409781a505220c1c099813713fa28ec19082531456262409690470dfe1c2c3d781b513d618dc1c289511ec20d0c8c290ed04ce09a483f4253912a04cc1c0812f026e28cc2588d051472094c3ab8a2107b6464426542538e0e0a440998379070204bc09b89fd064206945108a3d066a06de12881879b4a0f6c2f341379a0a04bc44a8133060e0a440d28379026e30c43288187197206dc09682ca836f33140c48563036a2fd20c3ccc50312193c2638135271a1bfc3838fcb0d9a0d0209bc12f112a04cc183829106f2084409b81b7030e3a5c56041b7836e06241838211025e04cc1bc8a8d1d2e0a441838379036e06240978133026e04d410881a51baa0cdc19d8bb5063a094499287590e621b3c1cf81bb05fe024c16a91f3258506de1488137060e0844097889502660de432785ff0d961b1c7df8fcb0ada061e9c68c2a826f04dc0c38379026604bc14881a5036e0c7c0da8bb4836f19444c4812d096a0de4099812f11fa23e41838211052206940da8337176a1c1c90586cd05fe10a20c3c1a502660c1c108812f112a0a441908187198e2b040da8bef0c6e09941c28344836b0f742d4418785220c1c0c482110ca2193c32d8533250606d209bc307042204bc44a813305220de43278cb312d6309c55e81891a920e241c3826282670c1c14881a51a0a22541c0837906fa194432782c3026e06dc1e482110726191c32285cb092a308c54388e725ee2ebc18f863704ca0d1432c85350bf6061c49c82650c6e0c7c394872b0e021c3c3be8dd524ce16ac09982530ce90d161a2839c8a6b50cc32c865b03464f7c2998e3f036a05b40ba8db11e6204cc7098cef1cb651148008e5c892b193c1bc8381112a069414883070ca20b0c09b81b707920e4c97b8211031235241c3838904aa34b445a82638cb614cc0da813304c50e4e1088ba3026a12c497e81350422375497b8a6d23420e4c5d543c9860e0e043278379034a4bdc24a83c9234227721e4c5350bba0f2467c45dda342285229ad1a11339125632792f7036e0c1c09b83810ca20de40d282c3052217744cc87bf1342269c4cb8321070a13b4338863714d21c343948777230a0d0c098839b073a09a40a885350929177632792f7060e04dc1c0865106f2069416185dd09da19c43bb942c8ce304dc2768923036d177651389f3079227820dbc307112a0e043278379034a06dc4fa8a2f13464bdc4f183c9870a5034387872b1fc106de09b864f0ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2a3f9c01919fd1fc600c9026802b006400a47ef80324f2a0c8c01903211fb600c902a8fd7006497d47e5803251aa3f0c01926991f7e00c88f08fbb006491047d980324fc23e9c019256d1f4600c93948f9b00649c147cb80324a9a3e3c01924751efe00c935a8f7300649b147b180324cf23d6c01925491eae00c92aa8f2f0064949478d80321fca3c1c01921811dfe00c88568efb0064850477980324772345c01922e9039600c80e4806f006401b44b9803212e232bc39b05360bfc42d44eb844e4fb2264d40f0cb112ee2c5937a874702ac16c4339a87615bc2f4421d825e194a10cc2ad24fa01d2095c32f02aa04aa06ed36120d5036e2f3859c81b300640a493cf006d032e00c90d680d718049d540698a42194a033c6010cad01962a5924a80b73f8c2b24025821645b200cd1f70f06009400c80ca804b4ce400cc019127e47dc4be801900d2016c0128e71115100964949369239a01a443d925f0fba08941bf84bb0f3a1d8c3a9805b0a6613ac496868b0a5e249200cc4eb23ee00940348357126625f400c889b110221a48ff8886803301a40338065003225b44bb806b0e0e1d5c06c812d026a1fec112817881b34c944b6406b804a01a41ab801911a20c7c4b680dd01b64e9443187fb00d6411c19c88f904a2449401487c10c1d01ae00c802500d20d5c468896d274a1fec1129218803300940348357003247dc49980d9283a01ac4ab894709de497c42740d9916e22bc277925f0a5e1f32035d1f700320094034835712661e74380875301b20864822806b04a218d431987c111890366499806900ce019406c852f044a250c0bc812d0991086647288df09de497c29787d280d71e743b1870100d2481c499806b00ce0194823812d02f2139c1038225095e412c9c887e0804b25f403480670ef208945a5401992fa0864034806700ca009400c8663043a05141d18178843b019c10c8b4a81b3036401284eb034201a40358067273e3c5a10cc0690cc63eea05bc21d016e0862283c5070cb51d461bd912a8e4311b41f8418f89f2063a065c3db104101a6065806900ce0d5431790ce8d5b0c7c356471f870202ac16d40cb8e3e032a352d10b0e45032e1af877d019624cc3bf87210ea201ac034806700ca13a43bc86a50a66081c096888109ce366445b8635063e375479087070b961dcc21984930ac1032e06c80cb00ce0194352817f028208ca3bec97d0ef91dfe39090b912da0194033817f0d4a05043db8f968e4342e4390889b0efe24cc263877c8eff1dfc3c64793870a0e723c6c4ef00d6019c27486a50a6604b446a477f840e1de2390c06700ca1c84096817c8efb019c032877c8e431c8485c84c700d601a40338065239a14cc3bf817f1696081c113893309ce36644688dd50e0e1c043b9931e8eff473492c854512651df63c6817e8ea31d443bcc06700ca05fa3a8d0b9127e019c032877d12521d449b4887b24c605f23a8c75100b622a48fb90b9127e1df4103872126d221ec25d87a70e62335c1cf825105fe1de23bec20700b61dfc454877d0d491e361138b4a8eff01aca13477d825a42e449f86350e4201a4032887b063e3c84905904d26711de6034806510351d4603380691b3201ac2a291868e43205438f891f0bb213ac48791cd0a8a24cc4be929512111c7e8fb87828e2718042e446f5851e3442372c05725b11ade318836b280d1a96032806702f91a0e2f885f705f6501a33dc32506422d2233ad1f31c7119c694892208bdf439c26a86728bbb162411e859c8b870e149d091f513650126024807e8adb15b46db45bf811a46622b6cd7b036206ac6b3456b9b4206c475040d7825e0b6a062c065009608f4062807f01ae032406791eb0ad616fc1de93748ad708f402580c501ae01fc06480650792012c062823d02b6035a2b1d333001e391229fc083011235d2244c50b09124d3a29ad1bd207d0f2627391650c5e0ba21d3c087010602246ca43938612264a174d0dd26e90b360429066833b06a47c2414d8c62052626284c3006d031621780c5104608f40328149074e36aa0a4c23d00ca10bc06288230292108c6b083c910ad0526211814d047a10bc0328148829b10bc0628823084608f4032814d04f236ac17e82e8829b054c42b41499ece139a062cf7d0292031471b8f7d02de3caa062c23d07264cdc2cf819d059a101421180c5029205342368535011a022c29f8dbb1c66389c70e8d632a1a03ec02081af101514fe17e815b1c8d14d61c982fd1c8e08f40328857266e0f262de932e872708f403283930a6a09ec06a83a78b324cc21c9cdab08460ba62cc85c2859b0b341df823d0a6a47cc13d80e307b64ecc22642cd877e012c032823d26b6024417e8e47267a0f6c1c9419d8f1a0bd42118d39033a0e9c0b5937309cd06763c68107217e0b3417a8d3906ae20aa0a6ce3102de3c8a0a4c0c508463df4202823d029205349f4878d04f236ac17e819d1d4a05d4791419d8b3e017c0ce846d0a7e0fdc81982e91bde37d41e48e0085d3511475181751e3906767048f391eaa511423d91bc829b03142118f7d080a012c11e8065067a05347048f4128b61aec1e883db0e7e4ef47a4809126b622640ce83931ac24ecc775827a829b0cf42118405047a0194174856b23e609ec99b80d501c60f441ed93b310ae1134089814d1e8e) (ReplayFast.packedGroup 6 0x2f3a07dd26117ca084446588cd124e19046af87a50f4e1dcc3988565250a0e7c23780fb03ee0b8c350869525061b02415c02717b5189e898802715d6009c5ed8bf31fae2f942778bc3124e0834320924324521e9c313812d0e6220ac91246818d0218f2410d045176120165e284f317ad1b06320879d0d924a1c83e81ba888326fc09a8b26804f083418f89270c6a009c790812d100a1b044df81350881201680386c18d82009c1068635124e18f43ce87010f361c2c4cc8b048d83009c10682b9166a26fc9308b270cfb0f8458e44419b7a2c9a095c08f0116360a013c441004e18d4493820d063e0f844108f21025619f436088448cfb18d431e87a70e621e6c385879d0e2a1c04a2b831f1e4201141c28f61073619f440246c186f21a6a095c635124e208431e87a70e621e74364820d28ae094418f8f2108820f840958135196e3f64829838505fe30941bc82db012602a48bd818307aa1eaa095c635124e208431e879b0e161e7438a820d063e009c790844107c228a451b84ef025627ec1c28951249a47fc360412b804e110410683e1145228dc18f89270c6a3c844b4812d23fe04ac51848218882083401383e1063e18d44938a0910f63152220c027104218d4493863d0f3a1c04220820c9043208431a89270c7a1e743808a989043009c0978a1f194618d462589270c7a1e74106945704a21c046ea812d004e18e482982ff05b6349c362933e8883287c9d28c94804f18d449380270c7a1e743d387010e621104410820c8883401c0138635124e18f43ce87a70e621c541c08fd719463254106945704a2496c8ff8c9d1e6e306a013d131124e3f5c62a8c6309de18d431d8c4b232a12c40138c5c825712f4290812b120e4a442208ad88f2726dc5918af304221e4a21ecd6f1a15034e1289456804f14bc7d480ab025e153421e84bd07aa3cdc069854b1b0e009c98a80cf2242245c33983a2804f02ac097843d1e6e0664255802707ca096442740d38a9610f48f3865d01a6183c17d885a909b17844264af98b06053256cc3e5006d2b0e1c28fe0957b03d40394aa59ade455c16d4aa3870a25440d59188953336f493c820c9333249c52989990cf92a5e2c188c88cfb18d4933867d05064afa546cfff14cf1c7c01283a2945b0b6492382da944709945b5484f8f7e146a360c6c1068519de2a8884e84af19dc12b45c3814203922c3c5830b0d0d2e31985c2805b00b41a549f9817e27e214ec46f0539275607c89d4876703c41d94a1b8bc24b32275c52909d508661bc82188f1714843c5453f810a14fa150c2a10be5283e02e901a940f037c9c2476d83e21db22fcc4bd0bf127e605e910493e303dca76401b83d6006a14ec1eb05392756236911c935724f49a047e5a19a1f923e9d2a90fa526661c28af8927b4d1c49e84f31645261e31883c309aa4e2a314c4b10c51213642692d125990c6e167831a92ef17342ec89a6924f249c1ed8976930719a482a497d94ca13bc53049778bb22ac24b6cddf282e35f471f496b858605e24add271171d255e5f884ef17c5251e1bb87d2927f0e0449f494382aa161a46bc8d705a524fe38f82db014e4dc2499c1570b9a2f32461c525118524b607f82d6925306241b445ef840217ba208cd1f1a42104478f49278bae1764552492595be335c5664205840a0d52491c101009d247e9d991171233181c22542f5a3e60bd248bc7c703c1244601b890f8fbe437247cc5d911f11ffe43687ff0cb1242612184dd06a91ffe17e835482af055c1ed882307be0f443d889090b961ffa484c90902ae0f6c48748f38bb223ca487c5cd194d24260ab88230b96160c1fe932f1d2609d43bf48c789824de20abc8e90bae17642c1932f153a208c2e583e507aa231c3d881570e4e2a92483c54b22b508ae294822a91fb052428947ff8ffe369247cc5cd14cd237e01a88de916b17642e688b5158523ce2e68a9891e3166417448df8066237a477c0cf22d50bd613d82f505a523a62eb8aa291cb161499741e3a3e6078a46fc8230efd1ffe41185cb0b0a4cbc3ff863107be4d14837942f091617ca46ec27b266e218246dd0e702f9235e92e82d691ab0f9c468c7b11191231631688c4918f208c2e5878d87aa1e32462d2eb0b3904ee0be813b02f5161e2c38344846703440708232916f0c9c45b48b98a3a194a45bc6a9258522d62778ab88a9b12f42a6424d849a17d2457c4b90fc122a609782d88f0750e43c143e38a560f8c26c83d3105d0f8e1f184b88b8f18ac26f85c69137124417b80e490670d5c419416182c20f221a8c32b06a1226613a85c6912f12443f5460b8c1a182c07248958f620ba23f9c4bf0fe5221e22485f0910b0e04440c0ab0a5e077243dc1351e41121e3018dd9090e458a43ad22b06a921ce479850290df0d5c185486da5e21962434c0cf1f15218e327865890af180432e419383261f42427c54f01c90b5633182d4906f0dfc29692ac9057094440a4821a4ce3754128812d1029206e22285e8902b3ffc934871e87470e041d1480ba1920b4a2f7c57903420cbc9504019803217ba1c4c019071116fe00c85be879300641e4414d803205320a4c01902910ba600c82e88ce30064338420b8032082a339c0190ce50b5600c82d48fff00645cf47fb803222622fcc0190bf10c2e00c830a848b0064122434b8032)) (q (ReplayFast.packedGroup 6 0x1c040ba93dd162d008631c8da50bce05d403b9131004233642988fa6804344c40ba8da50c72179c03b866d0a620082191cb7f050f19ac5c0417587ba1edc1918805064605d403b837d07ce2ec49f482870f6e347c31a863d0f3a1c0431c8d451baa16146d2812d0bce464c66e432382ea01dc1be83e717624fa43db84a3050e0c8c68f86410f3a1e8c3d287010e821dcc20e8bd7178a277c24c8bdb055a2eb41c68713208910760ba807706fa0f9c5d893e90f6e0a1c19185af063e347c320879d0e2a0df431c83e717620a6c20e8a0d18de369415685e718120da40c48cd918d5107668f86410f3a1c0493387a30e82128c24c841b083a0fac036828510551c4e2b2841d03620a3c1428d8f28c63b3a2d7c287063e347c320879d0e2a05d403b837d0c720f9c5d887b7143a328c14d8da5055a179c60c83690312336464c428796861edc5fa817500ee0df431c83e717624fa43db84a30b5e347c31a863d0f4a1dcc3d1874106462dc495a87110e86159420e853307d6081c03682870bce1654389820c8b5f1edc5c143238b5e2a742798a7302ea297c2d787b700ee1ef41888d1f0c6a18f43d287730f3a1c0425184c71baa2a744cf849906461594480916b1b5d1ef668f86350c7a297c0ba85af00ee0df4169829b0f4a1dcc3ce87150e020c7c6ea8ab1153a267c24c895d0aca2a140d583688b5f1edc55641758f6e2c245708d1f0c6a18ec3ce8701159e375409681750c722c7484b85851b4a4d848c983e70bce372488b85f10b5e12d4a0341758f6e2c245248639163a36942f383e710a6169437a87bd00fe05d40b980cf019a03448c98dc9129a445c2d792411ba626d24a3c94709cd351663784f319452fd65c184f316e1008633188e300412c265fa8b08901708841168d0880ef18e4013807710160d7c6d283db025e2a941ea858507ca19bc0a482a11a0a0a9c01b90e70bce17a422d82db0632042c99a4d4386f20ab41504149888a01bc155803702923f3c8b7481da8be2c8237dc2e307321bea3e2d2bd1f661f12405c02700ee34dc40e80271b4a202c21080770b0a19bc6318d4185561dfc69fc4c1263134ee32882da9017009c03b8d37103a202c0134d37a8ce014c1464d219a423692696d2bd1f660cc49694cf985ce4352405cda50c72179c1a0c58519f101de0138077068219b62a588568683009c696807707c2369418a85a50c720d7c2f08d1f0c0242dc33683410f7919b631c83410c821e743a9880b0cda292a696c077004e36942d28d238b0a33764a387128b5f0f5c6d285850cde1eb420484b90b5d102619684088cdb19ac3368a629017268c33589a08f275214082817a80ef202c691862f004e16143378d1f19ba0f6c1ea83e50f5a0e0c341869b088a24f4320879d0f4e1d4c398807715c61e4c57f40778cd62bd44dc807715a5337669d8cdc9a47348c6968d3707b644c449e4d379a5a348c69b8d3b804e369431c835f0b4a344c5244d37962e13c45844d2d804e34ae2c288c89a47009c6d2863919ba3486202842b085e0d7c2d28f291a463adc22b8edc99bb18e44af80268043161495e8fb31a1e182401082b712d1202e0138da50c723372139d1f304e6202a4a3c5b50ade253243ac8751c8123be37488ef057d0abe1578946881336942d28408917319a445c4d1f8b9636944934d139b4a10bc18a8d189a1f4ecc4a682b701c63722686d1390a22146a682c2ab054129566828a548b6316c48b2443382e210ca3fac08f0116032406a87f49a1319bc67f4d079ed248ac2724d0586122c1a680c58b0c021c9c7ce85c899fb148c67e8eaa99ff182430380e499fb036432a80ca99f719dc414431b80a20c6a67cc60119de17a42b785c899ef47b42644cf18cc64e4a677c60127d2510a676c211093213cc2b24ceb86d245e4674c29b086a445a66cc6010bd233647d34ce7888a14849f085170c5619548844cdf8efe179a12ac21104a909f613e85a50bb933761ee85e699b3141491c4cd3a5c6474a65dc601216d32be96e861e98eb039433b931a98cb17dc2f8860923a5318e48f83bf222d312e2fa8919923217da612cf710cb1308e286865c8043008400f86090c0e0adc22585f6910f068c100865a879700fc1e540cb8bea023c0658887006d255e319863512ad20762a592891039301628f881c97fb19ac58c4bf589e62c6a2e2c58b0be63bc42e24bf3a33643c42f842338466489a5f2c54101b12bae0cd85230986112428c42938b220a4c5754bdf818a10425d8d46505a52e7e2fb88cb0be12e467ad8c70971f4d4c9e94b8b880637e48cd80e304992dee2db85f296db181c97f4b4b83ea39d2575c4430bed152622385489533110c88b464b8c9627a24fdc20109d115b62b68cd4831b3c647428f031e7638340c68db293d3162c3f9d21f0fe600da4ccd19b1bf2253248bc499155915b62b6828512d916969f483952765168e48b8d0a8b4316842d185a51e49168676b85a11dc525a63df9116922f3b5c2058eda91970bec15b45f58be617d404880ca8deb1bd484d8d0705123ad237aced10dea3ab243dc0eb2011213e4278d0f080e3432427c40f082a3b9a415cd111dd2102c77646c181e2086a208c4111a4a3cac2058f228c1f0bdc30740fb8fbe2342013d1311056009c5f9862713d22f0c106926117ca14ac07d84f307b2) (q (ReplayFast.packedGroup 6 0x160c008840902a6160c13980d50f82004401283190f8218042f48861232e04bc33682db211a372218cc12f257a28b402983c107d22ec416983bd01420c6435a82770b910afe1c08eaa804b054c2c182730f82167400880d5064e0de48a08987154a014c16c82db004a5152151c37b235509ce58e81530c0217a432e854b2809093e3df88fc82a70e341ee801106de0d441c080d504e60e341ef83d10fea1ec40a9801106de0d441c080d504e60e341ef83d1057e1fd43d88d1f0efe1f7c12782a303ba18c4257815b25de1f1c0bc812d194e32543198681099d054e0a98354871b0dbc7eb836f09a60e3489880d5002218e495e854d0702179c20e893f248e0b622a6c381064e46ac1e1914105664e2c053886d05b6009401744d3871a2c72139c27305e9098619386590ffe21b40a982fb04c10dbe1b783dd002216a41b7448986f219d48d5436f86a2004431c913106de04bc22985310ca6122445b8e3d025e0f441ef8bb10f62452c961448982b6161c06d436f825e0dba1d6c13513fd0dbe6d2866f0b0a23942298d0519bd0d4658e82bf80220e341ef83d1057d0d362f884890cb90afe33787b10b0a239496992c323e6312a102c1a704090776217859c81ab0afc0ee80110f824494331835725e2035417e834d06a20ca43bf434fa24a0d5c0ad83259f6e0d4c9b9939d09cd03ee1f383d701f50afe0088833064a077400883ad0a9a0df4188830f22d60b64047834f257a0afc89288290fda0c9c1b7434f86fa0b64047858307ce0f5c2d787b10dd2452c8f684d3069d15ee1ab85b8864b077400883ad0b0615ec1bf854d05a60b6c45180a7064a0f0695e83e907820ef42c6914b281e17222bdc011075a160c0ee854d06fa0b4c16d88a300a60c942bd45af855222ba2bdd2bd07d223bc1e0858c8a9b077458e454986521a7a20ec5e700a64dc21d6c63900220eb42f3815b11ee16720eec0110cde16140ee840987ae23521a7c3a9069907766d2801103ba10248ab834e881307743378663224a50cc20e434f844a15320eed1310b0a19bc6d2801103ba455c20483df07a21ec42a4853107520d3a2a4c1dd002236948ab84090f821522204cb2506ae4e020eed131081214c47d384090c7200446d281dd07be0f4433785850f623edc17441dd9f66077437b81a124c915361ab93d8881300446d285490bc22c941ab84088a93161433786390bce0f7c1e887b8883b08a467f434f869e20a2204cda5075e08b47c39380875b0d5c00843ab93f63fca1c6c63912bd0d3e87b834e868316141f3866f064b0f5c46841dd8b0a179c95e8d0f0c0618146e482b70bed00460088fd703ba2f6c1a0801107560c921a0d1311b4a07740088639071a0d0420e86390a9a4ae21a0c57b00210c9657081dd83ba2ac431c8011064a0eb42c283811a0a19bc1a08da4875b00442918da51b1a15242a58857226d0c960ee8a4886470c941b441dd83ba004419186270a5a3e9c58e432383ba18e46d285a507ba179c69181dd07ba18e46d2866d0bcd07761d68c9500220eb431381dd0e7a08ac19184f109de10243e08cf1126e33ea204c6270cc60e0411283b5061e21b2191c3ad192a0eb41918d1f0c6a18ec3ce87530cd632721d6c32303ba00441d5c3810c72369433785851a0a0d061a085e70efe108469f432383ba004429183231f4e189a191c1dd1a3e18d400883811d5618f420487a70e6238f419186391b4a0eac1d691f9025a16bc10389390a9a4aea2d7c523070209bc017949f033206540538cff085233f22a6c4211b190eb61c08eab1c7a15341d643ab802207740148da50b4a347c31a83811d5618f43ce87010a460c8c31c841d0e7a3e1c1d585af24f209ba2d7ce3d032a0eb639e852307020eb220ec5851a4234b21d6c5490bf21f4415382d287570eb41d58d1888134c3400841dd963a18e46d285a5081207741af83151a2634647d992bd009a52149af896883bb18e400881dd1b4a347c2bd841d04d213bc58d457b86fe198c75544098c7200440ee85850cde347c204857b071a10722bdc63913560f7c1e887ca883b18d431d879d0ea62ff458b438d86f6148c575819b0dca1eaa0eec5851b4a1694337852904560d7c18a8d131a323ecc95e804d1efa35bca428105006e25a4067857b0782193c35b81dc864708341918fd700210c8e31c832306be36942d286350022347c1c68b7f0c7a1e743a9841d09de2dcc5b487c11a262e74014834b16b1107631c85850022132c2578acf1a4200a43e2438d80224c3431c80110a520d7c6d285a50cde344c18a85e71f664af468c8227009a3df46b7857b23d22f940178167128d0c8e0088323106e2dfa191c011098e08ac1bf86351a3e2e0c31e84ef0f3a1d4c3318eab064505d609a8891227618ea03bc4b1004100460088bdb002205d464a8d1f0c6a18f43ce870100ee00449d28a1e80ef0834008c17500220e3403b8bd313be49845eb4077871a05d4008807717a62b841be8d371172107409a89de883b2f5430b8bac871b00445a14021826a4bf49d240119b4a008421083df0b0a19bc03b801106fa35045d840118c6a347c31e838d02ea44c468f86350c7a1e743a987151b4a00842f0842f07be169403b8acf06fa34dc5d8829b17062dfc52f89cb170a2d4c27791e50dea09941928369002206bc6c8438d8f3a) (ReplayFast.packedGroup 6 0x255203ecedf03d6020c04a8edb08de104c0738571040e104c04a805d1a1601f42ba89308827025476d8edd082a101c2098d0b1dae3b8408390ef1d961854771447d9bce043476c447b820e0ee630e8eca853b1dac14e430d8c2a3b6a087c6151d95025604a8ee30212342c0878edd041310642078ee121de3b5a087c1091a16040c6c48d8a821b06a40d68e57023a126a04cc03b01ce026204ac10f1d960b940848d0b00ba040c6c5803b0106043474680e708fa3b5c23d8edd081e514c34386890d1e1cd439986950dfa07ac0f281e71dbe395c70f83b91d4e02541048d1906190ee6084810d0302048c06484dd07e20ee4339454185a2379a23ec41f021e3b2c17281091a16040c6c5803b01060434746847d09c2387c2e284771db211547bc8541094517160f383bd01ce032450781511a32044c45b86e888fb0424685810d1d1a3b740878ecb05ca01740818d8b0106039c0668edf0aae11f40f5900d018e06a40d684f91a0e395a2d4c5dd25a1150e36880f30ab60c2410d451b8cbe37121f9c385026d0e8e2d782b885534db42f292bc8337094468f4197832e3ffc1c08881023a02340cd82a90745066e0cb8fff0702220408e808d03360aa61ea89368337065c7ff838111020474046930f0e3e066c1f283d5006e0aa41f9419b8e3e0bcc1c0819711023ffc08e851b261e066c686912087e741d47f94197832e0fcc28d858521cd146e1ea83e50cde24dc2e2803687e70f541c0852f0156077c0cb866f0b0a0fcc0948fce832f0f5428d82270a5e3ea4055838126da1e3409e81df032e049c09490ff1459146e987859b14cd0fce987893714cd0d8e9c686ff1f961ebc8bc8ce9230101a659c80691866263450f8ca880d32ce41f9806918ce0d8c5fb8385174a04dc65443f380d2319c1b18bf7070a2e9451d83f3199a084412a839d03121ca46638701208e04b48c9867487e728ec0348c6706c62fdc1c28ba507e625440c18189198e150c68e8aeb19790d8e1b18cd0826f04dc09690470dfe1c043d787290cae443a09bc52f01560e047ff81df040e04da1b1c363167210a44c68ca90b0a0f9466d889486c72ce44c686070c120d8c2d4838110b632a445f85eb05560f94297869b0a360f541ed8681006e489c7b586308b532e9451d83f3230206246638b3906c22634654878b0efd0fce5d287171f7e411c65483e10ce90d8e304806918ce2e9414d836310b628ec8988ccd04223524654818303120fcc6634363853618241b185a910b72ce41c08069131a32a42c28a990746216c1f2852f0f6224dc318905b1ed516a60348c67174a28ec8988ccd0422224c65e85a919512bae9c686ff0f5e4e8c0c1818926ce331a034cca900d230cc59c898d143f22e466843698cc60c62034ca1f14762ce41be8663174a3344654858500d21a6c8918cc7199a32f40c48369041e4604128829b0541287e4b48ca8943b03c48064a0d98e62dd409a8a1093f7143c9ea49df89f61db24dec1ad1b411aa6a1b8377064e1aa41ab8e38936b0f943e5498787aa00424b4c37f0cc63dca4b2c37b0d3646ac1f287cb056a0aa415c47cb87aa1f2a037c58500520ab46a1806f1a6d257e4a1886c92bb177c9e449478cbe45224a1c0290631218e43191aa927f04147c3493784b6096401b442584821092496c0590162497412c8024920318c412181270fdd23f607880788787046c1e1867291ef08dca0c8283289923be7848ee5051234a246ac05900a628b2468c4db1f3d054e331815306310fd64b2862d00e90da6190818907ea083c21a83690536445a463d25711910fd609a818907ea48248bc4671896a0f5c1f3867091730ab41f28a990f5a5262334c6691ed922de26d8242915f01447a58566912f3f5c88a916a90a7407c39a84791d721aaa415c30913612076071908c900b09944de47ff9b26112a3fdd3df1e151fd676b84791dbd1fb610885648f8b0aa41e047c187ae20ba3dec3d507ca165444a478da6da00dc12d878c89730f9c25c47ab925a235a301c2430c051e4e29092508eff16141f281488e27197c7bb45f9a91a17e237bc32b243912de25b8059252d1ba602c80368dcb161488441e3847a078a34fc58b1de22dea340c3d507ca1ec233accbd026a28ea336cb29026a270225dc60109750c2e1be830a8c7706245cd462783124e8a302c327087e0de4951886c8b2316441a24603a3da2ec221fc32712950c960ad83252249093621f824c8bf31e4c0be45a987b216a22f8c62f05d1171615583a28887110c01b45af8a5e0dec2d786528b73349440e8da08b5f066c67340258a464c54012458da4a63fca1bac66306fe4c249518829112e19620f8c1f11696385a0f8c1ed03e238a20a9c15306e915362a687ca851b50fc9f4872681530de4156828d015215de54c87d28a9b0ad43e945498c02171228bc58b0c0250fc1fe943c89a726fc0ba8b268433111410c44cf806606821c1c12f070512862c587e0891714cc42b441d8f4a13cc2bb424b84961322204c033118d0f062c7854881b3160c4a14025804a0362107c135041d0e3619487fa86df198c5b642738fa209ca1a8c4f102e90c663c4865a84e708b41da419380ea08bc2254153855a0864a3b82530916064a01cc22500710446250807d02210356a398d92804b02340488516802303540a982730fea)))) (q (q (ReplayFast.packedGroup 6 0x3b7c9a981111cae43b47d0868d0e4650246c58ea7011622dc418411180ae02340de811d0f2e346a087c3dd0093006c024410b803610540248d0a82033b7404d8edb020210540b38d0a82033b7404d8edb01fa3b5c26384e11dbe155427a81650eb60a7474640fd9dba026c76d810101fa156c0b28e8c820312d47f840ff9cda0ecc7d08e8d21da0b0472b40fd9dba026c76d8407098e13d40b386db1cda342a068ce5702ca03268768e1e8187006c04e409b87c2006c04d809d88fe12a204dc09b085a342c20283e1003619e476b8edd098e3b6404e8edf090612a204ec3bb067e025474682bd1b15026e1f084a2813343b472b4095881e01f61dd8473104a1c8a02ac1711d1900fe238846f1dc61f3476f401b80aa362c07e8d0b02023b2c01f8edf00fa3a340f580951db6156420980e701323b1c00d82c91a321bec76a409980ba07ac2ac846f0f0e0a4436b904104360c2447e401b80aa362c07e8d0b00ba0404765803f1dbe01f474681eb012a3b6c2ac846f003618b431780e7019e1adc72b8ed5010a0e649ff4055807e3b7c03e8e8d012a3b6c2ac846f0826039c24f87490d2a026c04c8de700fa3a3402a80cd035206b42e24099812a3b6c01f8edf00fa3a342ac846f0826039c02081b1260a025a03ec07d0d2e033406780d10d16362c08280991a1501f606680cf01a21a2c6c581051a16104c820872280ab00fc00d862f09f201f404e8e570a2a194429080c31b1606b40d78e8d1bce041408580c900aa346416d8a488193006c27c807d013a395c0618d8b035e379c08f803f1a3a43d2061c03f003613e404e8d1d1cae01f40d480ff1d1a06ac6f3811f2921027603e81a9012a3b6c01f8edf08de006c0668127033e3b541b581f71d8e02746c580fd020203fc6858ecb1d1a1e1c2ac83990dae1b0204ec01b00fa06a476a8127019a067c1b58ec7007e3b7c0fb80951db611bc073809d1d96042c0838e8d1a16017417294ea813b006c03e81a9024e03340cf836b1daa0bb401f8edf03ee025476d80e7013a342c0828e8d0ab2032417c409d812a3b6c01f8edf08de039c02e803b0dc101f604a8edb007e3b7c03e809d1d1a030c6c5803f089a3b7a04ec0951db600fc76f846f01ce0272064c03f1dbe07ac04a8edb0ab211bc10940c3812a3b6c01f8edf08de039c07f8e8d013b15640f585370e4a1b6410b403f812a3b6c01f80c308e211b42358ee31dae3b6487784e11dc23b7470f809d012a11ec76d409d9dc2025476d80d1019e032404e8e8d0ef20ee204ecd0b012a3b6c2ad809d0d0e1a3480f86d7029643b48498113033a395a04ecd0b08261c8c47e8d8b02023a1a01fc01b0c5a18bc20980951db6034406780c91daa02746c5803f1d1a04143bc8d0b1d960b8c08781ef03e6395c70f84e11dae1c8c3438735277a3b6448083ca821f342c01d8ecb0106104c07390850e72166c68c403f9daa081c01f8d0b020e0ebc76e803f1a16041c765839905c607a404e8d8b0826025476d855b010621ec489811111fd00fe0f4809d1b16020c00d8413012a3b6c073805d00763b742ad803f28a61a1c346901f0e661b5c176838b0a8e424c0a78e570352387c1b59158813b104c04a8edb01ce03f408080ff1a163b2c746839903d23b74816803f0006150a01fc55b2132514a00dc413012a3b6c0738edd013a342c24d8d8b020203fc7658e8d0ab6006ca298ed50d1a0e640f493fa8037126c6c580ff1d1a0274685801b012a3b6c0648005007a00fc6f38ea7021e3b8c2ee8ed70766387c26e83c28bbb126c6c580ff1d1a040404e8d0b0036104c07384e121de387c74381e72159043e24d8d8b012a3b6c080810e8a8701740f489f10a85126e04e849a88fb138470f409d88fa3b5c0838ecb0036025476d80d1077a108c468809c88fb025476d846d020a3a3476e801b082627543a5874920661d1434a90f901fa362c0828e8d05a2379c07380cd012e11f40d481ad09f217161758e5687973b2c75383cb20ca41f223ec0e7019a0b4404b8d3308f9006e04a8edb1dbe01f400d409d8c3a3b8203ec5551db9006e76f807d1dae02746c5801b1d1a11360828d0b012a3b6c237841301ce127c3a486950f09006e0418063012a3b6c237841301ce113400d90e8889b113468581071d960b8c76a444d812a3b6c237841301ce4244172c03b08264104a2942df89f2372204ec07d1dae3b7c16f8edf1db20eec07f8e8d03d604047658063012a3b6c237841301ce0b94763809d05210b9676c810101fa025476d80cf05ca0f2c164917f0b364d121e5cd0b1a320f2c75342e58776025476d846f0826209216fc0951db611bc20980e7093e03fc7468063012a3b6c23784130e961d1c81982df1b52006a16fc1011d96034417282df1dc63b1c2f6845b1b26113203ecedf00fa025476d846f082617143a5874920821a542ee8ecb0202042c0838d8b1d1a342c01d94528bbb104c17282df1dc63b1c2ee8d8b20fa3a9c11f90ef00b2185468581050cae1504746465781a203241de8423006e100c2dd90e68c2b1ce438e45dd882603f468585dd0ebe3b822eed0ef1dc501f604a8edb1dbe11bc03e8d8b01fa03fc2e28d0b1d1a025476d841301ce15c22e2c413012a3b6c073849e8ae301743a587472082006c001807280fb01f474681050937342c01d841301ce) (ReplayFast.packedGroup 6 0x1bb422d8edb1db211ac0688d0b01ea105403c874b0e9241043a2810b00e5034602b801b29b5015601d80010aa6006c089811b023a387c72b805f010a07b402a8d8b009e1bb476d806d207e1aec3a78079290a342a03cc03b0dda3b6c00d804f1dba00042a980f5082a0272036c45b1db211ac20284230842342c77080f5013a1d2c3a390410e6601e416e80d1264d015608d8e1f023a395c1de8055080a108c3528d0a80ab046c70f811d1cae07b4090811f02263b740008553207e40947d086d50d1a151c74681711a161c8c20a84191db63b842408f9e807700ec6c581cd1d1a070c72b81e50352000400d805508c2044403680ff9efa342a036ced70aa603c410b86d50dae41040368ea7281203f62078edc80db438c23094a3059222bc7658ec70fea1e1a02ac03b1b16073474681c31cae079404281a90002154c76d80f9042e1b5436c90410e9e015476b806308da40340368d0b0b4623f4a04809d06063a9c18d8eca80db3b6c02a8ed708da00ec6c581cd1d1a00042a981a901f23b7420380fe80ab006c02a94c51a15015601d8d8b039a3a340e18e5703ca00042a981a91db603e410b86d90e9e1b54820806d00aa23f4a048ea7013a0c6c2cd8e86813b116c0a74055813a3b6a01dc1a900aa342c07e8e8d00763b6c04e813c8077040472b81c501fa3a3402a8d0b00023b740d4803a8223107c8eb403b807603a404b85670d323b7c36b93b8820303f474680551a1600ec07480010352154c88c854681fb089c00040c39db6342c04ec4151db9015602a80c31db6000404e801b1dba06a42a982070aea03f476b840708da03fe07f81671c3d03fe0f383a100261b4207ec42309c20402061c01b085a059c0b88100813b03ac1138e8c81371b44180821a80930b74072400180020124202842d083e342c76b809b1c3e027476c807d277a362c39d86ed1f42070c04c409d9a163b5c76e81410185026e000801b0136115404e409b8092000420f8ed7085a342c2028ed9013603fc0e180fc81373b640248001083e3b5c2168d0b080a026c07fc6ed01fb01f46c5409b80360124000842b1dc2208c0b28e8d1cae079420f8ed71db211cc2168d0b01e23b7420281a901363b7c241820301ca0b74716409b82224ee2000cedb1dba00042ad8e8d02ca387c76d80fd1dbe0124202809b1dae052c2178d0b01fe39b427c8fa121da395c28782671db1052e70f8edd0136012476d80010ab610cc74640c98922039204dcedb00023b742ad8e8d092e052a000cedb009203240b28e1f000211b42358ed71db210840488ee1007e0ee2000c0c900ae026c0a58ed7000207b472b81bd2289052e07e8edf03fa015c76d804900360ef42108423091a3b84685882301ea039416e93971cae04740de914f22860abc01b40019dba3b6c02484050002004c343814b157a342a0a5c17101933b7476d8049080a3a3407c80c9084610bc0b38ed71dc2387c236878f03ce0b7400986d1240218741cb810d9a723b2a009c735203e0fc4009903e81933b6c74680f901fa3b7c02484051a1603240a58d8b0e4604f40bf869104061d3c086814fa1523b620a5c0f90036013c22d8ed908d6127c3a5874920821d14a29810b801210da064cd0b1db63a3476e8049080a06a409e8d8b0386395c0f291070daa409408580c8827b03e401d908e821706a468580fd1dbe3b7476d81c31cae079488386d709c239b476b40fd9dba3b6c02480fd0352042c70f81671a1604f40878e8c827b042c0a7410f8aaa10140f593b921c21b5436b875d1cda13dc76b85d90339042e07e81a91db611bc76e8555009210140fa810b1a16043c80f814b207e3a3400283128217051c299810b009103f676d846f1dba1554299804901fa3a340b28e1f0296043c0858d0a821f1014087813d1dae06762108ee0829707d480f876b21da14dc72b84f9058104f607a85550d0e1d6c03c85d909ed043e07a81f50002214c6cb40fd809203f4103853302fe042e21184e881fb3b6c07c846f1dba1554024840502ce342c24f81eb01f21d2c3a6857120821b5c391807928121b046c583011d4e40dc76540d1a0a2340a024c10b1dae3b740248d0b027a043c7d081411db6052c746809b01fa03420a7c1651c3d052e236840f13aa1d2c819904107e20024a29414188c211546c580951db104f60858ed7081e026c00d938b077e3b6404a93bd1b161cec15e916b03861b5c74681a91cae4ee40f28edf220e4cec76d4111a0324ef2087c68d081e39b43918edb08c2362a085c09b021e395c085948d023e046c70f81110b06487a088c3bd2336100c9a98ed908d23b7c87684fb0d661d1421c410b8136015c1de83e90a5e3ea409e809b00ae0ef41f4801b006e1f7c03f8197022200b48778ee3046a05040168edd00360c5c071810b226d05067538ecb1a321e846c584610619044676e83bd0036166c77094851a1610640888e87153e2a842778649154d044618b80e305ee14ea087cedd01360474a46809b00ae0ef41f4852f0386065ca3a810ba53626aa080d48502fd03f608e81bd2919026e09684c701363b6c76e83dd0202387c085810f1a1603d407e814102fe2ddc509820709ea1d6c36d901f0d1a43b4391940922ba06ca07ec0fd1dae0ef426b84d501363b6c0878d0b01ea3b741ee81011c3e042c2ad85551d1a)) (q (ReplayFast.packedGroup 6 0x11e04e8ee31daa3b7c1038001003603ac085804705da01fc1c4410b9dbe018c76b805f08f903ae76f8207000203e407580f71db6362c765808b032201fe101817a808f3b7c04e8ee309223b540f48edd002a3b6404480011bce006c35087330d2a1b440808d8b0116011c08581ab1cae080407282f71d960e6410d855b00fe10b476d410b83d2005476c80890e661b4480680c7220e154c7658edb085a1cda080c0010a8103b602e810a813b02746c580011bce03ac76a82f103d23b7c10380151db202240bd84e11dae018c076409d9dbe081c00d809d080a01c476d848321c61bb42308100813b3b5417881e9002a3b6404480011bce0274685805d007a03c4085cff728a5027676a82f11dba3b7c1038001003602c476b8063013a3b6c24190e30dda118421681018702159c252409d83d2005476c8089003603e42ad9411201a1d3c0d4809d22d503b6a2586a080e33b74000840701623b5a026c0011bce06c402640559046006c30e86111d96226c771403f81be3b6c68580f500ba006c76a81f300aa00fc3be94eb1d8d015677083b91db501060b58d0a802b010400a8d8a808300046f380551d1a06c4020804d1dbe01c43b78e5680e3015474680011bce06c4026811703ca03b43698f790d7e063a02acedd00e2342c0808ed7081e1c8c02a810b1cad0156038843500aa3b7c2878f79086a01c402a8edf0a1e04040fe804d03523da49db84e6820310d403880551dbe000405dc4e102f901c603c8070813302647c28307034102668cd809100620074094812709ca27a4a45407980365312038c00102023b5c76e80011bce3b6c02681a9035e395c0b58e1f0d4e3b7c2aa846d03ea0262020c0011bce010476e80eb03d606c42ab911a80ab342c0748ed91dba015476d85551a16105423780011bce00f40ae807280ab006c23f805508aa12a202ac4550002379c685803d00aa01c4343876b0aa63de427c85330036127420f87f5017614da02ac01b048e12747438d03083e0c6c76b8d8b00aa01e472b40c38002379c01e847f09023b648e78ed6812f513c039404d9db600046f38041012e013408a8e1f02d63a3476e855b21e607a476a40979a16030c7dc404d9db600046f380411dba043c02680970f52342a04bc01b298a025a077c3bf1a5e15ba04bcedb1dae11b476e810f009a03bc0008de70082006c04b86970d3a40cc357874f0272127c4ea84c70aaa3a3476f83f7048a044c2178ee10c3a168417b8eca809b101c0268ed6821f3b7476d80011bce010400d91c51a16043c2029484821f00046f380411db63b7476c91c51a16006ca2394c51dad02c6270817a802b006c000811d1db6046476e845b22d606a400a81d10a46520c7468061036a3b7c08785852766342c83881dc802b006c000811900a6116c1df809122d602c408f812100c215bc0da8585085234fc00a4121800212f498a8515126e1f7c0df81dd0301047e22d83bf13f6361ca02411d8232116c23f8f79253e10ac6d284a9115e24b208cc45b22d6429c8cb4113a32e362c07781131dae11b40008de71dba04640b58e8d05a241644ea41199dae000400d8e1f09d205ec12282dd0ac607cc76a41139dae04362038edc809b101400d804d290a0432026c405077e006c089856f0a12013424e8eda809b124c20280010186262402683e88227101400d8455290a030a088c0830002379c00d811503ea40144b182dd0d6616fc34a82d11d190436685810d080a044422a80c28223466c1df801b0ade4d9c68e867907d23b6c02c93eb00222e42086c40500363b7420a8edb1ef2115428793672675042e34486950002379c0d791c281db00046f381ab1dba03b46858101877e01342168d3081db00046f381e5220e3b6c06893b91dbe13847bc8ed709f2103c3ca40d1840e00040bd40c781ee42ca04cc1152419015623f85530036026474681f90b7e0b7402a80bb83ee3b5202ac08308fe024400d805501da3b2c0c8877d27664a7a02ac47900c601540634099810611e403180011bce006c0f580eb0362403410b82dd0daa1fc481281ff12c6387a03cc0011bce154c0d780011bce045c23c876d00ab13e47bc404f9046006c30e86111d9602ec771403b8002379c10181fd0402387c7468e5703560e82000c03b0002006c02784950a4e14746c580551dae026403c8ed91ef2520c0da8edb1dbe15d43fa8ee301de0b040b28e5703e2387c16681190bfa14d204cc0551dae3b74203840f01fe3b6a03cc03b0036013c24a8d8b0002154c23983bb00f2342c0b38e1f02e23a341f881e701d61cec8a88fa10dae524c900838b1da901e601d801b009e12546c580951db9013e0278edb00aa3b5c76e8f7d1a16103c0278edb1efa342c01d86ed1b16015c39186870d1a407c36d8079098e051408d811d0132387a03ccedd0002154c27a404f80aa3b5c76e803b003611b420380d10e961d1c82080791db2013c6c587231a16059c0b88e1f1d1a079c009404f88b6013a068c0551dae3b74203846d0002154c08080d11a15040602a8ed71dba101c23684930002154c0b381711c3e260c746878f03ce03e416e80130da24804182810c81a303d424f40799dba101c973405580aa0344685405580aa00ec03c8edb291a0f8420f84810036129a03cc0791b163b7420a8d8880f33b7401d801b009e) (q (ReplayFast.packedGroup 6 0x10407e80ff1832065c4fb8b59026a03cc6f040ff8b362a2c1848c2d01f201dc32480fd86b62d645d98f5d24cd03e660785db151501de03b80f595ee065c60c40ed8cbe3aaa03bcb5904a227dc0768c310afa4fac57b807708120d6c0ad85f881e730bc078c5850d2503b62be80412692347c0ba8b5881d709f477640d9896a00cc06c81550c622e3c9e640779766010460c865f032e1bac4fb80771851034e06980e481d32bb456d8b2900422702072c3e1002103463318eb08187149c8c740bba6c2431a05cc3d10fb902b66bc87d6813b01642ce40979cee26f47504095864e21d203fcff520de369a03ec18906c501e63b2871719d501ce31c8187002101c61ed801080db161403a825904b651a4224803680bb065c1d1822b0ea2009a023c265000101060208e9b008d01561ac830a808f011c65b404d9ebe38bc16940478082011c5f0804d26b209f4027c35d0001013602080470cce39ea023cbe1156e31441848047171a0104745831f04a20e6c9f5872b196a4d643878538808f2c8c02083851842197c023404984b62442023c943196d010665c803f17c218d45918b8d008230846488197144a011ca2b91fb0c7a09443ce8715154631441be8fa70a4232b40c4918105360b6422e8238808f0f6c9374041971a00fc5f08cb9164601041289457156e249c2e9806b19690106591806f196d00fe65b8b8d1972055c01f8c210082180465a8633192218f43ce8701036e4112020c03f18422e34648894d086a4ecc14d8585164625840cb86e519b60f945128cad0f6206243189181095e374201fc43f164500f629380108077183c01c401b87b600446d28fa519550056015803102c100060238d0b003610140008de7007a010420f8edb01ea01cc348874f002a3b6423584211dc23b7401d8e8d093e155476f81fd00a9006e0238d0b00363b6c07a80151db2010401f90ef1dc611dc0008de7007a3b7420a80730d221d3c24f855501763b7a00dc04100361204253801b008201746c58481002a3b6401f90ef1dc611dc01d8e8d0002379c22f80491c3e138426f8edf0a2612ac2a98569009a395c0e0922a809b045c0d789de8093006c020805d1b16120400a8ed9007e43bc7718477009a012476f404d808e342c07480011bce00f40fa811112c644b472b403f808e342c020801b1dc200fc76d804f1c3e01746c580ed0002379c0238d0b0e461a1c80f804c80bb11848eb404f8082120477088230002379c0238d0b007a00ec74680151db2022400d81fb09c21bcc76f82dd08ea3b540fb865d03223b2c74380f3141d00fe770804100763a3401f8e1f03f6013a01fc0471a163b8420b80011bce00f407a80730d0e407c82084931046010401d8e8d0036258c87681f51cae3b7c246803f0b7d011e03c804180763a3402e816b1dae342c07e80011bce010402380151db23b5c01d8e8d00fa4ef46c5873f0d224d2c07983a51d950106020803b1d1a01740b585a2808300ec7468edb00ba01b407a804080db005476c8ed7277a1cfc348803b1d1a01740008de726960102023c05d1dae00ec74680151db200046f380471db605ac68585a3007a03d404b404780763a3402e80151db23b5c0b58d0b1dba0254023405d802a3b6476b83bb08e60174a4786b280bb387c0008de7009b511476a404980763e44746403b809201346c5806d0076017421e403b8076012476d855901f2005476c847503d602240008de700e240d480681a90356395c06180491db603e400a8ed9007611d40f580890002379c1de807f1f5e387a03fc01b009201346c58053015a48ac3f2915880e301240268d8b00a601b4045803b0a66006c16e80711c3e027406180b900fe3b8a061c0491db63b5c08680151db20eec81980490e423b6a05cc3bd21e243bc24785bb01ca137c318816302be459c3d6824106610276024804d1b16014c045803b1db6156407c81eb0a6600540008de700361b5410b821b035206ac18280ad092a395c76582c5059e048c915824f1c9a144a038c2dd009200ec76d855901f207ac00d80711d96027481286d5200502760008cf31bcd01fe1788ed480e300046f381150076012476d855901f207ac182821b0daa4094355406d813a3b5c2028049009a362c01d8edb0ab207ac00a8ed9011200046f3801b0846342c02e807f00da01c204ec405002a3b641dd803b00923b6c2ac80f908ea127c3a590330e4101c60d4916a809300ec0f580011bce01c40248e1f19e640947d086d50d1a027416e80b9042a0e5c7be8d0b01a20b2a04ec03b0092387c0008de7022a027420280151db211d40f58089200a05440788ecb290e342a024c0711efa342c0758e57011a07fc76e80f100ba005476c803b08ea07ac044801b0aae030c0248a1c81db106476e40eb9a1603c40008de700ba01c400a8ed9007611d40f5808909f6114437c86c30d7a42ec36882dd042a0e5c068c30122723b2a04ecedd00e200ec0f580011bce155c07f807f807a514c821909280e300046f381a90362011e3768d8a80773b7c00a8ed9007611cc76b84e101a100ee76f82070076011c0388eda808f02747718edd0076082407f403b813a3b8c76a81e91dba3b7c00a8ed9011200046f3801b008e342c01e80f128a603b4344868d05c60bb434a86d71d960e24080803b1b16156c16290e31db5) (ReplayFast.packedGroup 6 0x113c2648e64838306f40558381129e0ab41b841bf91b23b0c43b41bd8cbe072c7ba41bba2f21d848c64185a31a22720a4c081010a0224041853d233e25e40a4896f22f21da4367889d231a1ff4112826310ca0c441878cfa82bb3b0c44e41498a7a467c4bc8663010a0224459919f0cc622743b4871b1d8623ec1bb912312a5050e4bf8ec2827b16dc99b411b9096146c41e40ef8a423e9a047ca21189a084465240539fae12d4097805301a203bc6028149028606b408083dd011e046c09e41498486164c682413d82020cc40c2813d0c61023e0a181ad00a603441ee812f096a4434301866f011d03be0a181ad00a6034408083dd0c0236fc8b1858b085200dc87383e301de34fa0a1c053035a034400f801d066234aa09fc5850c610366029812f0cde05f4331836f286609ca068c0530f6e0f7425a80d10a5602a41218f1b07c503467eb84b500a634dc12180d10a3e4f6c3c1890681a3014c1568c628147014c32f9149063204bc029865f224650940d781ad233e0fec1ee812b07ce023e06c81ba80a704bc25a802b233e197c891821d00a614b4097865f19ee39ec43680cf11ae1ad4785405380563e948cf812f02560522015c1ad00a6009c047809f0055023e0d68053011e009a029c17f00a5023e2968fa680a721fc029808f07c632aa04fc12f0cc620a42a585510a9e4aa450387d10cee08b4068408f896a4a42029c12f096a014c00f83e10c05014e01581ad011e027c04583e302ba4cac02986c5105e48ba047c4b5011e47b467b864d265620c204fc3dd035a04bc25a88a905ae090c7c4859906be2324a37833080570f740d684b50cc633dc7d3809f11525084121802b028604fc19881bb1aca028a015cf89096a090c2cc88c90662109401582d502f1027e09786632246027c1888923112d027e09786632246349c04581ad096a1eac46b82d3013e090c0dd8155027e05e20ddc0370662243a0dbc7d3099e0dc20dac63b16bd06ce83982da835f00d40d7418582aa48ac01b87bf07ea06120d7c593055606aa0d6c1ad11920f740ad8586835b0cac19481ad035e022c5d38036835f0cac1948327068204bc07d8a2d114604aca408324835b0ca41938341025e2352048c091088506ae48c85f2833f0cac193823b26263fca0cec68111e1066e1ed88ed0035064648f8b1c831f0a64027418b8c9a193c177418186fa21ba09cc3df07a21ec41fe85e10b0604e43f9401b87be0f443d892e907b6006c3dc82e90302247c11f82ab00222c7a0c0c01b07be0f443d882e925d20f6c0c08259002232aa0c0c3db1639006e2cc8595003505fe6558197167505f641491250c1219da064c1fd019105ee9ef8f5f0be505c625a84e709fe139208dc11b068a439a0b5cf3f1ea6169c776416599ea3a042058e7c82c73ed46cf416185ee3c2a0afd04500ed057604583e31a4d05460ab863c829f18d47df879f24ce066c31e414b84a203920a4c5950ce1051630c8dd481fb19bc07e405d8b5e0172063c1e9018d005600e801482830e542d4413d8b16164209cc58f113104de2f782c6825310bc55241239a461c9a090c13509624b245cc411d823a3a6c088411d822204748cf8a8e823b29c408e809302220e1432f8a831b8a2a7208ec11d150604448cf8a8f0126297454e8137148d047608880930a362a72049c111233e024c54f83e11539024e08e811114ba0d6c538812315422674547821102424e9490b81350e0e0bfc52386cd0376024c06b4123822215149254121933a094452e811d024244c45504121824229c493387010e521c1c3b9811102460d74547412384220e7c69e924a82430d6c088411f877e1f7208ed0b9022104664c4864d0c8904460888a9c822701ac837943e82230444550869b025e291a088c55302222a84553899d14ba49841f08a9e8223065c523410d990e31e49308a1681f32c540cb8c7080ab0d44020404f809e044c5ce404f95aa03e4446810d174201540868ba101f208342cf827d14ca2d24132804e821b04343d186331d6504365c1810d0222046403b867b02262e741068ba10b0a2b540cb89d114ca26cc08e879d2766442438a829b12522e5208ec10d1742044c5ce85cd01f204445a486ef041a2b541be826500e60944331880b1d760a5a08bc02906d1044e106943701f1044607c811115a9043607c820d15aa0df45c1944100821ae44e88793172a199c928888d00aa2d24a1a894307b629945ce827d00ee221c5bb85cf04ca062433d8e5f00f21d542cd858517e6117c552884f0cd503e65c1820d16d203e45ce8ad514ca0c240cb89d1287e17a440d806b286a0a6c21a8b9500ee2e840c4868507c22d240208fc9022503e608b8119170604341f08ba115aa065c5bb888d00822dcc467879d0ea608342c283e5021603e45ca410d82322da432f8a650612043497b8b4882332e0c56a888d1172083208bc3db170504360868b68822b197c3024113911a160c0ab86390c824cbc0898011126e0f441ff942716e5044e1ed829e82230df4446886e821f0dfc3318229076a07f4305410d8bc601da085c78b02910406a39818a81ff15e4a3040fd80da01ba07cc4f10cd503d615a83c081e70f543c64077896615f40208c0f00ee30c49a485d716b205d407a89f680ef2bdca1a8077233e300a03bca8b061230b407c80770afa))))) (q (q (q (ReplayFast.packedGroup 6 0x21c04291b904a2347c032400d80a220d4030800d0e2a3b0c263813e80c30184032800d00221c04128859924ce49ec458406187c20032028c0530019003e0378251066a0c744a5400d8e2a000c040800d001e251406e88b911cd003e04480850ec645e40068715000602042c28051032e0f940074051800621f44a48ec301c1003e45c810b01550036428884b106a0224042876322f2215438a86c90006020c761918d107a16bc3e1400380061e7438a80ed00061e74364805d10be0de40a490d9130245f43fb8197129d000e032805d072e009c49381510c8218cc2b9913108a6000c193819b152e48c2001c06500ba0e5c01381510c6615cc05a800f018202f405f8085010e014400183c1001a018406f80a91cc2398c1a483f922a23852054c06500ba0e5c054802681bf01944938089010e3eb43518efe80c3019402e8397004e0544319833d0112021c03081a701523eb471189f91d910036032805d072e009c0a886330ae60214044808701be038c3068277040a03f4732400380ca01741cb80272296000c00680df040900360d3914b0f660d52001d14b00a2019402e8397004e05443198573067a050c15d85ad00063eb491a85c88007003400180bf010a022429f8e531cb20b141388e690dc60a0c12b414380ca01741cb802702a218cc2b9833d016a030405e80bf010a022407182f30c1a197407e8e531cd239644fc82831c3216cc2708e7c80a3019402e8397004e0544319857300a208fc8a5935d2026503c16480df01c6081429f80fd9f5a0f342e4405180ca01741cb802702a218cc2b98927010202240438061034e02a41ff8fad1dfe0e9c2d885b500a2308c3f040a9834e00541d54061810a022404180871ad60184732405d80ca01740548d9f0c7a175c2e68573100e249c2e580fd010a021c6d2825123720194493858b0b9602746d2811d11be20441ed81ab032641ba054c065015218cc2b98143286e08320a1c0650c6615cc31a80a90286449430088cc8287050c054857b015223d40328633286e15ca0a1c143069e02a20a1cec30e321d9c03286350c4203f404280890a0622ea07ec53d01510376761888281571d8c38a8085011202ac07e8ec301b903f63b1871511ce3b0c05540dda2f223aa055c085011203f202ec79d0ec61c540548085011202ac02e86631f4e052408b814301ba20dc15f8ec301f9050e38a8085010e050c435832310e105263b1814912ea14844a74149810a02248bc805312cd050e38a8ec30e021b240328085010622843ea9267231a094407288e6827f23841f088e680bb0214032879d0ec61c543648089010620e409f801101ca20d44288ec3231a45e441e87c300ba215209fc79d0e0209449338834823750dc03940fd910645e444440ab815602a2076c20d1d8623d2055c0ab106a02040c040ab8f3a1c5476180aa81bb065c47040ab810202ac0c0883c815702041bb832719ca49943548663224a20a495192f10b06217c1ba80fe8153210c055879d0e2a02a40df843f123902ae03280a902ae190489881ad122a13bc48540a990ee210c4528065004e02040a78717037e22e448240658152052403288428153019441a8065100602a403280ab01fa2162055c0dd015201949cd81a501da1edc42840a980ca02ac3e1406581ba028c8988065015605240428089010602a444488770f92013c44184b1042221ca054c0dd0cbe4bdc054913100ca052408d80ed810a020c8c680ed0d9622ec7df93a482370104485882701fb45f410886cd0e5e24e2076c0850112020c0dd40a9a262037432f80650156021404487e90fc645e43b287691f7e1c6c76187d5231e14c474d87cf24ce094405487f680cb019406e40e181fa238206ec865131e037407086c70f5e057447d821912a5038606e8149124202ac3fe917d034a261206ec0ab0ffa05244908085010625e406e917d130a06e409680e11b7a25ba070c0ab0ffa0214041818501bb021404486c71f9645e40768864815702ac432889d01c225e408d87690e36037476188fa81bb02ac06e88d310ca10fc0bf411b810a02248bc80ed80a625ba070c0ab01ba234c070875111f503860a480ab124222744328085010e3b0c0a191b90e2a04b41288729102a254a06ec0ab113a02ac43280ab131e02ac06e802911f50376055814912420fcc4a940ab829244c406e80ab06c2046a06ed24b01ba02ac07080ed0de24acc2a58dd681db197c61285ed1e15038606e92b32496143c100850d236e04fc2c640dd8156038432f80850112021c78580ed1cca39e47788c2511963c3472c823f039e03747298e491cd20a0c1cc881681db02ac070865f0392072c32940e18cbe022404180871b2a14fc612924b1e16143478686828157492c07680ab02ca038410081fd040614fc4428b8682cb03b40b280ab010a020c0438713037a4f54019823b1ad648d478541bd8112020c0438d950a7e3fcc8db850d006218c432f84c90bd63c2a0b2c51b0156020c0448165010e365415682a50cbe39ec436416581da00a494740ed870203b2055c3810cbe3aac0e0865f037a02840558381010a02244a382a9039e070ca1a858511ba07341648da50bca04a4251919717e633d40b28e811cb2115c72941cd8552070c2c28081222e06ac2f98d932566182463a94728387197c0428089010e) (ReplayFast.packedGroup 6 0x1fa0a1c0112262198c32c882928f20ddc29e81371e2e3ec419788e30fb214c209fd06f035504ce1ed88e8822712b42af410f8cb6124432c4107800a104204cc099159d0416269820c81fb499c8228bac81db057c02740c18182296a070c7010ea603844ec8baf02ea2cf2070d045168a19ac5a340af969a0994535401f91ae503c00f80af0365037e27984ed196502ae0558583064e372c04482e881bb09449f540a98b0a02a206ac0cd121a2d9462a8c4515fe16140cb83e5087e28040858bff189e0c840c480d518ae00543ce87010e2a0cd48c08251053604bc15040d59d3603366228aff032e031c62b80a522620102063cbbb16ca0c7c06680d518a618e406340db86f6153206ad43518ae2eec31a80cd1872009c300865d197614cc3888040819b03349748c56819b01c41288bbb15261764a2b8b6481932534472801107ca1efa063ca930b3e315c2f389b30f3a1c0419a82511b4a3152052c5531f4a42e4500865f121a0d6c5498bbb25d230e424c85df18a61fec1328c5515fe161478586930c0e31141f288b902162ffc62788870312396c11984ab014a25b2060ca23167d000e0f482e3018e1b5c00140bf979a28545bc8c77190a485c61f401987ae20bc2c480190b3902f62b68d7319aa374c207811c816f027483740b587ca2b3a055c2590f8902a61bc82ad045e01d445c83730ffd02668228af0810718042c18327069a359200ac0150f6e055c320801503360f840d68b08802b02a404c8083025e0d3c0ab864102b609b42c18015011204ac99780370f6224dc13a8133246102a604c8083025e151485b8661246621741fe85b51eda262a04dc4f300810266041834f0c72066c0ad85870112036c204812f04b204ac1e483bd006d022612d808787ca004200ac3fd010604bc1a78071002a0f4409589368107055c32086392262066c4d5407b90f2006c5b0401d8cc60ddc41489910a7a0ae45038551034249d400e4065a33e019431680da80cb0194678837d0f6a198c892807b049620a40418eb1045a0322041c82919e20df43da808880f733c41be87b505a60c4467d40659f4e198c2f48cd916da11646e44003800642ea030c0032069005e0018016809b36ac026403d89721f0426c403b897e139a009c0650106021c01d9131002600f4635807b00520182042c35502d205b40f0407b8022094403d945703362f5201ec3db00ca065c8988c7d142249841f08c72802744c401d8065007a065c0098c7d142249840298c72807b019401d913118d6004412880850132026c38487a71b3e18fc01e8abe8137499c410409982a2025e3ce8701208a305a042c635010a178419c806080270184038825100f6004ca2b808507b6178419c407b8bb20f7404b8abe80c3066c013401380e209441ee863d0f3a1c0482289f50026307a01ec4ef00a62ad201dc03d00760194030807700f649840298c1e80f727d40cb8c1680c3019401e837d00c201c41288663208a1c243d3807b15562afc8918969012f2ad493089a280f717646cf864100f613bc1ee83db191d01860328663007a0df40308c7d0222025c1288011224625a46398a0d24b1025e03290450e1244943d38c810c0226cc63f403d80760df40328295013230347d38669007a094404b409991860a541be822b0cd201c41288097151227d460f85d90025025e82287091b462aaa01dc03b013d02261888676807743341be8663105219642488f77007633c408787eb04024df4008403b9052198c32c8491219a00ec006c00d06d1021e0308c8307b6327a042c63303362faa041cb0d07b62c62040d45715c901965ba83db17010186974865f25ee0474030865f1792019473d8c7e80cb0c2449785e3181a320458688b918d501868cf8c3a80bf4b6c5804013826a498419d807b2075002606a844a800b35bca4280cd01ce042408381051e563c1c009806102ce000c7508e2b03ce017c796855b1b4200140d4809705d6026427c8f2708d6002436986a1060a4802004c7450d2a10ec0048972800b079c87983a1000a4172030d4850026041475081091ade36846fd856b05a21a5c812806119e638aa030cda11bf60b4434c86d71e563cb488381eb09c23cba009cf23290a0424795846d020a3a840838f0701ce35bc796855b080e047403081671c561e3c0f3801301350186750855b1e0e36846fd856b05a21a6436b8309016d017666f859c80a32b84a2b8ace807f29fc2e68a7a803b068c0d0801d036d00361bf866302a60ab432d825301420dc41008cfe800701740018065001a1e7402881510c6615cc2c58081287e17a4155803f0bc20e341ed809d090e2be43ff403f80ca00343ce805102a218cc2b9803f02ae190400181ad197624ac2778934807f000c032800d0f3a01440a886330ae6180485b806500a200343ce81570c8213cc2788639035a00fa02ec065001a1e7402881510c6615cc00186011976286c42c88471eca200a028c00d0f3a000c032805100ba18d431e85cb0b9a15cc2c58d1f013a044a02ec80d00ca00343ce89b30ae60144001806b283a20e2028c00d0f3a019402888a10c6a367c4084051801a1e74386800300ca01740288635230a18f412f85cb0e4e17342b94051801a1e740018065010a021c43591b904a2014431e86410c6615cc65d88c109e601c4455405190d6)) (q (ReplayFast.packedGroup 6 0x1c040429457067600e409a9357132d021656b8ac904ca28fa041c09d017101ee03882510b96063c028c9570c7a1e743809457067600e409a89ae8093002c15685850c7201cc2f380b680170024898801b0c72160c00586011b7e50fc4a6869300f601440429471078a012415a87dd010e027412885cb0b4a0d7c041831d1a02137c09d404980161804a1f808528e2012400485830d2644c400d863906be024c15b885710d202c2049d3c710ad0216024800b00f600243008051287e160c0428ef101260ca496140939de200543ce87010192094494c92c2810b18048d4865d0c9e03fc88f4049801601ec004860100a2160c4a68dbf04a602242148085002a225417480c90f3a11241ff84bf033e1c0402440858016180421485830112094c03d801b0012014431c91310d2625346df810106be0a34097864b006e172c18e812501060944008812908b6035c3cc8176810718e419a94570e124ae4908407b8c02286a028c639001644c4027801b00121804a1f8b7300a251c41f5807b2562020c59f8b610c6a12643a140838422122c089407ba26218e45b9800b287e0a6c004801b138e270ca3f89c500d626b2028c04f003600543d287a70ee61cc4028849909161572028c04f139201ec3f38092801708348988009011a066c08691310136006c04680150f4a1dcc0cd89270012002c04d80150f4a1dcc51b84990aca081c504815b145249640968499088202244d483090c45002e02a9261249e0352004c08300120dec046866f001600961f28577056a1f2a005c0830012002c0088251011a00942e58050804b16141bd8da5013a23149a2917120de17d41b986070aee3722005c029011900260048639010602342c2800b004a111440d8c65030d00960048083011a1614005801118ca111c012942f048500968b8825d066218c428585110316196a005c08d032e022400882590a960092004c6392262006c041808d0012002c0cb8011035e0d7c13c82510002048c0428099016a190431f88f90c423d8a05ac79b0e1602d45a980c116862e14a068a5e816b1e7438080fc813330549638db516fd021645a89570c7a1e7438080ed09de30548228b7e801744c4041800b010a172c05a863d01320944038893c816b023489886390c6a255c28b92b881331e7438080ed09de0192042d1310016026c041808d00123694995825123a6247c1ed81068017020c04680090016172c68f854904a2474c995891f07b6173456b8cd70bae24ca005c64100161e743a9913126860102005c6410f4e1cc43cd870b0036020c00580c700ca2bcc5718ad10c6a1ab4a3f91851586011467c400b8c821e743a980830036076400984cb09a218843888ae515ea256458040098106023406780e30c1221842c293b3129a0ac400486590a5e0f94327809121ce130431881270016077a041c099010a0a8c89882b3064e02d4008808323d64b0a05ad27712c902668988085002a1e743a98099032e16143378293023602d404380710f6218c4257893d099502d604c8085032e0a4c33780150f3a1c04128814d063a1ec419a80b4829b026400a879d226209440428585032e046c38080ed09de1d4c31884af0995046e89880410b0a18e400a87a30e821e74380815715e62b4482282510b3a01c414c8b0b0932106c1f584bb030d032e303824c813344c4042811b0022094400a879d0e0202643378585002a1e74380825101da13bc3a9825b04b2053c14382bf029a009432a832b0195053e00a879d0e020cd40a4c31d05d1046e00a879d0e022dfc60a904504a20042042c11b032e004412880150f3a1c040428751029d021608d81970022094400a879d0e02053c08d8197002209641c0913105460c9c98480ab09120acc164826104f61934042409b89e2026a08dd131002a1e740a4875308a6046a0a8c0150f3a1c040088251013102b62c0857f002f345400b404984a20cd4822833b063a04b405686f70091053e1069045183504f6337904506760cd45ae831d015104de06388f328ae276c5e08a6f026a18cc0b140c599ae2b82046c01b004d01965688039a8ae2b8a011c9170239007e116866f02f9006e062801b1f4e198c1be865b0cb2008c01c83b5045a0884405801f0712119416b402380360c4418786630cb2196c062806506fa50cc33b8389011a208c41d80230f6a166c13540c5a8f2198c00d9433021e1f4401c809e80cb066c032407f8bce03ca032c0150f461bbc89281570cc6006c1be83571f6e4b3c437835307620194045825f027a031417f8251052e16e200dc07f12d2006c89883e1029e48c409b414f80fe44c400d896907b204dc0a4cb3509de2c9a09bc9270209046e597866b164d02069308bae803702048928609286e18e403f818723d620a433785850036179c04e92eb12120672040d43700fe25a429e86390cc602041bb88290cb204dc78b88c50b36061a040c11b286e020431a863315d1020633180810cb5041e31c89ab1249020603f81490a7a053c8988585286e04cc4b48693047e090c2578c65086a094433188870c7214cc26d8151002610142f3845508b2116c08383a9031a02045b94151a40a13f20a7d155029316140a48c6509821fba0a4c58522e618c20a1d0fd1d2501fe29e801100fe334c7fa819080ff198c008913102860ae4087853d00b2) (q (ReplayFast.packedGroup 6 0x1545a38bbd17d229dc3f387290e02003c5f6400180f601b402a8085009200045a38bbd17d21f9c3948701001f003c5724001810a012403d808d012600040274093a83a1e9c398805500021f9c5b3408d810a012402a807b18be2e6c66287e70e522cc4380800e810b015403680271991012603d806d00aa02145b38c5f177a316493080cd0092034a042c013010a2fa45f78211011312642798b56810b004c0428b9b009e18d42eb863d0422126420e408580262b04041c00b0bae034a040c0d3001501ee0368055139e278c03d8a33004e268c000c5d901a6000203dca310cbe250c4dc406d80da0c9c03d8cc51e16492c0418b2a80f701b403d808104220214664843f166102160098499064e0154785924b0a6615843c08731073e017c041ce432932025408a85bd01fd0206518843f137101ee02a8c5d087e2c02036c00b035a004c00a87a50ee601545808b2b19da26e202ad19f00360152032c66f11ca0f9c10540559662019402a406788520242032c37d12f621ba02ad19f00362cc48cf801b193e467c00d8b9b1466012c8688cc506fa2fbc18f80130cc612648918cb301be2b0419b85db0e0a1c1c3b887570ee613342ae86250a6648e42fd8cc925ea019c034404b826a0f8465940498bae0f74006403f982e178c64d403d82121212006c065007e012402581a5001a31dc01e8054801b0034024803f034a31fc49d866516224ca46368c8b142a22e40908c1080cb003401f804912ba2de201fc00d1d3600fa02ac00d0cbe012473d8b10807f00fc025d435001900fe024803f187e0474184804b017e0f84636404b80920034588871318d90126006865f25ee003402480a3009500f629283e118de23b40d7803c809700fc57e8adf007e012408e84270bc621245898aef0b0a19c2024c04915be00fc024800d0b3e04743fd8427062a173c1328ed31da20a648988b0e809301240cb804b005231ba025c049032e04745e2804b0612178c604404b807e30da024c00d023a00fc32f804b00922d8448180d513fe310461b858511720f945fd810b0242004a024c00d0cbe167c18485e3009244c4785924b00aa01944f7921700ed01968c7837912be0bec503850706e1012618485e316a20124106405598f21e24605404b801a197c5a08bc713ba012c5e581a5002604845d5918f0a4e2f12025cbc71682277409a8bb7061222b43f38211178a1ca48d68701175622e41068a17179e4e9463c403fa33e00360068055007e2c4c01f800d190e31bc0cb83e1142e012c63c403f807e1614032800d002a1e74380800b118e0392032c00d00a22b3202ac7b7001500fe01f8adf001a0146029800a807f00fc08e800d283a1e9c3988ac30bb20144072825128ae2b340248b5080a3002c006403f8222003401f85d900a22d8457e94570d5a0944096801101ca2a341d680d480a3006c00640498cde22e45b8403f80362eda006cb7d001a03e450c400d807e32340068c89034a320c03e87b718f500366468585007e0d840d48941162a003463883e5021500360068c43191a00fc641818900fa095463d834117a100fe609803f1629003658a8c71191a25040068c130cc60df45be8049143203bc8918c83024231ea024c96918e100fe4a08c8d117231c2016c6371fc23f747e8400b805a44c4000800b007e012c562403f805a44c4000800b007e0124025d26104190126000808d124e44c400d804f00aa066c61e403f811a00543d387310f3a1d4c38089390422013c09a9254805b000404680150f4e1cc4898801b01aa002c02087e71575002e0048001041a28a4000808d001600b419392c323e646ac431864f05fa4bc2016c00922620004046819b24da002c31c85e7003600543ce8701124e0e0c9148845208a09442ce802d0c5a041417a92c280730de4951895e8003000400a879d0e02002c03982510072161419a831d03c64b0a01cc00b00e6000400a87a70e621e7c3378585001244c400d804f0072022412c843f007e03545a78b6302162d9c233814900f100fe0048001002a1e9c3989131009e1e943b9803f132a25f43f68211234d00fe004801b000200543d387312262013c01c843f0b0a02243ce87530cde24e410889cd139613bc085866b139d00e651f8acb0fce26b2000c6392262006c005800900720d7c039827d00020944024804b00a200fc04280c5064204cc91240518c720d7c00081370181012e03b8b5b19ae02044ec403f803644c4004800b0072012403982510c72012c8228cd706421c04912872912ee00fc3f3932080971614044801b226200240058039009201cc128866f009e23e4320879d0f4e1cc40258b4302160382025cac3249a08444ca404980e609444ab88b50c7a1e7438080ed09de031c032804912b625f45a2834b16a90126a2b813c8073012415a93b30c0e002400d866f065a02a488b92912262002ca1786390b0a05ec1af807302660004128808528ae014401c8175135d01262c2866f0092445c025809d023d012e31c800b0bce172c024800b050218e4898801b001201c4128835f0002012c18a8085026e014401c817507263c12025c071276619bc0049131117202a403683790a62194c32a837124564f4a024c00900360ab400582810c7244c43378585009201c412880830b9601ec18a835f20de1904000804b0f3a) (ReplayFast.packedGroup 6 0x36a049c0a900b2083405c88b900a21b944a68435018e00048bc80530125001633186590172083402881a90b0a02a402c88b907ca042c7d3852b06fa21bc33188870d261804405814100d2061c002896d059e0ed2028c05100b2065c05440db91ca025206cc4010001035e050867681a70f1c20140d182da05c203dc321063e01ea066c54b0001032607e80a8815f06640004005800a02ba047c005011d031e00281b4818b00140744069800a01a2061c0050cd902fe0028a548177001443f40b9800a227a05bc005180d02d60028c96816300145ee40ab800a2c7a054c005171102960028c4c81470014652409f800a288204ec0051471026e00289c0813300145b74097800a2d7a04ac0051699024e0028b92811b00145f34089800a2ca2043c005166d02160028b06810700144334081800a307203fc00515f501ee0028bb480e700146134071800a2bb2036c0051415019600289fc80bf00145594059800a2b6a028c00513ad00fe0028a6a805700144f5401d800a28aa00dc00519550056002801b18d244c40158c35003a001400d8c69005630d400a809e8057001400d8c690056036459d402b800a006c6348663041a005451e8cbf007e0014016801b18d203bc655401b800a08340158059064e00b47208183002a28f48988ccf0422006c65f85ff0d9a1cbc0284059800a00ac02c8ccf0cc232ac0618b3a80b300141068015147a006c5fc8cbf274a1c0439480518fce2b1a016c005167500ae002802d0056333a016c005186a083400a8a3d0422006c65f8ba3112600040c18d870a964a2200dc005003500ae0028c350f6e00140d280010cc2083400a8a3d024232fa00dc02b16750056002817e80234c54000400b864e18c2001c0f70005002633783cf00fd0016028800900be00142ec800b0cde01cc1f09171002202045708151096e00b43ec401180160f84567400f86122b72004c05f1976017c337800f0272003400a879d0ec623940ab833d0b16167c0088da5013a03ec04d800907aa03cc0ce84a10f724d14837823504ea12bc2e38001086a38ec7818ef30a060b9c83d4009801245041a3814280230194008805900ca004402f800f0b16006c038806d027d006e00882510cde04e400680150f4a1dcc3ce870111ca02ac0d68259126e03b404d801b07fe3f9c271406780ce2532032c05f001e019400540719fea261a032c3d300c9003e0078071109a08f441f406d8b2e22f47fa87b880bf002c029867d00150016002805114a5001602f858500da002c93d800480db0f74005405f80160f741f0801104a2017c00280150f3a1c048228a8480bf002c0298a3e80ab0b4c05d82d88097144c000404984a21cf40be403f8242000201ac805135d009e0d28000803718ac2f8400f8016001601a800f001a175c00d859b0009006e31c801b06bd003e00d80270cde00d41eb859907ce18e425a835f001d00d6072800a80271484000400f8c62090c3d68331084a236a004c00d0286128c87e8bde8003012c0078001007e3162000c04b001e00042a980130012128c0cb8b008013004c00680090096003c02480d509da126401a8bbd152a176c7a885df18b609940758c5c8097467c0044013880a004a024cfd70001003e0008fd700920cf401f80090cbe0e5c02583090c8a39ec3fd800f062a2cac14c92ed1659003e19e80090cbe39ec025830900021c4c000800f00523272025ca4d001200043898aaa809300d402a403f801241a400040359d3600260248b2f006a012c0048a7714c6020c0094009806a012c01f8009177a50743ce8701007e00d40008b01032e00a4008825100bd002601a85d90096000400480e504a2015431a945704922b4c12f8265032e048c5cb405580022b940cb8bd480970004025802900a9017e01f8b67208a300202ac001032e2e0401a801104a2025c00a404b806a00543ce8701000219bc58c804b04a236940438187130e1a0406d869f2585012e0008ad30cde0cd4822831d15ea0dec1b682b5136901260288034807f006c01acc9f0002065c598402d806a0ad448f4001a2620002007c03f17a90006007800100aa00b45b38a0318020c84009804b18be0124052813509da246a024c0550091012e02a800b00930f84623402d801e00b44e782110026022424c8b9b249614cc2b08a6307221e02016c001001e00b44fa832100260124519800b09e6175c0a5922480930004007802d13460c2400089f5286a268c32f8a2f0bc64bdc4f1402d8422004c24c8089005a012436f856506121ddc3808a89271a2ad41f08aaa809312642768fa50b96012410887e706121cb4397867f0ee61b9a024cab501462932016cc2b193e012c10891ad06122b02007c04f00aa000403b8c59001e2fa45958e9b00a23312007c3850026020c6628abf061200b474580dd1981000600089711656326445c8cc28003003c000807b00aa004c32f849900922d9c54a85db00be02949d2813509da224438287070ee21d5c3b9855d099a14cc32284af0c4a4a342ef84e30bf649cc62d405f80aa01240688b00809301ec007800100da08440248701274a017c65883e11939017e03d800f00260004036821100921c049338251274a126402a8da500de017c36f8b1907c209a2036c88b041a2e0445c8ad280931ddc009924b0932204a007c07b00da)))) (q (q (ReplayFast.packedGroup 6 0xf940028067006e180400440058982009405d801500160044002815509ca14cc01f8585265e01ec69f8033032e006c00f801307b603b44cc801d00e617a4a1f8189086a0a6c9248500801300cc00440138b0a0f9400940258022002c00a858501760f9400f802b0027004c071802507aa00dc0638fce805700540058005032e00fc00d80470056019401887530eee15743f68533105202da015c047001600140cb801b005a00ac38b87190ece1dcc06b85650a6601240c4820f0422012a024c7550016065c335801c8057006c023802d002a002c00f8005032e16141f2802b0122012400e862703124cbc3ba808d0a660e14025c82901a9012600a800b07ca006c00f802b0122011c01684b1248a4b82015c01b008e00b405d80150016001400f81970b0a0f942fb829b2302062400e84b125c214cc32d866307aa01b444a8f61005500b60238015001600140cb801b0b0a10d42fb829b005a1c648c0818909f63f6c00e402d802a161421a85f70536011c002801b0ee6157427d91810e2e3efc00a800b000a065c01f802d04a217a40c3404780360f6c079403180e6026468b402da08a026419d401f825e00b2005c005002a02ac005808912d200c2005c0bf000a007c005807e803f006c04480850156154c00a801f00d20f6c2f489ab017a10d407184b109164b8200fc0ab06c2005404a80890b0a167c00f825118ca4114988843501c61bfc03884b11f9613f4299819b2659007e2cf80ab030e005200dc01f0036401c043401f802a007c0558089000a00c604d8585001601fc03e80970061007e00f8004805f01dc013c02700fa004a016c58504b20aac05440278b0a0f949c6807d0dfe038c3d785f705360aac8c08183004b032c07280c7006d007e00a8011007e004400a80d92262010404e807d00ed006e0cb80118176006c0558585003e0044040894b00ea01aca34832d01ba0172008c01f0156006c00280bb005a131c0128051002204b406d812f004e088c10f8d09129a218407087c6804f09bca4f81e1015e037c68480a7129a10a406e80368023009408480a500a2017c0028321003e009c00d8585015602ec19b91ad0e02023c3948097019a00445618631009602c406e832910ae0172012c02d003e02ac0028fa7004a02e404f401f8036001400f809f005e020400c8110805f02ac00d843f00d6045c058835f012601a4023805e803f00b4055801b003e088c10f8d09129a2184122865c803f007c052805101560e0498580a3000a041c0408321003600bc7df810d00f20e140c180b104de04b40688a68805f007c05583812616028c002810701020c84258801b00a23dd42c29047208a04b412881db005e060c03c8755099603b40cd81dd06be4d5200fc0ab020e006c05d8833003e0124064401f8176001400d80ab020e020400f8837016a020c09683211f7e01e40c18058810702ac41b80b5020e020430b800480b3075c050817c805b006405a40258cc60484074400b804a00b400c80590186020c06280ab0b0a002c25780ef067609446d287bd01ea061a077c01925fa0222062c07100b203148988019013602240438085017e485a062c01901d2042c06240e9819a20a206dc105016903460cd80ec817b03cc04340b381e6013a054c2d908b617da029cce11c0e03bc704401980a6036c8cf80a91cf6177c2c1864f023200642ce812b117902a605483d7096a26241ee937702d242e2054c4b51faa0f841ee80e90c9a194405486470c8a4f1406883e707ae16542cd84d702e205540ac816f2802043c05980bd25222c745c5868329064a2a05ecdff006e02f433787f8821f1ed4301803681d303a408785df23dd043e96a80e9835a036e1f080aa8133019409a807280a30144055801b000a036c1568081021e03a404c809f022301f405a40e98c9a03a4066865a821f014c05540db803602ac328810f00a6036a087c58500a9036e00d80ab0c9a036c4a1808081b7094400d9117086a0014028864d021e036c32d410fa08a1bfc7e592c901af44f428081890039014605c852f0036029402893b3222e181c16f40518a5e006c326852d0a5206a402880ab0536009404086590c0201a42fd810f054e02ec05c80b501461f1c06b8251059241148dc810900be1c1438081830b9e19fc39481d70c3e24e4096855b14d1035e326810f0f8e009405c86511b4a185c09680d705b60b0c8ab817881af193406b865a821b029439581090735032e06580dd01c9009608380bb01560dec98580250571042e25880888117022c2e14109814a0c2402f41078052005202ec93700b9041609a809e8063038c0098b9f01ca012c01893f28003025c0668000801b0fb400640ff87de003207dc40f001903e6206800c81ef175400640f389320032077c419001903b6276800c81d7176c00640e989f214c2000c5150001039628c800081c7111400040e1888e000206fc19500010376224800081b7141400040cb89860002063c4c5000102e629180008153147c00040998a3a000204bc4bd0001025607180ca807b10c401e409399de09f201fc66f1171001610680930c0201a40548059017222e402881a90b0a0f9408580c7000a026404b803f030e0d9412c809511ca002444a4093800a02640548059041a02e445c809707ca01443728067018e024c3b4871b12a2) (q (ReplayFast.packedGroup 6 0xdc00b808500c20224019809b0b3e02ac0d480ed01e63b447768f7f1dd2196c07f8f911dca000c74740178032026c13291310612178c76882991636371403b400f801a00cc898801b001e0c2400b80b31e26012c011401b803600dc036800f0612005c2499131009e128c36f89d3032e2b5a011c037002e34d402880a88037006c898804e8037167c00b85530066006c2fd80f3041a4ecc4a691f3233605ac22a84a2803700cc07b800f002e0c24079861f0f221dcc06280be802f00cc00c80372262013c04d829901da04bc0128f7316fd003e0078064802b03b4768400f803244c40278051013601d40428033006203b40798079015602dc77680491da204bc00c8037013a0bfc2cf8085008e44c402880ab0ca6013c05b80ed01e63bb4251819708c601fc05a8d3b1b223a3c2cb902903621a4c02b400d801628fc01b801504a201b404e8047025e0144404820d00de161408080550ba2297c1558d3f15b1002e0288037008e018c898801504a200dc036802f0156002c5588aaf103e2ab4251802300de03b4776800f0146034c11b804502623cfc0068016801700dc00a82512262018c017806d1f9a065c005801b00a6265c53e802700de29b2029c0ed028a02f2005d1310666011409a8131001626944d487bb134e02b4076863700a5018e00c9131002a00dc5298a491482292c4008a4f053201b418f8a510c6e246c0228131015a014e31480d8808303b42ae402f803200bc0cb8aa8802b00dc04e8015008201f40314041803200540478075010a018c0408073004e00fc0294015a262030c00a804f0182006e4d28019105a0104556801b1589030689881971559005600c80c3018200dc04e8015032e00bc06589950422033c06380c8819f1e04398820d073a0e1418c8a58819303243f640cb8032030c00a8197005e030401b92670e0e1dcc06380a10a661574064c04701d9031e02380f2802b0064063802f0182297c4cf8015006603b2063c0c701860e04060833d006e297c07e8a850dfe1c043d787290b36496a063c0c300522ac2061c019006e02740609131149e28fc14c80151326030c93387070ee6186c2ae80c58a660282061ca3f2622290c6e28a48818303040288a4080fb01f47bb8080818303040288a56818300640288a75101e29f45398197007e265c0138a6c817f03cc2ae40bd819a028205cc0f3010502c600889f2814f0044514401d9ede007204ec09d0039029600889b680af338c6f982891bd5012e00280a68093001405240438162183a01dc0190109002ea2e8a56800f00445134001a262001c04d804b0076000400c800a800302e432981c5000100ee01980070136012c02b800f009e0064020800b0c2e4c9403b87591b8a1c248a0831d0075003e05f80190066010c00e80070136012c0b4800b001e065c1344043800e007404d804b0092010c05e40bf80660074003809b0096012402180ed017b00740b98d350153166c75f828f050a3c4c776806d1c5d012600c8049000e026c005804a80930064003801d02d2010c05480bd14f201040278dd50e0e1d5c9928048817b001c00e809b02d205cc05e8d351c6a030432981d3038a02fa060c01d02d238d40ea81c7017f36bc74186b1164102f6019809b003203b45258f77155100ee19b804e801f015c87e803b271500160b080048013002400740558012015205dc009105502de00480c0816b002411940b180122072057c00920e902ae3fd8004815313ac00240a7801234e2052c0092271028e97980048143492c002409f9e16001204ec6430009026e32f8004813300244ed40978012281204ac00918c1024e0048bc2812300245dc408f80122062046c0090fb502260048840810f0024453408580120352041c009189102060048a9080ff00244e3407d8012266a03dc009136101e60048b6a80eb002452d407380122a6a038c009141101b62ef800480d700245e0406980122b72033c009062901960048aca80c70024522406180122c0a02fc009160901760048bbe80b700244f6405980122ea2029c0091501014674d8004809719140024049819a025c27240478bca0012021c35b0009001e00292e9000d00de7d28004800f001400e80371c12381c0238e0301f633840b78db9127e37740f38f8701ce35bc003835b22ae37c403180491bd20b842cd8de300860a0c11b88f701fe1b740304049800a3e1c06785df04fd011e0028047003a00dc70486430ba1011e00280370bbe382201bc5cb008e00dc6f8948700a5011e70180f91c0d00de01b85cb21e2167c2e08de90516014c00e816f1b720edc6fe40378c26382a019d2e9000900c673d8004805700ac016402f80222682016c01113c100ae5e9819715c5009600889cc803f0064134401da172001200dc03f005d005600292670e0e1dcc1b3924a802703cc36f4011802200149748009000a03ac06a83090cbe44c402082110fce03cc396872f0cfe1dcc30f888f0ac100460088a75000a4ba41ad815b253610242fc40118012035489880410422002400291310082035419e92e901e6197c7d28a611cf60c7c55c863700220e7402d87030e561cbc13482510e1e1dcc55d83430ac22db403781470a66034c27440118012001432f80d5070a2a1c52583191575002e2ca86928013467c002c019017600540058011003e) (ReplayFast.packedGroup 4 0x1400a802d22620c244f280f301da027c2fd861f0f221dcc96480be802b44c42cf8051000600340098005015600dc2e5803301360064132859f0612178c04f865b0bf614cc00b8789146e029c0218014802f006403b80b101e632bc020400580060034028859f0702065c0268017261a026c01984a304ca167c18485e3000a01dc4a18ca2800b006404d80f31dda3b3c076800512be305200bc003001a00641848197070200cc0289131094600ac5eb8bdb01da03cc04f802900023c4c3048607003a04b4057804b011625aa009c00f000600340288012802300640d48011026a1c043a992548027167c00c809b226200cc0d48011026a196c0098337063a00e499180f301da0c2436f4013803206a4008813525fa12c40664009803206a4008863704ca4e943828771013e17ec2d586250041000e007800b00a2006400180a5001e002403d8135006e01a4132805f0b0a16943498deb053244c40304009803200dc03380030b3e002405d8051006a26fc2d291311da20a644dd400980a20064019803722620c240048ae70532004a004c019001e167c00180a522620c2409a806704ca485c0558de501e22cd2001c051003244c42cf80ab006e019c006800315ce002414c803301e63c4c7be859b0de9000e00c800d04ca167c055913100ce))) (q (ReplayFast.packedGroup 3 0x1b7c4f38ae9032e2f62001c03700da000400180ed17e1003601b806d000200ec076809480130c2403540078032324a002c019000d000e00c8be2800301440068005000600040cb80910032065c0198381010a167c19e8265009a4c3405c84a31dda03b404140018032167c000833d015644c400680370b96000c0198265000a02140078009011a025c07980ed1dda012405a84a3070e3a3c0388585013e00fc67f8693007a016c0818deb11de0e3c1188d908003006400280850006003c0198013026a44c4028805d010e03cc00084a30126009c01f8058802700140288098800b006404d800d0026014401b80330b96) (q (ReplayFast.packedGroup 2 0xdc03680010012004c04a800b80160e1403b8b33194200fc665400b800200dc036800f001602547f08b330e52004451a81971941004e0288037014214cc04f85fb001201b405585cb001e002c07980bf0eee1dec380867f24ce187c141828f1dda00f46884009806e01b4007800b000201ac5f8800901e6) (ReplayFast.packedGroup 1 0xcc89880370012000c076801f006e01b40008005032e001a001c0510012000c0068001006e01b4005400980a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35619 : (runProg 6 (evenMask 217) (s35619,get4 s35619 0) p35619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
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
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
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
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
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
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4121 u22 22) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4981,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),Z5513,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u127 Z2862 127),(R Z7143 u95 95),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z194,(R Z4274 u90 90),Z194,Z194⟩,⟨Z969,(R Z5102 u84 84),Z969,Z969⟩,⟨(R u71 Z2010 71),(R Z5683 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,Z7383,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4422,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z5239 u22 22),Z1187,Z1187⟩,⟨(R (R Z2319 u46 46) u61 61),Z6791,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3564,Z7680,Z3564,Z3564⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4659 u53 53),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5365 u38 38) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),(R Z6936 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4146 u38 38) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R Z5010 u38 38),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u98 Z1847 98),Z5544,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,Z4315,Z287,Z287⟩,⟨(R Z1049 u53 53),(R Z5131 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2074,(R Z5733 u38 38),Z2074,Z2074⟩,⟨Z3384,(R Z7451 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5269 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2382 126),(R Z6843 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,(R (R Z7750 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z647,(R Z4911 u84 84),Z647,Z647⟩,⟨Z1643,(R Z5401 u90 90),Z1643,Z1643⟩,⟨Z2619,(R Z6999 u28 28),Z2619,Z2619⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4201 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z5058 u22 22) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R Z5594 u53 53),Z1902,Z1902⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7295,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4343,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5170 u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5818,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,Z7559,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z479 76),Z4508,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1363 u28 28),(R Z5315 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2428 107),Z6886,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3656,Z7825,Z3656,Z3656⟩⟩,⟨⟨Z681,(R Z4935 u22 22),Z681,Z681⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5438,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2658,Z7055,Z2658,Z2658⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4240 u22 22) u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,(R (R Z5078 u84 84) u90 90),Z922,Z922⟩,⟨(R u98 Z1963 98),Z5633,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7333 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4379 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5211 u22 22) u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3498,(R Z7595 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z535 107),Z4564,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1447,(R Z5340 u90 90),Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z6910,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z704,Z4956,Z704,Z704⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5466,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u114 Z2695 114),(R Z7085 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4128 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,(R Z4987 u53 53),Z761,Z761⟩,⟨Z1824,(R Z5521 u38 38),Z1824,Z1824⟩,⟨(R u127 Z2866 127),Z7165,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z5107 u84 84),Z976,Z976⟩,⟨(R u71 Z2018 71),Z5691,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z7409,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4430,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1200 56),(R (R Z5247 u22 22) u38 38),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2330,Z6803,Z2330,Z2330⟩,⟨Z3570,(R (R Z7701 u95 95) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z609,(R Z4695 u53 53),Z609,Z609⟩,⟨Z1556,(R (R Z5371 u38 38) u90 90),Z1556,Z1556⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6944,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4152 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,(R Z5017 u53 53),Z798,Z798⟩,⟨Z1854,Z5559,Z1854,Z1854⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7254 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z292,Z4322,Z292,Z292⟩,⟨Z1054,(R (R Z5138 u38 38) u84 84),Z1054,Z1054⟩,⟨(R Z2080 u120 120),(R Z5745 u38 38),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5275 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),(R (R Z6852 u95 95) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3615,(R (R Z7759 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z652,(R (R Z4917 u53 53) u84 84),Z652,Z652⟩,⟨Z1650,Z5418,Z1650,Z1650⟩,⟨Z2634,(R Z7018 u108 108),Z2634,Z2634⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4208 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,(R Z5601 u38 38),Z1914,Z1914⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7301,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z318 71),Z4352,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5193 u22 22) u90 90),Z1108,Z1108⟩,⟨Z2140,(R Z5833 u53 53),Z2140,Z2140⟩,⟨Z3452,Z7572,Z3452,Z3452⟩⟩,⟨⟨(R Z514 u12 12),(R Z4523 u38 38),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,(R Z5320 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2438 107),Z6890,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3690,Z7835,Z3690,Z3690⟩⟩,⟨⟨Z686,(R Z4940 u90 90),Z686,Z686⟩,⟨(R u65 Z1701 65),Z5446,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2665 u123 123),(R Z7059 u95 95),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R (R Z5084 u53 53) u84 84) u90 90),Z935,Z935⟩,⟨Z1977,(R Z5648 u53 53),Z1977,Z1977⟩,⟨(R u126 Z3306 126),Z7347,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4384,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5217 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6759,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3505,(R Z7614 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z575 76),(R Z4576 u53 53),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,Z6919,Z2488,Z2488⟩,Z3741⟩,⟨⟨(R u7 Z713 7),(R Z4962 u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1760 98),Z5481,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2757,Z7102,Z2757,Z2757⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4135 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z4994,Z774,Z774⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R u56 Z2884 56),Z7174,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R (R Z5116 u38 38) u84 84),Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z5710 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7421,Z3359,Z3359⟩⟩,⟨⟨Z386,Z4440,Z386,Z386⟩,⟨Z1222,(R Z5253 u22 22),Z1222,Z1222⟩,⟨Z2339,(R Z6814 u108 108),Z2339,Z2339⟩,⟨Z3579,Z7721,Z3579,Z3579⟩⟩,⟨⟨Z625,(R Z4716 u53 53),Z625,Z625⟩,⟨Z1574,(R (R Z5378 u53 53) u90 90),Z1574,Z1574⟩,⟨(R u121 Z2550 121),(R Z6967 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u53 53) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R Z5032 u53 53),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1863,Z5570,Z1863,Z1863⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7276,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z296,(R Z4327 u38 38),Z296,Z296⟩,⟨Z1062,(R (R (R Z5144 u38 38) u53 53) u84 84),Z1062,Z1062⟩,⟨(R u57 Z2089 57),(R Z5764 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z450,Z4485,Z450,Z450⟩,⟨(R Z1282 u90 90),(R Z5290 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2396,Z6866,Z2396,Z2396⟩,⟨Z3619,(R (R Z7778 u95 95) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z663,(R Z4924 u22 22),Z663,Z663⟩,⟨(R Z1654 u95 95),Z5423,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2642,(R Z7031 u108 108),Z2642,Z2642⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4215 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5068 u22 22) u84 84),Z864,Z864⟩,⟨Z1922,Z5610,Z1922,Z1922⟩,⟨(R u126 Z3209 126),(R Z7310 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5198 u22 22) u90 90),Z1116,Z1116⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z5864 u53 53),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3469,(R Z7584 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4540 u38 38) u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1391 u123 123),(R Z5328 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6895,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3707,(R Z7844 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z693,(R Z4945 u90 90),Z693,Z693⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5452,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2674,Z7068,Z2674,Z2674⟩,Z4064⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4259 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z943,(R Z5090 u84 84),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5661 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R Z7356 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5224 u22 22) u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z6769 u28 28),Z2256,Z2256⟩,⟨Z3517,(R Z7627 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z583 76),Z4624,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5352 u38 38) u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2500,(R Z6923 u95 95),Z2500,Z2500⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z4968 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),Z5489,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7123,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z781 u12 12),Z5000,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1838,(R Z5535 u38 38),Z1838,Z1838⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7182,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4300 u53 53) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z995 u28 28),(R Z5122 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u56 Z2047 56),(R Z5725 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3376,(R Z7446 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),Z4451,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5260 u22 22) u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z6829 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3595,(R Z7728 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z632,(R Z4907 u84 84),Z632,Z632⟩,⟨Z1614,(R (R Z5393 u53 53) u90 90),Z1614,Z1614⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6985,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4195 u22 22),Z35,Z35⟩,⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5588,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3071,(R Z7287 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4332,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,(R Z5152 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z462 u12 12),Z4494,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5305 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6879 u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3645,(R Z7789 u95 95),Z3645,Z3645⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4929 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5432 u38 38),Z1659,Z1659⟩,⟨Z2649,Z7048,Z2649,Z2649⟩,Z3955⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4227 u22 22),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u114 Z897 114),(R (R Z5074 u84 84) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u98 Z1955 98),Z5625,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z7326,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4371,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5204 u22 22) u53 53) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6724,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3475,(R Z7591 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4560,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1427,(R Z5333 u90 90),Z1427,Z1427⟩,⟨Z2463,Z6899,Z2463,Z2463⟩,⟨Z3715,(R Z7851 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z700,Z4952,Z700,Z700⟩,⟨(R u98 Z1749 98),(R Z5459 u38 38),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u56 Z2684 56),(R Z7073 u95 95),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z4071⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4264 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),(R Z5095 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5668 u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7364 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),Z4414,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5231 u22 22) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6779,Z2295,Z2295⟩,⟨Z3547,(R (R Z7648 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4643,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1535 126),(R Z5358 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2505 u108 108),Z6930,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3760⟩,⟨⟨(R u71 Z733 71),Z4974,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),(R Z5504 u53 53),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2771 u125 125),(R (R Z7133 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4108 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4123 u22 22) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4983,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5514,Z1814,Z1814⟩,⟨Z2863,Z7153,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z5103 u84 84),Z971,Z971⟩,⟨(R u71 Z2012 71),Z5685,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3339,(R Z7388 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),Z4424,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1189 56),(R Z5240 u22 22),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,(R Z7683 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R Z1547 u90 90),(R (R Z5366 u38 38) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6937 u95 95),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4148 u38 38) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),Z5013,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1848 98),Z5546,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4316,Z288,Z288⟩,⟨Z1050,(R Z5133 u84 84),Z1050,Z1050⟩,⟨(R Z2077 u120 120),(R (R Z5734 u38 38) u53 53),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3385,(R Z7459 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5270 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,(R Z7752 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z649,(R Z4913 u84 84),Z649,Z649⟩,⟨Z1644,(R (R Z5408 u53 53) u90 90),Z1644,Z1644⟩,⟨Z2620,(R (R Z7005 u95 95) u108 108),Z2620,Z2620⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4203 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z5059 u22 22) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z5596,Z1903,Z1903⟩,⟨Z3115,(R Z7297 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),Z4344,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1104,(R Z5173 u84 84),Z1104,Z1104⟩,⟨(R u121 Z2126 121),(R Z5819 u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7561 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z481 76),(R Z4514 u38 38),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),(R (R Z5316 u38 38) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2430 127),Z6887,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3658,(R Z7828 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z683,(R Z4937 u90 90),Z683,Z683⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5439 u53 53),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2660 u123 123),Z7056,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4246 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R (R Z5080 u84 84) u90 90),Z924,Z924⟩,⟨Z1965,(R Z5634 u53 53),Z1965,Z1965⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7336,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4380 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5212 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6744 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3500,(R Z7596 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u107 Z538 107),Z4570,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1461,(R (R Z5341 u38 38) u90 90),Z1461,Z1461⟩,⟨(R Z2479 u64 64),Z6915,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3735⟩,⟨⟨Z705,Z4958,Z705,Z705⟩,⟨(R u98 Z1756 98),Z5468,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2700,Z7090,Z2700,Z2700⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z762,Z4989,Z762,Z762⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨(R u127 Z2868 127),Z7166,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,(R Z5108 u84 84),Z977,Z977⟩,⟨(R u71 Z2019 71),(R Z5698 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7412,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),Z4431,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1201 56),(R Z5248 u22 22),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2332,(R Z6808 u28 28),Z2332,Z2332⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨Z1558,(R Z5374 u90 90),Z1558,Z1558⟩,⟨(R u121 Z2544 121),(R Z6961 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,Z5019,Z800,Z800⟩,⟨(R u98 Z1856 98),Z5564,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u121 Z2961 121),(R Z7255 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,Z4323,Z293,Z293⟩,⟨Z1056,(R (R Z5140 u38 38) u84 84),Z1056,Z1056⟩,⟨(R Z2081 u120 120),(R (R Z5748 u38 38) u53 53),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3412,Z7496,Z3412,Z3412⟩⟩,⟨⟨Z436,Z4475,Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5285 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),Z6863,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,(R Z7761 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z653,(R Z4919 u84 84),Z653,Z653⟩,⟨Z1651,Z5419,Z1651,Z1651⟩,⟨Z2635,Z7019,Z2635,Z2635⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4211 u22 22) u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5063 u22 22) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z5604 u38 38) u53 53),Z1919,Z1919⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7303 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4353 u53 53),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R (R Z5195 u22 22) u90 90),Z1110,Z1110⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z5843 u53 53),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3454,(R Z7578 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4526 u38 38),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1381,(R (R Z5323 u53 53) u90 90),Z1381,Z1381⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6891 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3691,(R Z7837 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z687,(R (R Z4941 u38 38) u90 90),Z687,Z687⟩,⟨(R u65 Z1703 65),Z5447,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7061,Z2666,Z2666⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z5086 u84 84) u90 90),Z938,Z938⟩,⟨(R u7 Z1981 7),(R Z5655 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7349 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4391,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5218 u22 22) u53 53),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6760 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3506,Z7616,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z577 76),Z4581,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1490,(R Z5347 u90 90),Z1490,Z1490⟩,⟨Z2489,Z6920,Z2489,Z2489⟩,Z3750⟩,⟨⟨(R u7 Z714 7),Z4964,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨Z2758,(R Z7103 u108 108),Z2758,Z2758⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z4995,Z778,Z778⟩,⟨Z1835,Z5530,Z1835,Z1835⟩,⟨(R u56 Z2885 56),Z7175,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z247,(R (R Z4297 u53 53) u90 90),Z247,Z247⟩,⟨Z986,(R Z5117 u84 84),Z986,Z986⟩,⟨Z2030,(R Z5712 u38 38),Z2030,Z2030⟩,⟨Z3372,(R Z7424 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z387,Z4441,Z387,Z387⟩,⟨(R Z1229 u84 84),(R (R Z5254 u22 22) u53 53),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u125 125),Z6815,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3589,(R Z7723 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z628,(R (R Z4904 u22 22) u84 84),Z628,Z628⟩,⟨(R Z1578 u63 63),(R Z5380 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2551 121),(R Z6972 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z5034,Z808,Z808⟩,⟨(R Z1869 u108 108),Z5579,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3020 57),Z7281,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z298,(R Z4328 u38 38),Z298,Z298⟩,⟨Z1064,(R (R Z5146 u38 38) u84 84),Z1064,Z1064⟩,⟨(R u57 Z2100 57),Z5766,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨Z457,Z4486,Z457,Z457⟩,⟨Z1296,(R Z5293 u22 22),Z1296,Z1296⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,⟨Z3620,(R Z7780 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R Z673 u30 30),(R Z4925 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1655 u95 95),Z5424,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2643,(R Z7032 u108 108),Z2643,Z2643⟩,Z3915⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4216 u22 22),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z866,(R (R (R Z5069 u22 22) u53 53) u84 84),Z866,Z866⟩,⟨Z1923,Z5612,Z1923,Z1923⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7314,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4363,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R (R Z5200 u22 22) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u98 Z2167 98),Z6713,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3470,Z7586,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z522 76),(R Z4547 u38 38),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5329 u38 38) u90 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3708,(R Z7845 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z695,(R Z4947 u90 90),Z695,Z695⟩,⟨(R u98 Z1743 98),(R Z5454 u38 38),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2675,Z7069,Z2675,Z2675⟩,Z4066⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4260 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z954,(R (R Z5091 u38 38) u84 84),Z954,Z954⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R (R Z7358 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5225 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,Z6772,Z2259,Z2259⟩,⟨Z3519,(R Z7628 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z586 76),Z4631,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1498 u125 125),(R Z5353 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2501 u108 108),Z6925,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),Z4969,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5490 u53 53),Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7124 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u12 12),(R Z5002 u38 38),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1839 u34 34),(R (R Z5538 u38 38) u53 53),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7184 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4306 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1023,(R (R Z5123 u53 53) u84 84),Z1023,Z1023⟩,⟨Z2048,(R Z5727 u38 38),Z2048,Z2048⟩,⟨Z3378,(R Z7447 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),Z4452,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5261 u22 22) u38 38),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),Z6832,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3596,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z635,(R Z4908 u84 84),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5395 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6987,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z5049,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),Z5590,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7288 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4339,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,(R (R Z5153 u53 53) u84 84),Z1073,Z1073⟩,⟨(R u121 Z2119 121),(R Z5779 u53 53),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z7547,Z3430,Z3430⟩⟩,⟨⟨(R Z464 u12 12),Z4496,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5308 u22 22) u53 53),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u63 63),Z6881,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3647,(R (R Z7792 u95 95) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4930 u22 22),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7051,Z2651,Z2651⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4228 u22 22),Z88,Z88⟩,⟨(R u114 Z909 114),(R (R Z5075 u84 84) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u98 Z1957 98),Z5627,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z7327,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4372,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R Z5206 u22 22) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2226 107),(R Z6727 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4561,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u76 Z1430 76),(R Z5335 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2472,Z6900,Z2472,Z2472⟩,Z3725⟩,⟨⟨Z701,Z4953,Z701,Z701⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R Z5460 u38 38) u53 53),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u56 Z2685 56),Z7075,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4072⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4266 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z966 u84 84),(R Z5097 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R (R Z7366 u95 95) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4415,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5233 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3548,(R Z7650 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4644,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1536 126),(R (R Z5359 u53 53) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2506 u108 108),Z6932,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3761⟩,⟨⟨(R u71 Z736 71),(R Z4975 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1796 107),Z5509,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2825,(R Z7135 u28 28),Z2825,Z2825⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4124 u22 22) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z754 u95 95),Z4984,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨Z2864,Z7156,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R (R Z5104 u38 38) u84 84),Z973,Z973⟩,⟨(R u71 Z2013 71),Z5688,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7393 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R Z4427 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1191 56),(R (R Z5243 u22 22) u53 53),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2323,Z6801,Z2323,Z2323⟩,⟨Z3568,(R (R Z7693 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z603,Z4667,Z603,Z603⟩,⟨Z1554,(R (R Z5368 u38 38) u90 90),Z1554,Z1554⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6939,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),Z5014,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1850,(R Z5547 u53 53),Z1850,Z1850⟩,⟨(R u57 Z2945 57),Z7243,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,Z4319,Z289,Z289⟩,⟨Z1051,(R (R Z5134 u53 53) u84 84),Z1051,Z1051⟩,⟨Z2078,(R Z5736 u38 38),Z2078,Z2078⟩,⟨Z3386,Z7472,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5272 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z6846 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z650,(R Z4914 u84 84),Z650,Z650⟩,⟨Z1646,(R Z5410 u90 90),Z1646,Z1646⟩,⟨Z2623,Z7016,Z2623,Z2623⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4206 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z5060 u22 22) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R Z5598 u38 38),Z1905,Z1905⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z7298 u95 95),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z5174 u53 53) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z7564,Z3447,Z3447⟩⟩,⟨⟨(R Z491 u90 90),(R Z4515 u38 38),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5317 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6888,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3663,Z7830,Z3663,Z3663⟩⟩,⟨⟨Z684,(R Z4938 u90 90),Z684,Z684⟩,⟨(R u65 Z1698 65),(R Z5443 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),Z7057,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4247 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R (R Z5081 u84 84) u90 90),Z926,Z926⟩,⟨(R u98 Z1968 98),Z5636,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u126 Z3302 126),Z7337,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4382,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5214 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6748,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3501,(R (R Z7601 u95 95) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z573 76),Z4571,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5342 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6917,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u7 Z707 7),Z4959,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5469 u53 53),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u114 Z2706 114),Z7096,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4131 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z768,(R Z4991 u38 38),Z768,Z768⟩,⟨Z1826,Z5524,Z1826,Z1826⟩,⟨(R u127 Z2869 127),(R Z7168 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R Z5113 u84 84),Z980,Z980⟩,⟨(R u71 Z2021 71),(R Z5703 u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),Z4432,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u22 22),(R Z5250 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3574,(R Z7714 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨Z1564,(R Z5375 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z6964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4164 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),Z5029,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1857 98),Z5567,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,Z4324,Z294,Z294⟩,⟨Z1058,(R (R Z5141 u38 38) u84 84),Z1058,Z1058⟩,⟨(R Z2082 u120 120),Z5761,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3413,(R Z7497 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5287 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),Z6864,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3617,(R (R Z7764 u28 28) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z654,(R (R Z4921 u22 22) u90 90),Z654,Z654⟩,⟨Z1652,(R Z5420 u38 38),Z1652,Z1652⟩,⟨Z2638,Z7020,Z2638,Z2638⟩,Z3875⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4212 u22 22) u38 38),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z856 65),(R (R Z5065 u22 22) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R Z5606 u38 38),Z1920,Z1920⟩,⟨(R u126 Z3202 126),Z7305,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4355 u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1113,(R (R Z5196 u22 22) u90 90),Z1113,Z1113⟩,⟨(R (R Z2159 u46 46) u58 58),Z5845,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3456,Z7581,Z3456,Z3456⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4535 u38 38),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5325 u90 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u107 Z2440 107),(R Z6892 u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3692,(R Z7838 u108 108),Z3692,Z3692⟩⟩,⟨⟨Z689,(R Z4942 u90 90),Z689,Z689⟩,⟨(R u65 Z1704 65),Z5449,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2671 56),(R Z7064 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4062⟩⟩,⟨⟨⟨Z141,(R Z4256 u90 90),Z141,Z141⟩,⟨Z940,(R Z5088 u84 84),Z940,Z940⟩,⟨(R u7 Z1984 7),(R Z5658 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R (R Z7353 u28 28) u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5220 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z6764,Z2253,Z2253⟩,⟨Z3510,(R Z7623 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z578 76),Z4582,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5348 u53 53) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2490,Z6921,Z2490,Z2490⟩,Z3752⟩,⟨⟨(R u7 Z716 7),Z4966,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R Z5484 u53 53),Z1768,Z1768⟩,⟨Z2761,(R Z7114 u108 108),Z2761,Z2761⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4138 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),Z4997,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1836,(R Z5532 u38 38),Z1836,Z1836⟩,⟨(R u56 Z2888 56),Z7176,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4298 u53 53) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z989,(R Z5119 u84 84),Z989,Z989⟩,⟨Z2035,(R (R Z5713 u38 38) u53 53),Z2035,Z2035⟩,⟨Z3373,Z7439,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5256 u22 22),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),Z6818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3591,Z7725,Z3591,Z3591⟩⟩,⟨⟨Z629,(R (R Z4905 u84 84) u90 90),Z629,Z629⟩,⟨(R Z1579 u63 63),(R Z5390 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6976,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4191 u22 22) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5037,Z811,Z811⟩,⟨Z1871,(R Z5582 u53 53),Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7283 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4329,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R Z5149 u84 84),Z1067,Z1067⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5769,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,(R Z7518 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5294 u22 22) u53 53),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2403,(R Z6874 u108 108),Z2403,Z2403⟩,⟨Z3642,(R Z7785 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4926 u22 22) u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1656 u95 95),Z5429,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2645,Z7037,Z2645,Z2645⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4223 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u22 22),(R (R Z5071 u22 22) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u98 Z1951 98),(R Z5613 u53 53),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 Z3245 127),Z7321,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R (R Z5201 u22 22) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u98 Z2171 98),Z6715,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3471,(R (R Z7588 u28 28) u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4548 u38 38),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5330 u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2459,(R Z6897 u108 108),Z2459,Z2459⟩,⟨Z3710,Z7848,Z3710,Z3710⟩⟩,⟨⟨Z696,(R (R Z4948 u53 53) u90 90),Z696,Z696⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5456 u38 38),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2676,Z7070,Z2676,Z2676⟩,Z4067⟩⟩,⟨⟨⟨Z164,(R Z4262 u90 90),Z164,Z164⟩,⟨Z958,(R Z5092 u84 84),Z958,Z958⟩,⟨(R u7 Z1992 7),Z5665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R Z7359 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),(R Z4407 u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5227 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6773,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z589 76),(R Z4635 u53 53),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5355 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2502 u108 108),Z6926,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3758⟩,⟨⟨(R u7 Z723 7),Z4971,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),Z5492,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7126,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z784 u12 12),(R Z5005 u38 38),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1844 u34 34),(R Z5540 u38 38),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u56 Z2897 56),Z7186,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4307 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1044 u22 22),(R (R Z5127 u38 38) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u56 Z2050 56),(R (R Z5728 u38 38) u53 53),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3380,(R (R Z7449 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R Z4455 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1235,Z1235⟩,⟨(R u126 Z2377 126),(R Z6835 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3606,(R (R Z7739 u28 28) u95 95),Z3606,Z3606⟩⟩,⟨⟨Z644,(R Z4909 u84 84),Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5398 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z6992 u28 28) u95 95),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4199 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5052 u53 53),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5591,Z1899,Z1899⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7293,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4340,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1074,(R Z5155 u84 84),Z1074,Z1074⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5781,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,(R Z7548 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z467 76),(R Z4498 u53 53),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,(R Z5313 u90 90),Z1341,Z1341⟩,⟨(R (R Z2426 u43 43) u63 63),Z6884,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3649,Z7821,Z3649,Z3649⟩⟩,⟨⟨Z679,(R Z4932 u22 22),Z679,Z679⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5435,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2652,Z7053,Z2652,Z2652⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4235 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,(R Z5628 u53 53),Z1959,Z1959⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z7328 u108 108),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4376,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5209 u22 22),Z1129,Z1129⟩,⟨(R u107 Z2228 107),Z6732,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3491,(R (R Z7593 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z531,Z4562,Z531,Z531⟩,⟨(R u76 Z1439 76),(R (R Z5336 u53 53) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6901,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3727⟩,⟨⟨Z702,Z4954,Z702,Z702⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z5462 u38 38),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2686,Z7077,Z2686,Z2686⟩,Z4074⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4271 u38 38) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R (R Z5098 u53 53) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z5680,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),Z4416,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5235 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3550,Z7671,Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4654,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u126 Z1541 126),(R Z5361 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6933,Z2507,Z2507⟩,Z3762⟩,⟨⟨(R u71 Z740 71),Z4977,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),(R Z5510 u38 38),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2832 56),(R Z7140 u95 95),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4127 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4986,Z758,Z758⟩,⟨Z1823,Z5519,Z1823,Z1823⟩,⟨(R u127 Z2865 127),(R Z7163 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R Z5105 u84 84),Z974,Z974⟩,⟨(R u71 Z2016 71),(R Z5689 u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7398,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),Z4429,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1199,(R Z5245 u22 22),Z1199,Z1199⟩,⟨Z2325,(R Z6802 u108 108),Z2325,Z2325⟩,⟨Z3569,(R Z7695 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z606,Z4668,Z606,Z606⟩,⟨Z1555,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1555,Z1555⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6942 u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4151 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),Z5016,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R u57 Z2947 57),Z7246,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,Z4320,Z290,Z290⟩,⟨Z1053,(R Z5136 u84 84),Z1053,Z1053⟩,⟨(R Z2079 u120 120),(R (R Z5743 u38 38) u53 53),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),Z4473,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5273 u22 22) u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),(R Z6849 u95 95),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,(R Z7757 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z651,(R Z4916 u84 84),Z651,Z651⟩,⟨Z1649,(R (R Z5413 u53 53) u90 90),Z1649,Z1649⟩,⟨Z2632,Z7017,Z2632,Z2632⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4207 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5061 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,(R Z5600 u38 38),Z1911,Z1911⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z7300,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4351,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R (R Z5188 u53 53) u84 84),Z1107,Z1107⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z493,(R Z4522 u38 38),Z493,Z493⟩,⟨Z1369,(R Z5319 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2434 107),Z6889,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3689,Z7832,Z3689,Z3689⟩⟩,⟨⟨Z685,(R Z4939 u90 90),Z685,Z685⟩,⟨(R u65 Z1700 65),Z5444,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),(R Z7058 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4248 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R (R Z5083 u84 84) u90 90),Z932,Z932⟩,⟨(R Z1974 u118 118),Z5645,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3303 126),Z7341,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,Z4383,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5215 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6757,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3503,Z7613,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z574 76),(R Z4575 u53 53),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5344 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,Z6918,Z2482,Z2482⟩,Z3739⟩,⟨⟨(R u7 Z710 7),Z4961,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5471,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4132 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,Z4992,Z773,Z773⟩,⟨Z1827,Z5525,Z1827,Z1827⟩,⟨(R Z2874 u120 120),Z7173,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R Z5115 u84 84),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5709 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R Z7419 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4438,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R Z5251 u22 22),Z1210,Z1210⟩,⟨Z2336,Z6813,Z2336,Z2336⟩,⟨Z3575,Z7716,Z3575,Z3575⟩⟩,⟨⟨Z621,(R Z4715 u53 53),Z621,Z621⟩,⟨Z1565,(R Z5377 u90 90),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6966,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),Z5031,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1860 98),(R Z5568 u53 53),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 Z2963 121),(R Z7274 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z295,(R Z4326 u38 38),Z295,Z295⟩,⟨Z1060,(R (R Z5143 u38 38) u84 84),Z1060,Z1060⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨Z3415,Z7498,Z3415,Z3415⟩⟩,⟨⟨Z446,Z4484,Z446,Z446⟩,⟨(R u121 Z1280 121),(R (R Z5288 u22 22) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),(R Z6865 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,(R Z7766 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z657,(R Z4922 u22 22),Z657,Z657⟩,⟨(R Z1653 u95 95),Z5421,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2640,(R Z7027 u108 108),Z2640,Z2640⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R (R Z5066 u22 22) u84 84),Z859,Z859⟩,⟨Z1921,Z5609,Z1921,Z1921⟩,⟨(R u126 Z3203 126),Z7307,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4356 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1114,Z1114⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5848 u53 53),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4539 u38 38) u53 53),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5327 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6894,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3696,(R Z7843 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z692,(R Z4944 u90 90),Z692,Z692⟩,⟨(R u98 Z1739 98),(R Z5450 u53 53),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u56 Z2673 56),Z7066,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z4063⟩⟩,⟨⟨⟨Z160,(R Z4258 u90 90),Z160,Z160⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨(R u7 Z1986 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),Z4396,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5223 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6766,Z2254,Z2254⟩,⟨Z3512,Z7625,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z580 76),Z4583,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5350 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2495,(R Z6922 u28 28),Z2495,Z2495⟩,Z3754⟩,⟨⟨(R u7 Z719 7),Z4967,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,Z5486,Z1771,Z1771⟩,⟨Z2764,Z7116,Z2764,Z2764⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R Z4998 u53 53),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1837,(R Z5534 u38 38),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7178 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4299 u53 53) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z992 u28 28),(R Z5120 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u56 Z2038 56),(R Z5715 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3375,(R (R Z7444 u28 28) u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z4444,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5258 u22 22) u38 38),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z6819 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3593,(R Z7727 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z631,(R Z4906 u84 84),Z631,Z631⟩,⟨Z1606,(R Z5392 u90 90),Z1606,Z1606⟩,⟨(R u114 Z2590 114),(R Z6978 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4192 u22 22) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z5038 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5587 u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3033 57),Z7285,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,(R Z5150 u84 84),Z1070,Z1070⟩,⟨(R u121 Z2115 121),(R Z5770 u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R (R Z7527 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z460,Z4488,Z460,Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5296 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u43 43),Z6876,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R (R Z7787 u95 95) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4927 u22 22),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u95 95),Z5431,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,Z3934⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4224 u22 22),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5073 u84 84) u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1952,Z5615,Z1952,Z1952⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7322 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4370,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R (R Z5203 u22 22) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u98 Z2180 98),Z6716,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),Z4558,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R Z5332 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2461,Z6898,Z2461,Z2461⟩,⟨Z3713,(R Z7849 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z699,(R Z4950 u90 90),Z699,Z699⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5457 u38 38),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u56 Z2683 56),(R Z7072 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4068⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4263 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z961,(R Z5094 u84 84),Z961,Z961⟩,⟨(R u7 Z1993 7),Z5667,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R Z7360 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),(R Z4408 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5228 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6775 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3524,(R Z7639 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z593 76),Z4642,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1530 126),(R Z5356 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2503 u108 108),(R Z6928 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3759⟩,⟨⟨(R u7 Z725 7),Z4972,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z5501,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7128 u28 28) u95 95),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4107 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4145 u38 38) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R (R Z5008 u38 38) u53 53),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 Z1845 98),Z5543,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7217 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z285,(R Z4308 u90 90),Z285,Z285⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5128 u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2052 u38 38),(R Z5730 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3382,(R Z7450 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5266 u22 22) u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),(R Z6841 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,(R Z7749 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z646,(R (R Z4910 u38 38) u84 84),Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5399 u53 53) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6997 u28 28) u108 108),Z2613,Z2613⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,Z5593,Z1900,Z1900⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7294,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4342,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,(R Z5165 u84 84),Z1075,Z1075⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5784 u53 53),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,(R Z7557 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z470 76),Z4506,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨(R (R Z2427 u43 43) u63 63),Z6885,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3651,(R Z7823 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z680,(R (R Z4933 u22 22) u53 53),Z680,Z680⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5436,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2655,Z7054,Z2655,Z2655⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4239 u22 22) u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R (R Z5077 u38 38) u84 84) u90 90),Z917,Z917⟩,⟨(R u98 Z1961 98),Z5630,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7330,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4378 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5210 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),Z6733,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3495,(R Z7594 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u107 Z532 107),Z4563,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5338 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6902,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3729⟩,⟨⟨Z703,(R Z4955 u38 38),Z703,Z703⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5465,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u114 Z2694 114),(R Z7078 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4076⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4272 u38 38) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R Z5100 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2007 71),Z5682,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,Z7381,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),Z4421,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5237 u22 22),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z6786,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,Z7676,Z3563,Z3563⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4655,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u126 Z1542 126),(R (R Z5363 u38 38) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2521 57),Z6934,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3763⟩,⟨⟨(R u71 Z742 71),Z4979,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),Z5511,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z7141 u95 95) u108 108),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35619 ok35619)
