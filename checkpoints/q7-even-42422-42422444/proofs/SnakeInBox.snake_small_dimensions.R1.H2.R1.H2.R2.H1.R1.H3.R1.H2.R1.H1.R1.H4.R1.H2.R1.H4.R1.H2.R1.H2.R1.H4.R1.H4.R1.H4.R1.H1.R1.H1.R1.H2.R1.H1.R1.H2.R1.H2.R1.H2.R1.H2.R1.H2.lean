import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s28044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436906507) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 16643735616) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 7969759128750899150860) (lf 6375989323) (lf 6375989323)) (node (lf 892989) (lf 8191327243009885143088) (lf 892989) (lf 892989))) (node (node (lf 106507) (lf 136353669611544) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 1117021364139409484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348761) (lf 7453367392674450538516) (lf 53332287348761) (lf 53332287348761)) (lf 3260711)) (node (node (lf 14026940553) (lf 1117015863359963164) (lf 14026940553) (lf 14026940553)) (node (lf 4362575901) (lf 5460866824533992112136) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 8781650060673777647638) (lf 141302345490641) (lf 141302345490641)) (lf 3391851)) (node (node (lf 18143888236557) (lf 1053942375476887606) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 855785093397463048) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458493610) (lf 7010510435711887654948) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 94563771711499))) (node (node (node (lf 1204359) (lf 85767678558232) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1053954476413370444) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223437) (lf 7674737324360576057356) (lf 6510223437) (lf 6510223437)) (node (lf 3318163) (lf 972891881070067792) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 16644866072) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1053967671358210132) (lf 12819243183) (lf 12819243183)) (node (lf 12765561280206010400794) (lf 7453178242589612261398) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3506497)) (node (node (lf 46731190542357) (lf 954857684640202796) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 7453151213295266594824) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7969786158045244817434) (lf 1859683) (lf 1859683)) (lf 3391869)) (node (node (lf 990879889489084564) (lf 1008906378532274230) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7969930299079227113608) (lf 6051198665889813790732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1067481769849749676) (lf 7305703377987562766374) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 116557292929088))) (node (node (node (lf 2483134469) (lf 100059853537304) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 15302459482) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7969669061156398088212) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 8191327257303536304202) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 954848888547180572) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 136355146186838) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804045) (lf 828753600967917590) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 84022336846697872777953286) (lf 918828888023990316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1459212463387459588) (lf 6125039683181291503624) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 125909249589412) (lf 7453250305681208459296) (lf 125909249589412) (lf 125909249589412)) (lf 100059182202891)) (node (node (lf 10805829783) (lf 116561655005248) (lf 10805829783) (lf 10805829783)) (node (lf 1053954476615417994) (lf 828744804203675660) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 892977) (lf 7674737338654227218470) (lf 892977) (lf 892977)) (lf 15302459403))) (node (node (node (lf 188423) (lf 112163608428568) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 1117009269511323724) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307415701) (lf 7969741118750436147220) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 1140957193) (lf 918820091930968092) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 16644882660) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 936849887629803542) (lf 1843297) (lf 1843297)) (lf 3277145)) (node (node (lf 48929945346057) (lf 136350985273388) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311429) (lf 828753600028393480) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 7674728328156437577760) (lf 1925227) (lf 1925227)) (lf 16644136984)) (node (node (lf 87046200935750735069642768) (lf 116554273030208) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306155323589) (lf 6493974566855176880140) (lf 130306155323589) (lf 130306155323589)) (node (lf 974903) (lf 936849889374634032) (lf 974903) (lf 974903)) (lf 15435743243)))) (node (node (node (node (lf 155659) (lf 16644866187) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 136354475016256) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 7305703363693911605260) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 936853188446388286) (lf 2105565) (lf 2105565))) (node (node (lf 1155211) (lf 15435743256) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 126458064978004) (lf 3288719403) (lf 3288719403)) (node (lf 123709622493385) (lf 8191246162823429537812) (lf 123709622493385) (lf 123709622493385)) (lf 3375405)) (node (node (lf 1204243) (lf 819749694476828716) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 6272523563778688778248) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961569) (lf 7305631313796454940698) (lf 123709890961569) (lf 123709890961569)) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1053952276182155318) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035941177349128326) (lf 8191210127429340741640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893035) (lf 828759099465662500) (lf 893035) (lf 893035)) (lf 126455380279307))) (node (node (node (lf 1335435) (lf 136349911056408) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 1008922878186094676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573321) (lf 8781559983183671934988) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 1071975470918910040) (lf 3383707) (lf 3383707))) (node (node (lf 6346382602072256233604) (lf 900814493943431196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 15301558358) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 828750302432985110) (lf 6241869909) (lf 6241869909)) (lf 3195205)) (node (node (lf 10182981044251920580612) (lf 125355868815404) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624713411) (lf 5903633718300100444168) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 8191264180520473935898) (lf 15369789603) (lf 15369789603)) (lf 3506557)) (node (node (lf 1302559) (lf 1008906378532306998) (lf 1302559) (lf 1302559)) (node (lf 972891882211803272) (lf 828743704692031500) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407411994831) (lf 855785095410728998) (lf 131407411994831) (lf 131407411994831)) (lf 6040322059))) (node (node (node (lf 4630814725) (lf 100061329932312) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 1053965471529648224) (lf 11611234467) (lf 11611234467)) (node (lf 116562394103954) (lf 6493974571253223391252) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293455) (lf 8781650092559614853200) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 125354795073564) (lf 1695889) (lf 1695889)) (node (lf 1507492) (lf 136354475016282) (lf 1507492) (lf 1507492)) (node (lf 6510338139) (lf 8191102048734865047574) (lf 6510338139) (lf 6510338139)) (lf 3211601)) (node (node (lf 84023517546408279781031942) (lf 1117004869317263404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907571876035) (lf 7969714090555602108424) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 7305703374689027883040) (lf 131407143526567) (lf 131407143526567)) (lf 13421969419)) (node (node (lf 12819095707) (lf 15302459456) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 7674521151578461880332) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 8191327237512327004198) (lf 958563) (lf 958563)) (lf 112156226453515))) (node (node (node (lf 1237127) (lf 123158724870168) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 126457528107084) (lf 97318390292645) (lf 97318390292645)) (node (lf 972894631594852500) (lf 7305703368091958116372) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326235)) (node (node (lf 2214731785) (lf 8265096193911231774748) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287311014) (lf 792710508083281932) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332689952801) (lf 7453340372176197894166) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 48930482233353) (lf 1053936877918961708) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412634141899923931268) (lf 7969741112153366380552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355938164705535279146) (lf 7674737335355692335136) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 954848888546885643)) (node (node (lf 123705863938193) (lf 1053958868151468096) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854109071898132676) (lf 7674566187574735667212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781943) (lf 7231979457584931782704) (lf 16577781943) (lf 16577781943)) (lf 123154362794074)))) (node (node (node (node (lf 548883) (lf 136355146186763) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 16644882496) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 8781442889593360089100) (lf 16040730831) (lf 16040730831)) (node (lf 210014640652382) (lf 891820490707484740) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1155085) (lf 15301558296) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 125358553382996) (lf 3154468903) (lf 3154468903)) (node (lf 123159866671304) (lf 8191291198819703324692) (lf 123159866671304) (lf 123159866671304)) (lf 3522861)) (node (node (lf 10134659219) (lf 819749695953223724) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 7674476113383164837896) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441441) (lf 8191075029336124031002) (lf 141302345441441) (lf 141302345441441)) (lf 3482023)) (node (node (lf 88521223397517) (lf 1026932877440942134) (lf 88521223397517) (lf 88521223397517)) (node (lf 119311039013063) (lf 7674755336560062316552) (lf 119311039013063) (lf 119311039013063)) (node (lf 892973) (lf 7231979450987862016036) (lf 892973) (lf 892973)) (lf 109963377696822))) (node (node (node (lf 1597603) (lf 918828887084204056) (lf 1597603) (lf 1597603)) (node (lf 319525) (lf 136353670561876) (lf 319525) (lf 319525)) (node (lf 123709085524113) (lf 8781650055176219508748) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 8191291221909447508030) (lf 3260681) (lf 3260681))) (node (node (lf 139275) (lf 8264916049926136627228) (lf 139275) (lf 139275)) (node (lf 401455) (lf 125359358738518) (lf 401455) (lf 401455)) (node (lf 6510321741) (lf 8191075027137100775446) (lf 6510321741) (lf 6510321741)) (lf 3162439)) (node (node (lf 10537312389) (lf 109962706239532) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7969732118148251156512) (lf 15772442819) (lf 15772442819)) (lf 3408255)) (node (node (lf 6375612447) (lf 1026943872557383734) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 7453151215494289850380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344681134) (lf 936849888703545382) (lf 131407344681134) (lf 131407344681134)) (lf 15435563019))) (node (node (node (lf 13221568645) (lf 116553870213144) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 128658297127018) (lf 15771984035) (lf 15771984035)) (node (lf 102762974726248130400632852) (lf 7674566191972782178324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3277077)) (node (node (lf 1302663) (lf 954873082634993692) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 128658296356954) (lf 12349374612) (lf 12349374612)) (node (lf 6376054863) (lf 7305703369191469744150) (lf 6376054863) (lf 6376054863)) (lf 3391829)) (node (node (lf 100065692762246) (lf 1026937274816430124) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111747322053) (lf 6493992579054663139336) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 8781442900588476366880) (lf 131407143297191) (lf 131407143297191)) (lf 123154362794008)) (node (node (lf 14966841503) (lf 954875276826345536) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939109294114947084) (lf 7010456379322219577356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7305766430581369323562) (lf 811091) (lf 811091)) (lf 136353132675079))) (node (node (node (lf 9739988966106397196292) (lf 16644636696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1053954470105006156) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775720983) (lf 8781442893991406600212) (lf 52232775720983) (lf 52232775720983)) (lf 3490077)) (node (node (lf 5436088337) (lf 126454306881564) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 999887086058979360) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 7453367393773962166294) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3318163)) (node (node (lf 10404098780955983101962) (lf 1117015864433705004) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 130307900334283) (lf 7969930276531855818784) (lf 130307900334283) (lf 130307900334283)) (lf 125354794778635)) (node (node (lf 1008894837821505680) (lf 15301525568) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8707854107422429315212) (lf 7010501415318493364236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303956054201) (lf 8191210149419573297200) (lf 141303956054201) (lf 141303956054201)) (lf 128649974726667)))) (node (node (node (node (lf 1138821) (lf 85766202163224) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 112163608543308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 7231979437793722482700) (lf 14966972615) (lf 14966972615)) (node (lf 1720439936224313406) (lf 999907981276201030) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 81000834017446539126980612) (lf 126458870366232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1026943874570649684) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 6272586621870053474326) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 14161207443) (lf 8633895976193365557292) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702576) (lf 5903624711100845686792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191840) (lf 7453250302382673575962) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3449251)) (node (node (lf 121506572230797) (lf 8265096208204882935862) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455598217) (lf 8781650052977196253192) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 8191327236412815376420) (lf 15906726061) (lf 15906726061)) (lf 1008906378532012043))) (node (node (node (lf 1409359877) (lf 1008900880973791256) (lf 1409359877) (lf 1409359877)) (node (lf 3288637449) (lf 15436677206) (lf 3288637449) (lf 3288637449)) (node (lf 1008921229322158224) (lf 828744804740546580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301))) (node (node (lf 385035) (lf 7822239228152575868956) (lf 385035) (lf 385035)) (node (lf 532529) (lf 128658162139222) (lf 532529) (lf 532529)) (node (lf 6241755165) (lf 7010501420816051503126) (lf 6241755165) (lf 6241755165)) (lf 3342663)) (node (node (lf 954848892909928580) (lf 1053952275511066668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 6272586614173472079880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 7010510433512864399392) (lf 125909316706469) (lf 125909316706469)) (lf 3539327)) (node (node (lf 4228112407) (lf 1053967669344944182) (lf 4228112407) (lf 4228112407)) (node (lf 129206375243971) (lf 8781316788803793485836) (lf 129206375243971) (lf 129206375243971)) (node (lf 909393) (lf 7674701309857208188966) (lf 909393) (lf 909393)) (lf 116561655005195))) (node (node (node (lf 11074183301) (lf 15301345304) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 954875277229064268) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 6494001592850987663380) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 1695903) (lf 125357748617244) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 136354744500320) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212510) (lf 8191147084731138834454) (lf 15034212510) (lf 15034212510)) (lf 3408215)) (node (node (lf 13745439023113) (lf 1008900880974135340) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 7969732104954111623176) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 999900283084193824) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15436144664)) (node (node (lf 35736342732817) (lf 125358016397376) (lf 35736342732817) (lf 35736342732817)) (node (lf 112713566560397) (lf 7969687071156861091852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7969903260431649685546) (lf 1859795) (lf 1859795)) (lf 126458064961547))) (node (node (node (lf 109960357789828) (lf 125358016397336) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577741) (lf 1117015866581188684) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 999900282278887444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244321)) (node (node (lf 11879456909) (lf 126454306914332) (lf 11879456909) (lf 11879456909)) (node (lf 1556634) (lf 855780694075883568) (lf 1556634) (lf 1556634)) (node (lf 123710025212113) (lf 7969930271034297679894) (lf 123710025212113) (lf 123710025212113)) (lf 3490145)) (node (node (lf 10537361555) (lf 1117021361991925804) (lf 10537361555) (lf 10537361555)) (node (lf 1468220762757849094) (lf 7674638242969750470664) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 131407411765419) (lf 8781623044573571514400) (lf 131407411765419) (lf 131407411765419)) (lf 819749693805658123)) (node (node (lf 2886000675) (lf 123151745499200) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 6494019602851450667020) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 8191246178216592326704) (lf 136905708208312) (lf 136905708208312)) (lf 126458870366219))))) (node (node (node (node (node (lf 155653) (lf 128658162139147) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 125359358738496) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 8191120057635816423436) (lf 7449731147) (lf 7449731147)) (node (lf 761917) (lf 8781623053369664536624) (lf 761917) (lf 761917))) (node (node (lf 221195) (lf 6040502296) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 116554273046612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332377) (lf 7674728321559367811092) (lf 53332287332377) (lf 53332287332377)) (lf 3309863)) (node (node (lf 11879587985) (lf 136354743943196) (lf 11879587985) (lf 11879587985)) (node (lf 4094009373) (lf 5534653800828964536328) (lf 4094009373) (lf 4094009373)) (node (lf 123710025113761) (lf 6493974574551758274586) (lf 123710025113761) (lf 123710025113761)) (lf 3457387)) (node (node (lf 15944730714125) (lf 109963377295414) (lf 15944730714125) (lf 15944730714125)) (node (lf 927851487757353094) (lf 972878683709308936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062978719843958954) (lf 7674593222366639472676) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94564040146955))) (node (node (node (lf 1335431) (lf 85767946993688) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 136353133690956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396644407632502292496) (lf 8781541968785162420236) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3350935) (lf 999913478834339920) (lf 3350935) (lf 3350935))) (node (node (lf 112710479093893) (lf 16644882456) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 136354744402004) (lf 16040468655) (lf 16040468655)) (node (lf 12765570287405265141786) (lf 7674539171474529533974) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522881)) (node (node (lf 46730922074117) (lf 94563771875372) (lf 46730922074117) (lf 46730922074117)) (node (lf 5033730115) (lf 7674512142180183867400) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8191147086930162090010) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 990879889489084556) (lf 125356540084278) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 936859236700815496) (lf 6124985642184786214924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999)) (lf 116553870213131))) (node (node (node (lf 4630618117) (lf 109963377033240) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 16644636762) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 7305604288900155785236) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 8781650089261079969866) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 85767678853148) (lf 1187975) (lf 1187975)) (node (lf 11879694480) (lf 125359358738522) (lf 11879694480) (lf 11879694480)) (node (lf 14832803997) (lf 7010510428015306260502) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 84023517438318590189256710) (lf 8265060173910305767468) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1459212463857246212) (lf 6493974564656153624584) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1062975421309026468) (lf 828759099197227040) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 9060220952)) (node (node (lf 12819112095) (lf 13422477376) (lf 12819112095) (lf 12819112095)) (node (lf 1053955576127045770) (lf 7010438364923710062604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 663601) (lf 8191246172719034187814) (lf 663601) (lf 663601)) (lf 15436677255))) (node (node (node (lf 319495) (lf 116561655005208) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 112156226535500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330671253) (lf 6494019607249497178132) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 2214731789) (lf 1026932875696111644) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 136355147186282) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690051153) (lf 972878684648833046) (lf 53332690051153) (lf 53332690051153)) (lf 3342681)) (node (node (lf 18143619751945) (lf 1008900880974168108) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 7010510420318724866056) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 7969876233336327274528) (lf 61030076604459) (lf 61030076604459)) (lf 774704900767711243)) (node (node (lf 87046201075363972919820304) (lf 1008922871206674496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724033677) (lf 7010483400919983849484) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 972878686393663536) (lf 7986667575) (lf 7986667575)) (lf 15436177494)))) (node (node (node (node (lf 286731) (lf 128658296356875) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 128658162139200) (lf 11611185315) (lf 11611185315)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (node (lf 1941725) (lf 972881985465417790) (lf 1941725) (lf 1941725))) (node (node (lf 1269899) (lf 128649974693912) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1053958868151484500) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 8781541973183208931348) (lf 136904298930389) (lf 136904298930389)) (lf 3391789)) (node (node (lf 1543675923) (lf 900819992575393836) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 6493884492663606050824) (lf 4228309039) (lf 4228309039)) (node (lf 123709890896033) (lf 7453205266386399789082) (lf 123709890896033) (lf 123709890896033)) (lf 3375473)) (node (node (lf 85837127663781805736280076) (lf 136352865108022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 7453367386077380771848) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742797) (lf 7010555471708161441828) (lf 7315742797) (lf 7315742797)) (lf 136350984929291))) (node (node (node (lf 1597579) (lf 819749693805658136) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 125358554284116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556937) (lf 8191291194421656813580) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 1071978769453793374) (lf 3178761) (lf 3178761))) (node (node (lf 7526974222789667537028) (lf 7822194192156302082076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 15435776086) (lf 12819226791) (lf 12819226791)) (node (lf 6241869901) (lf 7010483406417541988374) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 10537312403) (lf 136350985093164) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 6051207670890045292552) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 6125057710773940551712) (lf 15772475619) (lf 15772475619)) (lf 3539325)) (node (node (lf 2214846491) (lf 125356540117046) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 7010429357724455305228) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 882806693175001126) (lf 131407411994799) (lf 131407411994799)) (lf 123151745286155))) (node (node (node (lf 9463472261) (lf 100061598367768) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 15436906696) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 7010483405318030360596) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8781650096957661364312) (lf 3326223) (lf 3326223))) (node (node (lf 1302667) (lf 126454306701340) (lf 1302667) (lf 1302667)) (node (lf 1507476) (lf 15436906586) (lf 1507476) (lf 1507476)) (node (lf 6510338135) (lf 6494019608349008805910) (lf 6510338135) (lf 6510338135)) (lf 3244369)) (node (node (lf 100615985488019) (lf 954857684774584364) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111747289283) (lf 8191075019440519381000) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 7674638256163890004000) (lf 127008828350631) (lf 127008828350631)) (lf 112159246352408)) (node (node (lf 14966579355) (lf 15436677184) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 7969669056758351577100) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 828759099868315690) (lf 958547) (lf 958547)) (lf 1008918473160097803))) (node (node (node (lf 1368199) (lf 15302459416) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 136353132757068) (lf 97318390292621) (lf 97318390292621)) (node (lf 990909030104334484) (lf 7453277320681902964756) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375389)) (node (node (lf 3288473609) (lf 1035944472997429276) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287310998) (lf 999876090942701580) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53332555735073) (lf 7674701301061115166742) (lf 53332555735073) (lf 53332555735073)) (lf 3473755)) (node (node (lf 10330573015638421454868) (lf 136350985306156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8412670170696942895236) (lf 8191102041038283653128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355929156955920744490) (lf 7969885240535582031904) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 85767678558219)) (node (node (lf 88521290514576) (lf 136353669611584) (lf 88521290514576) (lf 88521290514576)) (node (lf 8117504253868195217548) (lf 7969714092754625363980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303956299993) (lf 7305766433879904206896) (lf 141303956299993) (lf 141303956299993)) (lf 123151745499147)))) (node (node (node (node (lf 548899) (lf 136355146457194) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 136355146186816) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 855785093665898508) (lf 13893198023) (lf 13893198023)) (node (lf 210014640652350) (lf 936856486981271620) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 42334217805837) (lf 128649974726680) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 126458065010772) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 8781587009179482718228) (lf 136354476007636) (lf 136354476007636)) (lf 3424567)) (node (node (lf 10403094675) (lf 819749696221659180) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 7969624018563054534664) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345375905) (lf 828753601236353050) (lf 141302345375905) (lf 141302345375905)) (lf 3506545)) (node (node (lf 121506840682651) (lf 1035940076695683126) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912455614601) (lf 7969930263337716285448) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 7305766427282834440228) (lf 7315497005) (lf 7315497005)) (lf 954863185621057590))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 13422510166) (lf 3288653833) (lf 3288653833)) (node (lf 1008921229322191048) (lf 5903633724897170210836) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326217) (lf 8191327250706466537534) (lf 3326217) (lf 3326217))) (node (node (lf 253969) (lf 1116987276057215004) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 126458870366294) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 6125057705276382412822) (lf 6510321693) (lf 6510321693)) (lf 3211591)) (node (node (lf 117108525670533) (lf 1008916279237279788) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 7674521149379438624776) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8191093047033168429088) (lf 15772442787) (lf 15772442787)) (lf 3441023)) (node (node (lf 2080595991) (lf 1035951071812124726) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 7674512144379207122956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 972878685722574886) (lf 131407076245678) (lf 131407076245678)) (lf 16644104256))) (node (node (node (lf 10000375941) (lf 5771886616) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 16644882632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974708232082422267924) (lf 7969714097152671875092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162391)) (node (node (lf 1433735) (lf 109961632464924) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 16644882522) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 7453277321781414592534) (lf 6376054815) (lf 6376054815)) (lf 3424597)) (node (node (lf 100066162565254) (lf 8634031084182186917932) (lf 100066162565254) (lf 100066162565254)) (node (lf 125907840344261) (lf 828752500516749320) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 855785095008075808) (lf 135805189808295) (lf 135805189808295)) (lf 123151744958475)) (node (node (lf 1318945) (lf 112155958018112) (lf 1318945) (lf 1318945)) (node (lf 100344827939107644646129676) (lf 7305604284502109274124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 7674701312056231444522) (lf 679987) (lf 679987)) (lf 116557292945492))) (node (node (node (lf 79174032212100) (lf 954875276826345496) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 136353132789836) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 855785094202769428) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 5436219409) (lf 136349911531548) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 792723702222815268) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600452128) (lf 7674728322658879438870) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375457)) (node (node (lf 85232590831888008332066826) (lf 1053967668673855532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027664488512300269574) (lf 828759097586614280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307900334251) (lf 8191291205416773091360) (lf 130307900334251) (lf 130307900334251)) (lf 126454306406411)) (node (node (lf 123156108132496) (lf 15435743296) (lf 123156108132496) (lf 123156108132496)) (node (lf 8707854109071898083468) (lf 7453223273088327909388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140754200477912) (lf 7453376415266868084784) (lf 140754200477912) (lf 140754200477912)) (lf 16643735563)))) (node (node (node (node (lf 1204357) (lf 109961631989784) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1008918480139583564) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 7453340366678639755276) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 1071965575314260038) (lf 17249018081) (lf 17249018081))) (node (node (lf 95118293082253) (lf 136354475016216) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1035951073825390676) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287955625001034) (lf 6493947550754970746902) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3408193)) (node (node (lf 14161240211) (lf 1116992774689177644) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047702560) (lf 6124985639985762959368) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9445746397716005126304) (lf 7969759136447480545306) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3187075)) (node (node (lf 88521223348365) (lf 1026937275487518774) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502109321) (lf 5534689831825006821388) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 828755801064947750) (lf 15906676941) (lf 15906676941)) (lf 126456052113462))) (node (node (node (lf 2483101701) (lf 125355868651544) (lf 2483101701) (lf 2483101701)) (node (lf 401445) (lf 128656283091030) (lf 401445) (lf 401445)) (node (lf 1008921229187940496) (lf 7010438369321756573716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260685) (lf 7969903275824812474438) (lf 3260685) (lf 3260685))) (node (node (lf 647199) (lf 819740900128636956) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 16644866134) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305045) (lf 7674584207470803320854) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 1237015) (lf 136352865026092) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 7453178234893030866952) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 7674593220167616217120) (lf 130307497435301) (lf 130307497435301)) (lf 85763786211339)) (node (node (lf 6375596055) (lf 136354744156214) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 6051207673089068548108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909361) (lf 7969849215037097885734) (lf 909361) (lf 909361)) (lf 13422878806))) (node (node (node (lf 13221666949) (lf 15435563032) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 8265096220299510841420) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 828753600833699860) (lf 119311307530389) (lf 119311307530389)) (lf 3293463)) (node (node (lf 1695919) (lf 126457260245020) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 136354878718048) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 8781442895090918227990) (lf 123160269275294) (lf 123160269275294)) (lf 3424599)) (node (node (lf 48929945346069) (lf 125355868995628) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907571875973) (lf 8191093033839028895752) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 7674701306558673305632) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15435235339)) (node (node (lf 53330676293661) (lf 126457528025152) (lf 53330676293661) (lf 53330676293661)) (node (lf 121509793849485) (lf 8191048000041778364428) (lf 121509793849485) (lf 121509793849485)) (node (lf 16510632146) (lf 855785096081817648) (lf 16510632146) (lf 16510632146)) (lf 123154362794070))) (node (node (node (lf 109960827576454) (lf 136353132675096) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739076749) (lf 1053967670821339212) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 7674701299961603538964) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 14026940557) (lf 136349911564316) (lf 14026940557) (lf 14026940557)) (node (lf 12752076954) (lf 999895882152001584) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179345) (lf 8191291199919214952470) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 711654513434574986) (lf 109963377115190) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12027664488512300269574) (lf 7969786148149640167432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 129207851638955) (lf 8781650066171335786528) (lf 129207851638955) (lf 129207851638955)) (lf 94562295316491)) (node (node (lf 11208532131) (lf 15301558336) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 828755799320117260) (lf 6376005711) (lf 6376005711)) (node (lf 140754200232120) (lf 7969903263730184568880) (lf 140754200232120) (lf 140754200232120)) (lf 1053965467167572064))))) (node (node (node (node (node (lf 286725) (lf 16644866183) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 126458870366272) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 828759097855049740) (lf 6375989319) (lf 6375989319)) (node (lf 1711431637323710524) (lf 882809992917844030) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 352267) (lf 123151745466392) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1008922871206690900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691792317210438565912) (lf 7453376399873705295892) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195179)) (node (node (lf 14027071633) (lf 136354878160924) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 828750302701420570) (lf 141302345490593) (lf 141302345490593)) (lf 3506539)) (node (node (lf 18143888187405) (lf 125357748830262) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 999900281473581064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 8191102056431446442020) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1008900880973791243))) (node (node (node (lf 1597575) (lf 125354794778648) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 116561655021652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858317001) (lf 7674755338759085572108) (lf 114912858317001) (lf 114912858317001)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251))) (node (node (lf 112711552835717) (lf 136355146186776) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 136354878619732) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 6125039690877872898070) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 10182728842672787832836) (lf 94564040310828) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5033746499) (lf 7969660047360073564168) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 909828290133966874) (lf 15772459235) (lf 15772459235)) (lf 3441021)) (node (node (lf 990878240020267148) (lf 126456051712054) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 972888033719779464) (lf 6272559594774731063308) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 909419) (lf 7969786164642314584102) (lf 909419) (lf 909419)) (lf 9060401216))) (node (node (node (lf 2483200005) (lf 918834384642424856) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 125359359590496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7674539170375017906196) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 8191327260602071187536) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 85767947288604) (lf 1302673) (lf 1302673)) (node (lf 11879678096) (lf 126458870366298) (lf 11879678096) (lf 11879678096)) (node (lf 14832738461) (lf 7674593214670058078230) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 84023517546404981246148614) (lf 1026932876769853484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 112713432342723) (lf 828750301493461000) (lf 112713432342723) (lf 112713432342723)) (node (lf 129757741613220) (lf 7010555469509138186272) (lf 129757741613220) (lf 129757741613220)) (lf 4295163915)) (node (node (lf 14966595743) (lf 13422510144) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 7231799293808627335180) (lf 1679437) (lf 1679437)) (node (lf 1657385143260282928) (lf 7969930279830390702118) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 15436677131))) (node (node (node (lf 581639) (lf 13422477336) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1008918473160179788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217476) (lf 7453250299084138692628) (lf 990910679573217476) (lf 990910679573217476)) (lf 3277083)) (node (node (lf 3288473613) (lf 1117004868243521564) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 136355147202666) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 999900282413105174) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 48930482233365) (lf 125355869028396) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172896167502018) (lf 7305658325498614562824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355938164705535475786) (lf 8191237162221244547104) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 819740897712504843)) (node (node (lf 87046201075363972919787536) (lf 125358553333824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 130306155323533) (lf 7305631306099873546252) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130791) (lf 999900284157935664) (lf 16712130791) (lf 16712130791)) (lf 128649974693899)))) (node (node (node (node (lf 548875) (lf 16644882443) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 16644866112) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448519) (lf 7674638245168773726220) (lf 14027448519) (lf 14027448519)) (node (lf 17181802716) (lf 999903583229689918) (lf 17181802716) (lf 17181802716))) (node (node (lf 1400971) (lf 16643702808) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 136353669627988) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026697) (lf 7674755343157132083220) (lf 136903762026697) (lf 136903762026697)) (lf 3457325)) (node (node (lf 1812111379) (lf 7527091331768779194412) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893667069982) (lf 7231754255613330292744) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345441489) (lf 7674566195271317061658) (lf 141302345441489) (lf 141302345441489)) (lf 3408241)) (node (node (lf 85837127663780156267462668) (lf 918834385313693750) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125765) (lf 7674728314962298044424) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742765) (lf 7674638258362913259556) (lf 7315742765) (lf 7315742765)) (lf 100064618348598))) (node (node (node (lf 1335443) (lf 94562295316504) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 126458065911892) (lf 3288653861) (lf 3288653861)) (node (lf 114912724066449) (lf 8781587004781436207116) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 7674737351848366751806) (lf 3211529) (lf 3211529))) (node (node (lf 7527046280383705464964) (lf 774704903586414620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 128649974726742) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 7674566193072293806102) (lf 6241869853) (lf 6241869853)) (lf 3260741)) (node (node (lf 117108525670547) (lf 918844286689706028) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 6124994647185017716744) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 6493992592248802672672) (lf 15504007363) (lf 15504007363)) (lf 3359103)) (node (node (lf 2214846487) (lf 126456051744822) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 7231790286609372577804) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344877774) (lf 891813892429758502) (lf 131407344877774) (lf 131407344877774)) (lf 15301345291))) (node (node (node (lf 10000343173) (lf 1008906378532012056) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 128658162909290) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 7305631310497920057364) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 1433739) (lf 136349911351324) (lf 1433739) (lf 1433739)) (node (lf 12349374612) (lf 128658162139226) (lf 12349374612) (lf 12349374612)) (node (lf 6510338127) (lf 828759098526138390) (lf 6510338127) (lf 6510338127)) (lf 3342673)) (node (node (lf 819742003734659206) (lf 954857685043019820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311491) (lf 6125057697579801018376) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7969786161343779700768) (lf 135805726941383) (lf 135805726941383)) (lf 116557292929048)) (node (node (lf 12819095703) (lf 128656283091008) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7453277332776530870314) (lf 974947) (lf 974947)) (lf 126457528025099))) (node (node (node (lf 1630343) (lf 15436677144) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 1008918473160212556) (lf 130304007577771) (lf 130304007577771)) (node (lf 990910679573102740) (lf 7674638249566820237332) (lf 990910679573102740) (lf 990910679573102740)) (lf 3391773)) (node (node (lf 5435957257) (lf 1117009266290098204) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675685179542) (lf 999880488989212692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332287299617) (lf 7969849206241004863510) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 10330573011789929414664) (lf 1026943871886295084) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 8781397851398063046664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407546245347) (lf 8781541979780278698016) (lf 131407546245347) (lf 131407546245347)) (lf 85767946993675)) (node (node (lf 1008894837821505680) (lf 6040502336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8707800064226900869260) (lf 8191075021639542636556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303956299961) (lf 7674701315354766327856) (lf 141303956299961) (lf 141303956299961)) (lf 15301558283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 954875284611039308) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 936849886958714892) (lf 14966972619) (lf 14966972619)) (node (lf 210014640521278) (lf 1071964475802632260) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 80999653353768227677749252) (lf 16643735576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1053958868151517268) (lf 7449468971) (lf 7449468971)) (node (lf 136354006204616) (lf 8781650059574266019860) (lf 136354006204616) (lf 136354006204616)) (lf 3309887)) (node (node (lf 14161191059) (lf 8264961094718503436332) (lf 14161191059) (lf 14161191059)) (node (lf 35738356260897) (lf 8781280757807751200776) (lf 35738356260897) (lf 35738356260897)) (node (lf 9445746397716005191888) (lf 7674593216869081333786) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539313)) (node (node (lf 86322065875085) (lf 954863182332723254) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 8191291192222633558024) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726117) (lf 7674701308757696561188) (lf 15906726117) (lf 15906726117)) (lf 100061598367755))) (node (node (node (lf 1089541) (lf 94563771711512) (lf 1089541) (lf 1089541)) (node (lf 401447) (lf 123158724870230) (lf 401447) (lf 401447)) (node (lf 941365585509941392) (lf 6124994653782087483412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765))) (node (node (lf 647185) (lf 819740898383806492) (lf 647185) (lf 647185)) (node (lf 401453) (lf 136354475016278) (lf 401453) (lf 401453)) (node (lf 6241820749) (lf 6272631657866327261206) (lf 6241820749) (lf 6241820749)) (lf 3227975)) (node (node (lf 14295474325) (lf 125357748748332) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 6494001599448057430048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473791)) (node (node (lf 4228112411) (lf 8634085132875273601078) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 7969660049559096819724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 999900283486847014) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 16643522571))) (node (node (node (lf 11074117765) (lf 6040322072) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 136355146956906) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 8191075026037589147668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211543)) (node (node (lf 1695879) (lf 109961632497692) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 136355146186842) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212558) (lf 7674638250666331865110) (lf 15034212558) (lf 15034212558)) (lf 3539285)) (node (node (lf 819742003734659206) (lf 1117009267363840044) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 112713432342661) (lf 7010501413119470108680) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846534) (lf 936849888300892192) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15301926936)) (node (node (lf 35736342732825) (lf 112156226453568) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912724082885) (lf 7453178237092054122508) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 7453367404769078444074) (lf 2023651) (lf 2023651)) (lf 1008922873824018516))) (node (node (node (lf 900799099506311300) (lf 112155958018072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1026943874033778764) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 936849887495585812) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 9731940489) (lf 1008892084881145884) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 792724801734443046) (lf 12819194011) (lf 12819194011)) (node (lf 12986944727638820388896) (lf 7674737329858134196246) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408225)) (node (node (lf 10404368998033136959498) (lf 136354744074284) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1468216364241534982) (lf 7010555456314998652936) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 130307900137643) (lf 8781587015776552484896) (lf 130307900137643) (lf 130307900137643)) (lf 1053928081825431563)) (node (node (lf 123156108116112) (lf 128649974693952) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 6494001588452941152268) (lf 1695823) (lf 1695823)) (node (lf 140754200477880) (lf 7674737344151785357360) (lf 140754200477880) (lf 140754200477880)) (lf 16644137050)))) (node (node (node (node (lf 1335429) (lf 918820090991050776) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 125358017413196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 7674701295563557027852) (lf 16040845519) (lf 16040845519)) (node (lf 17249009888) (lf 936859785516154954) (lf 17249009888) (lf 17249009888))) (node (node (lf 112710479126669) (lf 15436906520) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8634085149367948017748) (lf 11879702699) (lf 11879702699)) (node (lf 12765570287955625000986) (lf 828747003898052630) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3440961)) (node (node (lf 945840594210685075) (lf 109962706026540) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1441187619047604256) (lf 6493920521460625080328) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397715736690848) (lf 828759098794573850) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3219847)) (node (node (lf 121506840682637) (lf 1035944474742259766) (lf 121506840682637) (lf 121506840682637)) (node (lf 119311039013001) (lf 5682263784414951669772) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676909) (lf 828759099599880230) (lf 15906676909) (lf 15906676909)) (lf 13422878784))) (node (node (node (lf 4630585349) (lf 1053936877918584856) (lf 4630585349) (lf 4630585349)) (node (lf 303113) (lf 16644636758) (lf 303113) (lf 303113)) (node (lf 1728595) (lf 7453160227091591118868) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 8781560015069509140550) (lf 3293453) (lf 3293453))) (node (node (lf 647215) (lf 1026920781068025884) (lf 647215) (lf 647215)) (node (lf 11879694508) (lf 128658296356950) (lf 11879694508) (lf 11879694508)) (node (lf 15101305037) (lf 7969732112650693017622) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 47830836387863) (lf 7822338316140471222316) (lf 47830836387863) (lf 47830836387863)) (node (lf 11953868503918561476612) (lf 7674539163777948139528) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 129757741859012) (lf 8191102054232423186464) (lf 129757741859012) (lf 129757741859012)) (lf 94560952975371)) (node (node (lf 6375858207) (lf 1053968768856571958) (lf 6375858207) (lf 6375858207)) (node (lf 8634004080183119200394) (lf 6272568601973985820684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449747505) (lf 8191210143922015158310) (lf 7449747505) (lf 7449747505)) (lf 123158725189728))) (node (node (node (lf 13221798021) (lf 128649974513688) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1026937276963913804) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 7010510426915794632724) (lf 117112149942421) (lf 117112149942421)) (lf 3326231)) (node (node (lf 7600842271574581133446) (lf 1053952274437324828) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 1117021365481586784) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160269275294) (lf 855785094336987158) (lf 123160269275294) (lf 123160269275294)) (lf 3490135)) (node (node (lf 18143619768329) (lf 126455380623404) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 8781388844198808289288) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 7969849211738563002400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 16644104216)) (node (node (lf 53330676293657) (lf 136353132675136) (lf 53330676293657) (lf 53330676293657)) (node (lf 130305886871693) (lf 8781343810401557757964) (lf 130305886871693) (lf 130305886871693)) (node (lf 958549) (lf 891813893100847152) (lf 958549) (lf 958549)) (lf 123151745466379))) (node (node (node (lf 109960827576452) (lf 126458064961560) (lf 109960827576452) (lf 109960827576452)) (node (lf 792728653582860428) (lf 136354744336460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 7969849205141493235732) (lf 53332287348821) (lf 53332287348821)) (lf 3326241)) (node (node (lf 10805715081) (lf 1026943870812553244) (lf 10805715081) (lf 10805715081)) (node (lf 1392794) (lf 999910175803162698) (lf 1392794) (lf 1392794)) (node (lf 141302345490649) (lf 8781587010278994346006) (lf 141302345490649) (lf 141302345490649)) (lf 3539297)) (node (node (lf 1286173) (lf 1008906378532094006) (lf 1286173) (lf 1286173)) (node (lf 113812943986883) (lf 8191147077034557440008) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690250) (lf 6494001601647080685604) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 109962705862667)) (node (node (lf 11476967587) (lf 15435776064) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 7010528436916257636364) (lf 7449747535) (lf 7449747535)) (node (lf 958525) (lf 7969930285327948841008) (lf 958525) (lf 958525)) (lf 1053965465221333003))))) (node (node (node (node (node (lf 548869) (lf 16644866059) (lf 548869) (lf 548869)) (node (lf 1017906985415508131) (lf 1053965465221333056) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7449731143) (lf 7010555458514021908492) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 891817192172601406) (lf 2105581) (lf 2105581))) (node (node (lf 614411) (lf 15301525528) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 125358553350228) (lf 1433647) (lf 1433647)) (node (lf 1549291054346977304) (lf 7674737328758622568468) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3309867)) (node (node (lf 14027202705) (lf 1117021360918183964) (lf 14027202705) (lf 14027202705)) (node (lf 4362592311) (lf 6124949611188743929864) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 7010483408616565243930) (lf 123709890961617) (lf 123709890961617)) (lf 3539307)) (node (node (lf 33537319477269) (lf 126457260458038) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035937878814244998) (lf 7674701293364533772296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613)) (lf 125355868651531))) (node (node (node (lf 1204363) (lf 126454306406424) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 116561655054420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 8191264172823892541452) (lf 123709085573325) (lf 123709085573325)) (node (lf 3482023) (lf 999917876880851032) (lf 3482023) (lf 3482023))) (node (node (lf 112711552966797) (lf 6715389547731715719196) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1117021364676280404) (lf 12819226795) (lf 12819226795)) (node (lf 6510321755) (lf 6493974572352735019030) (lf 6510321755) (lf 6510321755)) (lf 3178821)) (node (node (lf 83418980732527781374738436) (lf 1008900880973955116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 8191020976244990836744) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7453376403172240179226) (lf 15369789635) (lf 15369789635)) (lf 3473789)) (node (node (lf 990879889489035404) (lf 1053942375477067830) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 972891882211819656) (lf 6493920523659648335884) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 909359) (lf 8191147093527231856678) (lf 909359) (lf 909359)) (lf 5771886603))) (node (node (node (lf 4630683653) (lf 954863182198259736) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 126458871218272) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 7969687075554907602964) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 1008892084880932892) (lf 1433745) (lf 1433745)) (node (lf 12416491669) (lf 1053965465221333082) (lf 12416491669) (lf 12416491669)) (node (lf 53332690034775) (lf 7969741119849947774998) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 84023517546408279848181766) (lf 8633995055385167888428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 117111478853827) (lf 7674566185375712411656) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 7231916398394055458848) (lf 131407143526599) (lf 131407143526599)) (lf 13422878744)) (node (node (lf 10671579287) (lf 123158724870208) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 7453160222693544607756) (lf 44535388921925) (lf 44535388921925)) (node (lf 974965) (lf 8191291208715307974694) (lf 974965) (lf 974965)) (lf 16644636807))) (node (node (node (lf 1122439) (lf 13422510104) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307602444) (lf 125358016479308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217428) (lf 7010555462912068419604) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293467)) (node (node (lf 5435957261) (lf 954848888949997596) (lf 5435957261) (lf 5435957261)) (node (lf 855785096552431766) (lf 792708309060026376) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332690018337) (lf 7305766419586253045782) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 48929945329673) (lf 126455380656172) (lf 48929945329673) (lf 48929945329673)) (node (lf 7822338331541218279556) (lf 7674593206973476683784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355938164705535475754) (lf 7453376406470775062560) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85766202163211)) (node (node (lf 123705863954589) (lf 126458064961600) (lf 123705863954589) (lf 123705863954589)) (node (lf 130305886822541) (lf 7453205258689818394636) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 1071957878195994672) (lf 16712130743) (lf 16712130743)) (lf 16643702795)))) (node (node (node (node (lf 286739) (lf 16644882571) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 128658296356928) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 7969786150348663422988) (lf 14966989007) (lf 14966989007)) (node (lf 7449862207) (lf 1071961177267748926) (lf 7449862207) (lf 7449862207))) (node (node (lf 1663115) (lf 123151745499160) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1008922871206723668) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930377) (lf 7969930269934786052116) (lf 136904298930377) (lf 136904298930377)) (lf 3506477)) (node (node (lf 1812127763) (lf 7822239236948668891180) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 7453115184498247565320) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 7969714100451206758426) (lf 123709622460577) (lf 123709622460577)) (lf 3457393)) (node (node (lf 88521223397525) (lf 8265060179407863906358) (lf 88521223397525) (lf 88521223397525)) (node (lf 110514274869385) (lf 8191246156226359771144) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 855785095276511268) (lf 893005) (lf 893005)) (lf 100059853537291))) (node (node (node (lf 1597587) (lf 109962705862680) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 1053958874459881556) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556881) (lf 8191327223218675843084) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 7969930293024530235454) (lf 3227913) (lf 3227913))) (node (node (lf 7527046286980775231620) (lf 774704903854850076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 16643735638) (lf 16040583343) (lf 16040583343)) (node (lf 6510321749) (lf 7969714098252183502870) (lf 6510321749) (lf 6510321749)) (lf 3342661)) (node (node (lf 14295408787) (lf 109962706206764) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7674584212968361459744) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 4228128799) (lf 136351656394806) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407344877742) (lf 909828290939273254) (lf 131407344877742) (lf 131407344877742)) (lf 15436144704))) (node (node (node (lf 11074084997) (lf 13422297112) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 16644866248) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632900) (lf 7453205263087864905748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227925)) (node (node (lf 1695883) (lf 918844285615964188) (lf 1695883) (lf 1695883)) (node (lf 1343636) (lf 16644866138) (lf 1343636) (lf 1343636)) (node (lf 6376087639) (lf 7010555464011580047382) (lf 6376087639) (lf 6376087639)) (lf 3375445)) (node (node (lf 86871553228934) (lf 8265096202707324796972) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182403) (lf 6272631650169745866760) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 8191147090228696973344) (lf 135805726941351) (lf 135805726941351)) (lf 9060401176)) (node (node (lf 14966579351) (lf 16644636736) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114947140) (lf 828747003226963980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 7231979454286396899370) (lf 974931) (lf 974931)) (lf 1053954470104891403))) (node (node (node (lf 1122313) (lf 128656283090968) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 125358016512076) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 7969786154746709934100) (lf 52232775721031) (lf 52232775721031)) (lf 3440925)) (node (node (lf 3288604689) (lf 1008892084881113116) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220062870) (lf 792721503199559712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 8191210135125922136086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539291)) (node (node (lf 1269787) (lf 8634085127377715462188) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 6494019600652427411464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245291) (lf 7674755349754201849888) (lf 131407546245291) (lf 131407546245291)) (lf 1008892084880637963)) (node (node (lf 123156108132508) (lf 123151745466432) (lf 123156108132508) (lf 123156108132508)) (node (lf 8707854109071898132620) (lf 8781370831999322030092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905775325369) (lf 7969849220534656024624) (lf 136905775325369) (lf 136905775325369)) (lf 15435776011)))) (node (node (node (node (lf 1106053) (lf 819740897712504856) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 112163608510540) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 1071957875780075532) (lf 16040714443) (lf 16040714443)) (node (lf 210014103650366) (lf 936857586492899398) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 81000833945388945089052676) (lf 125359358738456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 136353669660756) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007624) (lf 5903651740395191353366) (lf 136354476007624) (lf 136354476007624)) (lf 3350935)) (node (node (lf 10403111059) (lf 1026920782141767724) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 5534689829625983565832) (lf 35738356162593) (lf 35738356162593)) (node (lf 8302034753247350751392) (lf 6494019610548032061466) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3252619)) (node (node (lf 121506572230805) (lf 954863182601158710) (lf 121506572230805) (lf 121506572230805)) (node (lf 119311039013061) (lf 8191327221019652587528) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 7969849213937586257956) (lf 15906726093) (lf 15906726093)) (lf 1008906381149601846))) (node (node (node (lf 872488965) (lf 94564040146968) (lf 872488965) (lf 872488965)) (node (lf 319497) (lf 15302459478) (lf 319497) (lf 319497)) (node (lf 1008921229322190992) (lf 6493929535256949604372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 8191327254005001420868) (lf 3195149) (lf 3195149))) (node (node (lf 253963) (lf 900819991501651996) (lf 253963) (lf 253963)) (node (lf 4362477613) (lf 15436906582) (lf 4362477613) (lf 4362477613)) (node (lf 6241820701) (lf 6493992586751244533782) (lf 6241820701) (lf 6241820701)) (lf 3260743)) (node (node (lf 14295408773) (lf 126457260376108) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 8191029983444245594120) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681061) (lf 828753601639006240) (lf 130307497681061) (lf 130307497681061)) (lf 3506559)) (node (node (lf 6375596059) (lf 126459139506230) (lf 6375596059) (lf 6375596059)) (node (lf 129206509478091) (lf 8191020978444014092300) (lf 129206509478091) (lf 129206509478091)) (node (lf 909421) (lf 1071957877524906022) (lf 909421) (lf 909421)) (lf 112163608428555))) (node (node (node (lf 13221601413) (lf 123151745286168) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 954875276960628812) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 7010501419716539875348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227927)) (node (node (lf 1433759) (lf 1008916278163537948) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1053967672163516512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 7969786155846221561878) (lf 123160269275294) (lf 123160269275294)) (lf 3359063)) (node (node (lf 18143619768341) (lf 94564040491052) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377215173) (lf 7674584199774221926408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 972878685319921696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301017611)) (node (node (lf 53328528777241) (lf 1008918473160097856) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 7674539165976971395084) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7453376411968333201450) (lf 2023635) (lf 2023635)) (lf 125358553333771))) (node (node (node (lf 900799099506311300) (lf 112156226453528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 8634085144969901506636) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 972878684514615316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211553)) (node (node (lf 10805715085) (lf 125354795286556) (lf 10805715085) (lf 10805715085)) (node (lf 1556650) (lf 101166881873968) (lf 1556650) (lf 1556650)) (node (lf 123710025212121) (lf 7674755344256643710998) (lf 123710025212121) (lf 123710025212121)) (lf 3440993)) (node (node (lf 10671595675) (lf 136354878292012) (lf 10671595675) (lf 10671595675)) (node (lf 1468220762288046086) (lf 7305703361494888349704) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 131407411962027) (lf 8191327234213792120864) (lf 131407411962027) (lf 131407411962027)) (lf 136349911056395)) (node (node (lf 2885984291) (lf 16643702848) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315055288) (lf 7969885249331675054128) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 126458870685792)))) (node (node (node (node (lf 1597573) (lf 954848888546885656) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 126457529040972) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 7453376395475658784780) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1071967774337515594) (lf 3195139) (lf 3195139))) (node (node (lf 112711552868493) (lf 128658162139160) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1117015867118059604) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287955624935450) (lf 7010456384819777716246) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3473729)) (node (node (lf 1220629) (lf 918828887084367916) (lf 1220629) (lf 1220629)) (node (lf 1441187618913386528) (lf 828743704423596040) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9445746396616225063072) (lf 7305703371390492999706) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375485)) (node (node (lf 720662262378037388) (lf 1117009268034928694) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 972891882211819716) (lf 5903624713299868942348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906480301) (lf 7010555472807673069606) (lf 15906480301) (lf 15906480301)) (lf 13422297099))) (node (node (node (lf 1409392645) (lf 136350984929304) (lf 1409392645) (lf 1409392645)) (node (lf 401417) (lf 123158724870234) (lf 401417) (lf 401417)) (node (lf 5839167571) (lf 7674521155976508391444) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 8191291226307494019142) (lf 3326221) (lf 3326221))) (node (node (lf 81605370723245044590002182) (lf 109961632284700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 16644882518) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304989) (lf 6494001593950499291158) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 47832447000599) (lf 918828887755554860) (lf 47832447000599) (lf 47832447000599)) (node (lf 1459208065340948484) (lf 6051252706886319079432) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 129757741858980) (lf 6494019613846566944800) (lf 129757741858980) (lf 129757741858980)) (lf 100064618266648)) (node (node (lf 10805829787) (lf 112163608428608) (lf 10805829787) (lf 10805829787)) (node (lf 1053955576194228362) (lf 6493929530858903093260) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 893009) (lf 7674728331454972461094) (lf 893009) (lf 893009)) (lf 15302459527))) (node (node (node (lf 73735) (lf 16643522584) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 8634031101774372962380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237829) (lf 7674593213570546450452) (lf 121510599237829) (lf 121510599237829)) (lf 3522841)) (node (node (lf 1187857) (lf 136352864895004) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 128658297356394) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966964382) (lf 909828289865531414) (lf 14966964382) (lf 14966964382)) (lf 3178841)) (node (node (lf 48930482233367) (lf 1053936877918928940) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289221) (lf 6494001586253917896712) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 8191210140623480274976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16643194891)) (node (node (lf 87045020344130017658339344) (lf 116554004594752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121510062301381) (lf 6272613637970259607564) (lf 121510062301381) (lf 121510062301381)) (node (lf 974935) (lf 909828291610361904) (lf 974935) (lf 974935)) (lf 15436144726))) (node (node (node (lf 1138699) (lf 1053958868151468056) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 136354878554188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106603545) (lf 8191210134026410508308) (lf 48934106603545) (lf 48934106603545)) (lf 3227943)) (node (node (lf 11879456905) (lf 1035951070067294236) (lf 11879456905) (lf 11879456905)) (node (lf 4362575917) (lf 1071978764957499486) (lf 4362575917) (lf 4362575917)) (node (lf 123710025179297) (lf 8191327228716233981974) (lf 123710025179297) (lf 123710025179297)) (lf 3359083)) (node (node (lf 18143888236565) (lf 126456051531830) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007083520195) (lf 8781442887394336833544) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458690218) (lf 828753601907441700) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 954857684640038923)) (node (node (lf 15235063971) (lf 128649974726720) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 7453250294686092181516) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 8191291214212866113584) (lf 893021) (lf 893021)) (lf 136354475335776))))))
set_option maxRecDepth 524288 in
private def p28044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aea75ac08d1d6939de0368e768777023c1dd40af811202ba056c0890159088e0358222877b023c1de43c1811e0f02115c06b0455089e0358226844b01ac112422980d608a2129c08d04a50556034815480f7019c03d40ab811202aa054c0890151053e034814e80ef019c03b4e578116395a0bdc08b02f50e1e03683869d2f0cbc74b4e5180d639427d0c16903c13e7e0e0814d80d205327cec11102a301a40a84f9b8a6200ca346c7110d193e6607b81ea9f2f167c1f44f9589fe07ba1c4c06d07113e4e0e284de9f23166414046f1820a10d234ac6f10d293e3e26589568d7f1a5c35f4f8d8216055c0a04f8b805e0db27c4c08b03963dea7c3c1c101b93e160fd82189e97031406484de8c8f03647a540bf8c8e02fa78ac04b00ce3c527c1c04f1d113e0620e84de9eff013c7534f7d820e103406e4f7b820e3de620780dc80e7008c00e80729e1b3c3404c4f538206195a03ec05100f9195e15182c28ca31c24328464580be02fc02f86450e2e195c7a981409eef032406d82c29eeb1ac43154f6b80be021c7b54f738d4a1a8c18f4f718cc21aca321c0bf0d76190a7b7cf3303c93db60838efa8d771c7435d4efb811a0a7406e43bf811e0efa35ac10303d9190606481f286e702fc77d814280e302fc32086450e361c5c31586b500e2001c1b943c3811e0f0a7b5c0bf0c8a1c5c35a8f5c9ed301ac14f80dc9ec306d40418f609ecf036c15f4f63883a3d8a380c7010e463d9639886109ec70ab42d84f61821e0b547894f5f806e02627aec3f700be0c941ba4f5b855e16c27acc2a90b61192e32580be9eaf017c0ae81429eab031406b82ba9ea70b4c1114f518c5e1b2a7a7c641017d3d3602f83749e97035c2d84f4980be01c27a3c05f007a01c27a2c0c501ae0b0a7a1cefd0cc53d0608882ca8d0f1bc43434f3f80d2073c0a746ab8e2e1aaa35cc6970d713c3678680be9e7b190c05f4ef5817e3bd40b84ef783f63bda79dc62f0c713ce62538443098e1272772c06b1dc9090e04282429e6f0bfc79ac2b3063d3cce77e86789dc7019c0268ee29e47019c7914f318d9a1a5c31f463d8d0e1bc431e4f2f81f209d415d4f0f811203e413a8f0e9e5b0a7c1114f2b818a03447814ee5853e3b92794c7310dcf1c8c3734f2785720c62324c649017d3c9636e86fb0e6d1b4639186d09e4703fc7814f218bbe132c30a4ee981ee3ba278fc219059d3c7620885b09e37104406e4f0b81ea3c2a778c069039a3bc233fc7170cfd3c660e682db02a53c5e33c862f8e2e18ba0a9c06902a53c5607a80729e27018405f8efb02913c46082850f03e501d602680748c6f1c7431b4e6d8c2a1cb63028e6d0e593c3e02a80a88d0b1c743424f0d8c821c6c31a4f0b8112012c05446238d7202fc311864a9e13191405f4f078e2e1ad2782c32508ea0dea781c04d00e53c060478eff8816037277ccef9017d3bf638b86569df7195c38b86449df3191c74e81409dd302240cd8ee88ca71c6c3294ef7855601ac16c82228ccb1c2433246618e3a1982358c71b0d613bd6330871d0c851a0633a81e0829b04440a646598cb21c243404e958ca61c6c315467783be049433b864d8e3a1932341c08f1d29188631086829de71c8c3804ef185b60532777c0f9057d3bb634180bf0c421922775c39b00f13ba602980a89dcf01ac1558ee583f6088a03cc06700f11c3e03582ab03f60892313c6270e1d39ee0288e7a9dc703f40394ee18832137a76fc3511dbb130423242038406176a76dc48d0be53b6625981d709e13b5e04e83f29dab179c17885f69da7077441d4ed19d3200ca767c4f10bba10fc37b86d308a118a634c86290e5a3b2a766c1fd00aa0862765c5e10c293b2618d860309e13b1e06d84dc9d8b1b4439186f49d8719bc369c7190da51b96372872f0cd53b0602c82188d271cbc372462582060aea16bc6250d260b5a75fc4bf03453af636786d78e5e1b5a75dc2050552094a75cc5e309023ade09f84769d6b0a941294eb38982166c1ae83e89d63122c30d85f288771cb4397870a886710cc064843a9d5f14f430584649d5b006c01783669d570be417e8ea9811a07f415382529d4f019c07f80729d4b12f40f7450b865e142a751c08f08260cbc1e14ea1818a032426d438380da0e0a03ac06701fa01d274fc6b71d3b1c2432c4e9b819e03540194e9983fe176a74bc06d08260e0a74ac41507853a4e08a84489d2312f41f74e8f838a135a746c5e50bf113ce26484f29d1703f40e081ec9d1303f4743c06700e53a16088813883eb12f41f941ef83ea03140f74e83891e17ea740c59f0c1939fe08182c29cfb108c358871b0d8d142e047841307751406289850b0c1913e628084f90c1939e62078439018a136a26cc08f065239e21c2c40d00da0e2c193838489ab136406c84d49cf7019c080839900e939e61ea840b077539de2068393070539d630283190e421c8c34d4e73842e083c0194e71898a1832737c4ab075a162c24d86050dca39b6397871e9cd712ac2c98e6984be399e302868d0e221c9a732c59f1cc712f43064e618bae071c0e482ea9cbf12ac1d684a09cbb129c24e4e5b885210c406e4e598e5e1cb272bc11b02f539562ec85d70ab6155415682229ca7111422380329ca30804152822a9c9f129c263844309350f3e2c784b1079d393615b859104bd) (q (ReplayFast.packedGroup 6 0xf4613287050f9a2032132c80d04ca128c1e887cd8c361e243fc43d184ca0f443e2c6c30ce202041e787730106062c0e986ed06de1f143c487f9209e147c215904486df1b0c1b743d184ca1bb436286710d860f3c3b98083010e02040c581d30fc21f143c487f9209e147c20f842b07a21f323c4c6710f111f86361826506df19c404083cf0ee6020c0c680870dda0dbc3fc90650fdd0dbe1e78773101a122c84587d884cb1b0c13287d90bba0dbc251872686df0dbc04380850f8a41d42c7880b10021f3429283530a791e2636183cf20d61dca3adc3051e41099636183cf0ee62034041808104ca18043c4847b09161fe43f0875b0996075c76c818b0cda1bd23c4c2650f121304822c58f0f991e2683b88008d1f0d4423642658d86128c393836f0d1e021c04285c904ca417a361c3cf0ee612b43f742658946020404288010a4a14fc104821304ca1e22251d07b079f20041e787f9097e203430d87ef0106021c3f08443099e128c37586ff210d0f3e3e287ef0106021c04284a720ca1bac36186ff208a200483a880b0a4a14f419d8353079e1f32822c587208e411283bc7c520ee0d5c84cc4650bb214f284bc7c52106200284ac2a706250dbe83b880086cb0d9400f836ea12703ec056509186520d9a847c5f30baa14fa846c61b0c19422e090875aa113133c25150758b1241d2843c60d20ef021c04285870b2a41da842c213059d41ae041808120d6062a2b4c58d0e3e1b8c2b4508386ae11b2840c7250dfe15aa83fc6e30d1141f61ae8542a0f71dcc3d8c3010f6141e612682fca0ef202c83ac5a50ad141ce292857ca0e30c1417c506f8dc61b02836c6f509dd41ae0eb875a9d5f0d5c75750698a5200ca833c5b90c214196264849ea0c71ba4830c6d308a1417e2b5880aa0bb10842c783d0a0b704cc23550598a52149c01950438966410a82bc6e30e3d41062549040a0ab07a40f380dca0a704d41675051856e098a827c083010e129425d87ef20821f62826c24d0afd411682287cca097093417b504983fa094a822c08701024112823c59b1001411621083d0a087020c040830103b6062a820c441094140fe04480f701b940f6193838d070540ee02b80aaa07318dc3595037837a06ec66750359be206e466c503381da03840758c0c9ef307140828f78a063018423a87231d3e0522817c03f00c2038c817871d0c6b194c31a502f830a0252186c28d062e0c32816c52b0af940ae14683170c921a54186502981ca0f2c0218098a04f0394812c3cb00863932811c4bf034d408601e8375203f3dd47a4501d8b3e0fc228ec52b0b61145e28e86090a2d406e0dc82d5028140661938fc6a02f039c02183cd01313f362ca8fcca02b070c0f95013873a01ea808c111201f07340a74f9b83a213722a6c5331f35151e01781150712151c2a685daa01b04440a745358a6a176a805c08903494026261860ca00f044479f5005885601da199c3330662176a801cee9033609e48014ef5810a0a4c77a50038a0207ba800c32d06cd3e9613c8fa49fff0e5403b4ffd820e0b0a7fdc41907113fe628181f29fef00dc1e68f491feb3cec04b4ff38b2e160a7f8c01b1d0d3fbe292853c9fdb0a8c15f4f8780d23e1a7f5c39300ed3fa606b81ea9fcf0a8473f4fe581ae39fa7f1c3fd0d493f86260860c9fbf06d40b84fdd85420b0a7edc2a103a23dea7ecc5b30b6214ac2c14fd786420dea7eac14f005e0e0a7e9c32d06d53f4625a86049f9f10747d74fcd8a4a160a7e5c52b0ab53f2678b81e09f8f10641c14fc5895639d27e1c3cd012d3f0626084669f7f04047434fbd881a0e0a7ddc4ed03c13ee613d860c9f6f00c41b44fb59d3208627d9c4e708e2078479981429f6311d40a446818d4a1a02093c44d024d3ebe15785b29e87050c7a181729f5b0c9c1c44fab809e3a1a7d4c32106e93e9e20683889f4b0f940564fa38b3209fa7ccc6a30c093e360e181ea9efb02b426281a09ed71b1c2114f618b2e18327afc1cd02a53d5e07d83e301593d3e193836a9e9b1814351831a865b0cb419585da9e1b015413d83e701593c1615783129e0701347434ea583363e62322c06b0c8939360408f0c8e5f0ffc7b5472b81da108a394c2971ec11c8e2008f048e431314752471d835a3e3238dc06d1ef91c660d68f568e2f0fe47a6471181023d7a0b8c08302e102660408098848b02141224173810605ca0bac08302e90dde032837686eb01941ba4095810202521d8c08707610dee032837a86f301941bc421d80c608720a4c0610291050e0308142828b01840a2414780c2051a0a0c06102810ebe04383ae8767021c1d940978102025a1e7c421079d114e2ee845288af177422b44558bba1152228c5dd08a10ed604383b4889f1774227470985fe3932381c0691e051b6e38c86da8df71c8c390468b8e461a2a336c7230cd9193e38b864e8d4b1c6c7a746a38d4a1a8a348c6a50d2119ce35286728cbf1a9432f46f98df61be2376c6fb0dd91b7637d86dc8d8b1bec36246718df619c237fc7110e051b0e38886c28dc71cbc37f46978d2e1b8a366c6970d991abe34b86ae8dc31c24370467b8e1219ea00ac71d00291aa638e86a88c0b1cac30247278e521812390c7210c091c7e38f86048e4b1c9c302461f8e4a181200ac61f00293cb60358f2c9db7179476d4ebb811a) (ReplayFast.packedGroup 6 0xbc489d4e3f81a2030c0f980d300d20b0c6534e2789da05a43a84b858e7e107c06880c300da01a403381f3170a2ca41d387bc970b1cfc06880c300ce07cc5c2875109da34f45a54b8581a2030c0f9874301a6019c5c2815b02be2c641638b3f045a0b0c5a147438e7e0344061806b00d2019c0f987431c4e2cb40af8b409c4f01ac034816102d232923a1c0c301a60b0c06881f300d61d0c3a884ed057234d26e1c2b9063d34c619090208e7f34f439f4cc9997a2d640ae8d30971f2cbc0ad8b1c8e7f1cfc6648e451c4e2e3c0358dc901a608cc7fe8e0099931cfc71380691b8633ec5c7806900d6332406982331ffa33626e1c06d1c4e11cc71f873f171e01ac0368dc301a608cc7fe8df8971f01b40348067172e2cdc2398b8e9c4f1f6c71387a50e9e456e06880c300ce07740f98b4a9c4f1f6c3d28e270e9e0344061806903ba07cc6584e278e7e1e943ed80d1018607cc3a781dd02c235da5c2c0d501a201a45c28e2702c213746724e2781aa034426e8e26970b0354068806709ba2e128a6cb8302be2cc28a2c21d0cb2052287dcb3302ae2c8a69ec0d501a213723efcb370fbe2d2a63cc0d1164f030c0f947df82ae2c9a3cdcb8519ca056463c473f8e7e034406a84dd00d234f48ad915d0f3643ec3ef4d3d81a2035426e873f1a7a019c0349145046e2cda8a2c0d101aa137439f914501a2035426e8d3d01a6030c03381f316960bc416183132299451606880c302ba07cc8a24d3d81a2030c035806900ce2dac664815d03e634f23d8c7b10de5457606a80d300da01ac2f291598ab614742ae473fa2b2456c39f80d501a603443a18313060e1374706515b80d601a42f382eca2b31d4423d915905e21cfa8acc743060e3b2c39b86f909de0ae4301874322af0c1c76591558632454e35187388f1b1e5c0ee878c8f7b1ef43a381dd0f3945460ae8163187d453e3ed81dd0f490f7e1ef860ca29b01a40338231046a2d445978b75058e0b5458e81570e7d452e5a082351685452606980c30585451e11b823f1a69451603580671a7a08dc5a5514384d20aea3d0cb1d046e31623a6c74d0faa07743d051419b0608dc5ab513f846608bc6c4513d84260b2289dc06b00d20bb289cc5230ab544de00e8222a26b18c435b837b000e3d22899c5790af61552186c1af061944c62ec8206a247071c0a74eeb89861192025c04b22451a1e0288eea8c83036432046678b5214ac2aa463d87b2090e19483ba82e3080c111400584b200140b88003001e18f2002c6670cca1a1c31d8243000a0252897c0a91ce202b20bac49902e918f6144863ca25b06cc0878148a2570cdc2ed512985220872893c05b06d20db423083a6a24b06e40a44f438366043c0bf81571e85448e07a80768d3b1b4c34e5055a0aa444a890c6ff0dd5447e0a782eea23b01a40a7802701b9446e035822500520372372c6e503153e9e1d28fa7075144660268078a22f11141b45115891a3b7a889c4bf0a3544460e1906a8e03162426491110ba2173c3808564a22313242c487d9220d0f4625783d0a21f182c886c1a30342014c056510b8a4614f2848c53f0a7a01748485109825e0b3a883c4a70992126a882c59f014e0a02881c34906b600ca7c5c01b1f1542c618390b0a203015c0574ccd999a367416a8ddaa1ff1b3c36b84768b0b033c066808f011a17542f28584a1fb12dc09090de978b43f45e483c7178943f61e483cb19e543ee09f8ce4a1f3033c0608438a1ef00a411150f5a0ee13c2879c42b0a3d43c626283ee8b0b16cc2c250ef8112023486bc59d21ad43b62448464a1d7182c14050e98112022c26181350349439e12d8257180d43965f882591b15438e1d6849aa1c3110422850df887e11fc22850dd804e006409c50db8502436606680c10585435e1098282a1ab3f642c0472d8e5a184a399c7250c4e171216bc2d70e65434e21c83eea1a3132424e4f3b806e3d2479d871097af06140bf8bd6a0c3418430f50cf83062faa866c2a50402089274ace950281432e14f90c2a193015c05650c7840a176a862c6e70dea13c2861c1fb0449430626e80c5086d42fe27f84dc9c6f041c21b4d65821e0dca6b1cd6309ca13b46b24d639c6e13a46b150bd81f209ac05650bb8206070c06e50b9820642de0e280dca16b103421a50b3805e41147298138a1630bfc18d50af87920f1c5d650ad85fe0adc73a501fa03e0dea855cbb502c22e6a854cf83059d429e794849ca14b16142cb83baa147121c34b8632a14308cc5d1509f820a03dc5d9509d806e426e1e48096a12f12641d7463d84b2025431e8242a11706cc0878170a10f0a84189507b8d461bba83bc6f90e4d049e0238126a0d7023415380dca0bf0aac111504f8216043c5ce437380c20dca823c05d006541162968ecf8bd2176a406c0c9018e16c2405c40706e920060e3811702a91fe62b387ef860a1f8612082f68fb31bb439b86eb0dfe16942b287cd8b9a184213cc279058b03e405642bd858a031c15e47c5898a029c0d347b19cb218423c4c60308fa3b3a3b9c43f08fa11421e8c43f07a11b0e27884a38df21cda1e8c47d1e4211443698732879f12ec2324265879e1dcc3d8826486df1694309426584ca1c141b782650e0a0f443e287070ce6020c04083cf0ee61b0c0c6811f0dda1bfc3c487f9209e425c39285dd0fb1))) (q (q (ReplayFast.packedGroup 6 0x1b6c37449738b2225ca82dc4c106ba11ac2cd85d10a520cdc15383c302260364205905b02f5489e02980a8a44b12c42538a708eb739643ad4e35896638d28e6c4c9239929be25884a714dd26be4d783071401488e2f4852f0bb5488656784a715b1487e02980f90151487626784c91569486e75a82f6a433130490c51f785fe47da90cc0a306be0fca82dc4c1011e416c019832907e6065423542a785fa0be41538252a42f133c558521582de0bf2909c30f05ed18a6314831aa42305bc838520f860e39d2906c5e70bb5482e4cb84a7133148264a684a7129d23a690484a7095a23a2904ca8f0966239a903c4bf23cd4816220843f155d23d625b88f49daf131476b48f5895212bc47a520380ba0daa900c4a9096a12bc53651ff82de0bea8fec4cb0c2147ee25a8724a0d3151429f836120d147e68aa9080a3ef077483b51f58d463cda8d6c4cb235947ce02a80aea2570cd48954a7b92e6164c53d49458b1a162c4a251f180aa02aa8f7c8ed097229828f6c307063547ae07d80aa8f2f0c1418c477389961e5c3b951e9873e01441d351e782f60bf28f2c441087e2aa28f1c2f7039205ea8f0c33502363a6c1e14c11985a170c60851df881610e28eec0c90785476e0ed81d5112d47660968032a3af133c24d51d58bbe133c73651d3894613ba8e8c3c308160fca873d0e71191473e06c8312a39b132c554505b89820d7c82d51cb9a7a0c7a8e4c6e720d944860b781a2885b10b406e45d1804a1742840c5e1060e184a2e8c0d50785172619b83c28ad717442e485cb0ad6448425045d18e3e420434985d0840b08140fe853ea38f0d4c88551c5838e045c0bd51c3820a10e28e0c33b08a946fe0b782f8a37b148c2f28554a37713242658a829ac7120c6b151b98882441a0c3c18722ad46de3518318a36b133c55951b38a4646c62f28556a35f035c0f951ad9e42128c3a651ab8856123c28a51a986a6150a8d3c05d07e50d561aa83f2a34b41d42d286ff0e6a184a8d1c361230308542a15169837e037282bd0750b12415a89ac29d0585439e0eb88589c6b076c0c44d6388fa219262ac47b1c6a13942768d63089a315271ad0e71c6a139c6b050e7889a32442738c50800b0a340024fb383623eca77ac1b51de9011e0239180a1cb03b489a50c1a1ce43927d0c0e91f4142fe20790c0a06306ec81845478836151a397c0ed0e5d1e4e2cc9168808301043c947018b4a1c020bac1b702e91f662c487d89f87039c7e150bb854242ea844c1c5217d41962219088a06f129c8325035a06e40d27fbc0e71fed1c8e032872289e7129c27950ed897643b28b6c3f722d946860e58ef0a33f072c0bd519d8a2231e23edc03f0fb51cfe262873ea33707040a75123822e448a8ccc3071d95465e0e88f048ee712bc3b94fa581f63e9238ec0610e391c4607087109d07186c74150738b2a41ca8cac1cb1cad3aee2bb8eba8aeb15d41ee8273232a02b400e801f04a6036c1de45d18ba212828cac0c70192094c01883bca327106481e5191884213ba8c7c0870fca393c3f8518d891214528c5c1fb04451f0624787c0a313399c1315187891617da8c2c68b04c5460e14f8228a3031134094407180e20004006901ea2ff07ec11351298a4a165429f50a5a14a15fa1bbc32106ed433e0fc91289a1f12a425b84b511c12f665ec90cf1a1d45f625d846694a31694528517b8bd2148c2aa517981fe0b0a8bbc2fd04d23aaa8bac04d1d0945ce0fe8218a2e314bc019516f864e3ef28b6c323078e0eba75ac2011d693a960e08ea4a2d7012419f4ef1882a136a2d7c1171de10b962ac855505ca05522d6c5ad01b616ba8b4c24d04fd459e14f8224a2cb015c054516388fe120454f5161803e0e0a8afc23319a9457626281a6a2b71304235514f832202aa89dc4a90882113a87fc2b903c941ee83d849ca0ef41dc27a50e189f6135a81cc1ad01de0dca762c4490bb52f660c2817f17b1359618f84f51a7b1be43504d098b3639c2286c2d30625141e28685070c192f4e0dd8b9188ea050a59bc10b20351f6e0c280e3012d1f4e29e87bd8bb211aa3ddc0d501a616ca3c9c25d01311e461198d4a8f1b08cc5d34751845a2de23a5cb9107962c423a3c4a921c11576291853e8ab315742ea85588e871d0c684818317c91d0e0c2817f17a51cfe2cf80a707e5115e0d98d6488a71d1c3a1874b08ae04fc229848d0f21114e3a5874708ae04fc3a8815902ba1d0c23d873f083e01b4033849107460cec3c6845320421e4a229c43f08a61e5e36886f50e991e3681087968e9b12bc27844578ea21d1c3a5815902ba1d0c23d873f083e01b403387bb0fb612341d187d3067612bc2788ec508ad1d2e3a880d101861d1c0f9874308f61cfc20f806d00ce1d2c3c687bd02c612341d1874d0676453c2f1843f21fe114a3c6c0d501a201a43c6474b81a2030c3a381f301aa01a43a5878d89ba32c23a8c75100d2019c06880d509ba2cda3a8c7470ea204fc3d287db1a7a456a3a8c0d1018607cc06a80670ea213745a547518e8e1d2e810878c8e8f1cfc3a8874700da019c20f83a30e960d4c3aa474b88421d2a3c8d0210f2138fe81c80969c4f167430647439a7a389c3a1806b046e3722713c74300ce34f45cb4b85887e113a3a1c743170a08cc39f841f00da019c7138e3f02c20e9c3a350218bce) (ReplayFast.packedGroup 6 0x171438984f48acb169492282b50b8a1c342e686fb09964a12102c4390e4e15941b0859b238e2b6c2cd835320ae14f4045852704091596393809d2402159453c90d3075a487491a4565813a48042e892870aca1f5452d8e33075a2a6c2f285db087a48d42678a848acb177453b809d2402159493a89d712860bfc73a8305060e0bdc4c789599d6a179c17882e88acb11042ee8a77013a48041d68565246a133c4ac82ff13dd289e25391c88e4f10e439383531a120d842cd861d127b415c29e8545011605e40bb8527144d24c617f81dd10eb47d43024727813a21d439385dd10ea492426484a70e020eb44ee894912620bfc23e91b890eb132421c809d08a621d449e8701075a21cc2408a56927b1324253924d13a224f443981dd09e234f479b4a6d882a0efa43ac5d1250e38cc52a848308fa21d43804a558992129c22786f509de13c420f81d314da05bc86886e90da62952536d25b18f2443c062909494ab110494385d12276114419d811f24d614f42a082cb02f205dc3058a27034e3c541d483a30bde0cca524c4cb155d271e20583be8e4f4934530443988721c9c30e8d089267166c92d8179250e1744719853d0a7e0d347394727887202743938a9f0e4e28fc39385dd1265113e22086d10dce113c22890d10676047c0b7926a926325244ee82ff21ea077443d4727813a10e4518809d0872295490091d902de1c9c91585dd143224c44e2842105fe29b2393d22b0bba434437687270e020eb44df82ff125924ce9158a49138e286c49982ff0ac9288617882ca8873288426283610b3638c421c834d040929b62d282b70e6508162cd820505ee0bf40e48179144e0b2483482f100462c9a513c20f1c8239ca510ca27013a48045108a7714b6250c53689d70bba110417f91d914ca1c7c0b784cf145f1a4c24e4a21813a289c50a8a271432289c04e92010bba24b44df8a210b1a0bfc26486fb1ac6218437a81dd0e99289e04e8a27145228fc2ee84411492271c51a8933099e0bfc7374a27813a289c67f8a2e9c8340845934a2fa49a28ba67fccff0b16164c49c4cff813a0f1490091d902de289c2ee928702ee05e42e892830992114c7198cff12720bfc4e64cff8922358c26a84c908820f1490083ad24ce1ba437386d30dea33fc7208607212133fe26a8d630922053c22884f10be633fc2f2815710d92c9e2e88033164e034c18982f6944f027451383c5248a02749009076a50f04c410b82cea0ef17744988867138a120c17f81dd084241da942c9ed05fe255a941c71f0d264342389c6f90e254a069348057034949fe22184c71d7149f621085c4a3b347641538eab003a00c41b38540a4f71694840443986c213142cd84391c6614f293cceb524ef0b6417b509585fa425417c5275856a250a63cc5e7054e00c463c4f739ee61ce2939c2b9124d3bce15991568ff307ec2ad470b8b5a379a2e6c70d0e163bcc72c86110c2e17343fc4f658df63d928dcd2490e4e1bb48dc8a6aa4e3181c2a24fc583fa3f12937c5230a8149b61e485c4a4c7077418f5201a402498a8e4d1c9220d46e61d691b8a4d7476475582a70a86007430592698342069407b80aca4cf110472f5265803a00c41b35263a4c612c42538a58a4c7296c2558a8ea4b74764755853ea4b3148c7675245a48a162c2c68940a1a311048684a7794ee162c2c6894294ef29dc2c9896e9c6714a42938e3286c313142cd801f01460d848e8524f856a097a8ecc529054d434e5648441153d432625784a913f138c6044808f0182033c8694205840a2c9a63cc02d0892493a593d2591c6517460458029054d125e25384968873030c06a85d108720fa204ec4c3013a0d741a78363026a402c167820f1d5638c47198177164d125e79c84c7239102762618497013a04d4235900b059e111422382171ce6030c63c90c8a0b7181c29e409d8986166c82d87d31d660fc4099925b013a445421c80d523b214f224bc135092d4986033806d01860354930525981a6094a24bc4c308da125c2358447088a176480592590a82083c10b8e731d36019c03680c324c310dc1d1525fa4aa0be492ec1c30341496609a9258a4b7166c26185d9088a41f4755819523a149662cd84c30fa5432605681a685f7022c04682fa9c6700cc0bc82a69c63402c0d381a1219205e406180329abf38cc71884ed1abd38ce27384e51ab535766ae8e2f09d238ca805c08b2015495e0f981a2a3b3166c261852723b202248e84875875a21d292ac1a1034a03dc0f951d1a3a20fc2929c2b706313f1614e8252958f48ac53b896f158e281c15b8fc49d770bdc75d85daa4a30ca41de524f8a52176a926c3ad0e0148ae2c4922aa49716242c88968a45f16249175249a492162c2c68948a49325e42c98a80a48f181c2f951ff848247fa922c9690b2629c2921c4cb13d949068aa8612a3b3130c2ec85290a4e476423550579d5615122b2c3ad0956415c392871f04821bfc72c82f7060a159291fc305223d48f62ad85572477106c1c152398b36471a91bd081060e455282dc59b06ba416c29e52358fb2126a919c4cf0c21416e2ec905aa3af110c8eb511f8bce0bdc17c8eb502ee05e488f45658b4a15942e68612a4631bec34d831e8ee711f43b94f0b9e160e8a917c59112f148b625784a715293b662658ed8a457163c2c88946a453)) (q (ReplayFast.packedGroup 6 0x1540564a63802e0094033806d06da0e923cbc6a30f2e0bda52fc419074d2976518887108fe28f252dc9f708fe217a4c8c441095226422f1c5e308860eb425584cf141648a424d4a57874e47a47434683897e0d442158edf08da111452b860707e60fa40cd86830a2d295e25f851f0a2a066c34183ea94ab031c0628312945f0c9c1c34a0b899e282a512c441087e27b2505c4431d6d281e17f89738bc20c1c4b949a79c0237241198b96932328bc38f49818bbe217430849738b4a0adc92046c985e60b2235dc6bb0d9125a62f2895f8c36123c2f9494b8bbe133c22190a70c21251630d848f21e51bce37984a909562982379ca97096a29ca2c6c42f084e03721f2c4c308cd02762c6809d07ca2b622c6c3e5013a2b8c1f2809d0de604d41678eab24422b3c0b789750b1a283426482ff1142077449882b3063e172c83d47ef8fde0c624a1c4a9135124fe2ec8445247924f62969170913f0c148df849c9127488c01948838062086243fc5df027e466442ecf2508ed1f3617f8ef28f63280417f896a8eb70c4c15782ab0ab11bce04e83e515b228345518ae312ea163425782ff159e16943e646dd92860c6230cc68b0d3517f6798842289c70bcc16543e587ca027427185fd0dee2a622fec3e5013a138c56185fd1405138e1f2809d0c3229d44b68ad713621b7454c8ac309560eb450182ff0b1a138c0b78ab10ad6110c1208e5f05ee1bbc1598305236d1b761f2809d12da280c56b8ac305661b7230cc3e5013a280c56186f313620f9404e8ad70b4a25b415b82ff1562447c26785df060a455430c46f785e217322fec3e5013a2b5c4b682ff0b1a177425484410c3e1b4c2f382f10bf91bce1f2809d140625b456b82b715861b7454c894514891b7617f858d0bba12a490746db860e16948fc46d9a4360ba2361c2f11d1917f6165887f0bf1173e2ef8443099e429c30a44e3898604d492f443d8d8618521f2c09d07ca24f453785fd09aa173c36c91cd0db610f42ee85cb0dba227c55c8aa109c604d475c82cb05e226e236ec5cb075a441c57e86ed07820cd419b87370bb648348cc85e5136d1b6e53388790886138c0ee84811d7243d44c885dd05e2173452e46d99552473444881dd090243d427885dd0b961bdc54886db026a3ae416582f1135517f62fe843d87ca027421e85cf9416276492689fa8b9b04d416544eb85fe3e6485844e38bbe132436c86dd0dce1cdc79c92110c2910f604e83e5127a138c25384c909d617344a3895f107a108421e88828b9b132425385a50e020eb4418893f03ba12042ef85cc89d71bcc2e744e389c6250425887b089c71d6c258922509c6298c2ef84ea8eb70bfc42e86fb0d362602379c16f12960be221ec48109de05bc379875b05f10f9604e843d07c91f3626485dd0df6224c39887cc92970c1485648938992129c37d871f0e621a4c371861721a2159c18291fe8dd3056466b443d8b1225ca1f2c09d07ca05bc8e686e91126129c21e85cf0b8e172c72e86ed0e6e466430886150b4a0c1488f89b8912747344b28891159a2aa417f82b703ba16942ef8f730c211ba68e689f10dd227ea21ec9d50f62220c4af85a511261cc437390d11cba252c21e9115125d224e8cc8617247e2442441c5df1e721bb439b91991e42184418285a5223e24623d8c9d5106e255c4b481dd0902177c2d285cd8f6213c2275c2b705fe16942e686110b8a1ce427586a31e69138e15b84a70996138c55685a50b8a1c5435189808b9f0bfc38f86930df61cc434d89812332217479c8e5d0b9e39b430883050b4a447c4d3485d856e0bfc37d87310d36498c441885d1125260615b82ff24c626d242ec5df0b4a1842374c5df08863ce437486ed0db61cdc7908611060a169488f89811d7221724ebc4af241127562648f8e936b132426588829117132492143e5898a497c08f82f9060a0a9c0188eab013a222c2f285e7212a03640e1813505920e240d185ed0bde18341f283e713aa26d2445c4c524be04d444549d59e560e824daca2b07a228da4c7c2b72311256625784a715212516262848d026a1a3a4a1c69b0d16097a216c41722560f0a212c425085924f64a28a7a91170a9c17e802d111524ce1998388911700c422490c690ff047c23d845090ef289424088628ff728d423f88688fd312a422082cf0a86047c8e047e185661f563028e750d220c143f0825e8e6738dc0838f668e4f077441b45d18232054227ac5dd126113ce08281f3089f036421b4439857224721b0d2291c9d08160ab84f0813b0274102836115ba1fec54e85dd126625bc50382ff158e0c1418382f712b226d21b0c2050872113c1a983610b36471c49e8ae4889f08142798ad5099202745538a81245a10844528483089e41b2279c09d245a13cc54a8969248a29c42ee8893090610848fb89fe89e710e404e84c908a613d44a98a5f10fe10844f481dd1e6e34f427944f58ba24a1c7198a55090611f44454205813a081427a896315921fa4547858d0bba24cc90082b513f2258c17f8e75060a0c1c17b8959135113d6102843909ea0d4c1b0859b238e24f456944f5840a13d2389c11f059d159615b82ff0e6513d604e9201248a13d44a68a59056a10842d285c52376173227ac5dd248a13d4210894110ee24c44ea44f58b4a17749228565124a20dc15c848303ba) (ReplayFast.packedGroup 6 0x3be262cc237047e31627ecc6071fb1402e2cf8e709f9716448564f719aa6057466e4d7d8112022c0cf80cb018207cc25f900a96ff08dc11f823d1af92c26221849c8e871d0c7e54b0596122dfc582825716152dfe12c825b16a12dbe0c081e0800b06040024b4f811a022c17e47238e463dc40ba4b0996122d3c12e8b6e962b2c545bf825d16b941a62cd90688d1f123434752cd8b3614f23dec4c106ba1ef483e426b84d60a8417e81c901b94b2e046808f1f9946062ce836323014b261268793258f0a0c07c80aaa58b14a4106907ca5870b24165805925614b0620b8fae828b042c0a252bf8d621b7a7bacf7523714af61eb80fb081610d2353c6b10d4d4aee73e91b8a5730f8c81d52b781ce46e41e48e3ea56b03b47a352b38a5615fa958c24d04a20862957c113233d4ab677382c8a5570cd41e152a9954200ca6d3c2e905da07346d3814ea54f092417e4fb7803a3eda952c053015d4a8e15e92a18b3a084c2ae529f8b3a14fa94ec0fd03d94a6e260835d08c931de20e8c769e4b072c7924cb1836606ac0db8cb081e703ac07780f3168d4a6607680e91a950a2602f80eb051202fa42ec5df10ba1852849c05521254a5e13682bca52b016c23250e38886438a2b3c5a50acd4a4e2cd8544a523130c2354d899b1208ec1188d9c9b13362411a8d7ea51f130423650b1a102454c858528d8a2a041428c514d8bba12dc37d4fcba29a2eba629c5b11f9616ca623cbb5188e0604629514d989a060462150f7a1ee0372671c03b1e9132968a6816902ba338a5accb5902d2057466b4b5996b22cba595cb2b02d232925acc15f16f52cae5ac815f16554a2e114822505c2080a944c02b06d14a1601b8094a507043c0a15275821e05ca935c4150485499e0af925b88e6208264fc1af193d495e2398484a4ab0e2c8b75253864a0ffc1ba5251806e3d22926c5911269492606280d9086949162398864a487102c9285235803648d2872c1cf02a5429e87290a7163948fe0428083179948d601783689edf06b47b781408d5f0f343ed916b0d5e18fa809c101202523fe2ce853c91971664556482791fe209c0ee88caa45b186c28f4fbb81e23eea6aecd5f1ab948a610082a5044505560888f2b02a948968c5804f2443031c74341a1a4aa07040d0521d81fa07ca90dc413065e0e228ffc4cb23f347e40ee81db104147e642981d7118532ce2ca8cb2a3db0c048f651f792aa25c4241883ea0cf13041f944ef8dea1cc483384eea3eb093c123809c9dff06fc04581051dfd47a62cf82bca3b306540bd51c98406089a8e3c389126600c41708226969306ec2388b48a38310147eb51bb87f211cc7eb51b987fe0c941bd51ab89ce06c47d05191822e467a7d8c1bb1f6118d63ed86350e39348e2bc8f589a3f347c64d84751a4543960b1815d186d32f66a78d4908ea329a659c5250afd32960ae8cbc986b14ac82642d78bbe0b5c79047ff896246423fbcf171e911eee035806900ce2cb4652823d02c632cc1638c348a3b176c22d82ce81ab1eec3fb80d501a601b403587ff0bca14742ad4a958a4601b40358a948f771eec3fb504d8b3241323fbc7f700d601b42ac50b38aa231e271ac3011c692a0625e91aa928b029c54048f5897a2512474c8f511d141f62cd907c8083039402050578b3a415a815c1112335407e01890b29df3018477c43ed835e40aa1f5c3ed0c160faa022c045064211341a0471982ba439474e87190022000c80f51b7809e3b42251c4ef094618528d1c4ab0c3d45c602d8ead027145561828f26a27f013403b4e75857239d289dc05b06cd447e2c3860c98ef0a8c85c4b8398ee2e0c0ac8ce2a20f132476550f580ae016c0cf4f358116022479a50f38112023c1f84a7b8116022406080cb14f5434e2eb811ca1a3149c1a7853ca14f058c0ab8b2ea0f7153c2ed507788821152836c5e90ab538ce2618e330065415e294820d0a7d408608a81a4a01f031c8d74a49a43a29245644fc38386067a7ccc03302f20be27c7c18f1ee70be40e190949ecf0d741f94f57869e11142354e4f8482393a79ac0c10196495a59ac08f16693c960e882f89de705e409581a4985f3664617825d1c013ae608181f29d6f014403c4e6f9bb6304c12e8d8e995f18dc620c0431f852cd61948032964b2cd46298b2502ba31025a4c10b02852cd62b18b3502c632ba2b1c15702b22d22122c563048939b619a83ba9cbf0bb480782e89cbb0bfc9294e4f8b4615fa720c5df157d38de155822488af11d422b4e33825a05e492f4e318b26099a566cacd16a644fc6bf4da785da04642ed4d638a7e149c29482cf1a7b04ac0194b2780ae3d5a566cb27159933fe67f8da7047e2daa67fc235046e2df263cc2ad04492a168dd8a84964f08e41168b6095fb130c7298033025a119a56ec21305092a3e05390f0950b2a142678a8e936b26d444784cf110921de6b18876959b367489f8b7280e301940384ac78bce0ba2556c4bf21192a8608a85da952b17942ad4a7994f2367411b8b729503131480e4a7b83e6067a30bce590c2d289e2648a2694f308d453bc23f16c129d653a85250b3209342c1808f0afe029c26291a3220a0ee414182a3041a0b0c0618103006605e40d14a758a4a1664126857f0b06105c1dd83290426150a537ca6f1381296e52d89ea94df213c23f89c294cf)))) (q (q (q (ReplayFast.packedGroup 6 0x2eac0e78b9b05aa07145cf81cb209e4cfc276815f26663dba007d319176606a47a98b9f26722c040078bab039a07240e88b9b209e2edc274807701722ed423881430cba1a5c24340b9a6722c043949161175d01de3948baf00e62e8c062815f176a0e54983400fa6322ecc99f9339160202e47a98b9f0e522ebc0398ba300c606a406c80c5052e02fc33d800f1736073c5db84e92666079403b9334a667031406b8317266d003e0398ba300c64c645d9933f017206a414b8f090cfe1ca45d782d5043a003c8b08ef9065f057c5da40b9a6322ecc99f8729175e01cc5d180d9010e020c05c8bb1173a0cbc0e381c903962e6c5d58bb7228a11c41c1839517694bde36684229ea74c645d9933f00e62e8c0d492f7038206fc0e18b0117362e748278bab01060a5c16a8ef904664ccc5d38f5317714cfe07680f1267d4d167a4800706e91ca60398ba30e522e4611b8b008e534d2c98c8bb307f21ca45cd81c7173a020c0d480731746018c0e08b9f01e207345d582971e123c1c0e78bb726922ed423783788e534c645d983f900e62e8c03181a917222ed43948b9f01e24d1423a8bb703a2072c5d58b9d209e0a5c16a80831e123be4783815d16024d2c9a4c39b1f522eb29a2d31917661ca45cf80f107f201cc5d1806303524d145d581c9173a020c9a48f091e0e0de29a4d31917661ca45cf9345175607445db84e907f203c438c8b0117222ed40398ba301b20a64148828b17722e945d3934907360de45d68f070d96108c6919062a6934c645d98729173e0fe4078871925ae2c029a2d31917661ca45cf83f901e201cc5d1829722891ca698c8bb307f201cc5d192f7037e07140e18b01173a2edc5d580ed08ea1ca25c8d31917660fe40398ba308e62e445cf92f7037e070c5808b9d175603b43944b9188e64c645d983f926822e4298cc07317464d2498c4b9182be01cc5d1814717224d129a5c0c500f54d2606b93491ffa2e9a9a4c07321414d1e11b8ba2a68b0b545d5534381de03ac99fcb9f226e2c025c8c1a9039a07240e88b9b209e2e445db533ba5da2eaa8b0c0d9018a01de1ca916100ed01ce0398b9b018a035c99d8b011d0e00749778222a67701cc5cd80d717524c7c16f918a80e74cfc039933aa683197435c8378a67f035c111801d018a3a1c99d407380e6031410f813b006a2e9c99ec23b1f562e82039c0c501ae01cc112533b96024ce606280d7047e4cde1618ba6a66b2ed406280d7266a2c0489b8b9f1d0e057c00e8b9b17524cdc5d182df04454cde99a931996020314743804f26314cd65da90ab02d207045cf5333a66605745cd81cd1756073c96f5333973e070c5d581c525bd4cc623a8378a65f2c04996c23f174d4cae1698222a6532ecc0838239174d4c9e7438b00a64b1544990c41b07114c7e11e8ba08403080491492ef006b03fc14f82251d0e17a45cd9137173e4c3c00f803500a22ea416c8bab263e2eb45d99137173e03c403080ff00f64c841ca8baf07f20c841ba86b31e0e1aa4981833f174a0f148319323a2660f02990cbb3073e1544978531f80a22eb489b8b9f01fe0b4c8098bb502be01ec1c98baf08e6051c74f8376a5e708f45d08ba905be3b921d8c3f706460ec289bd2f7226e2eac5a780fd00ce3e0c5d0823b25e62e9c5d9829f0cae3de496f8bb8a63b183c5dc52f797464bdc98dd2e1174d4c661188ba0a62f08d45d3513797520aac16c91371d110a9698a8bb3054a2e94042829f174e0ab45dc8061050e1a9433a80db01ae183c5db84dd09c2140c27d8b9f176a0c5c0af81e4a62b0a7c5d382ad25e945160dc806105aa002c7848f130cfe003c10e400b8012002c8a25313850e0a7c1508ba3175607e416a9311843a1964896530f835a06bc5cd82e317554c3611f8b00a617074426f530981fe2e9c11a823b17462ea477b8ba0a60f01dc0278ba1045a4b5c5d3530580ce03fc06e5303810a0a4c78452e9a5d22e9a7b6c28b05222e9c7b68ba49cef0ccc73b5047865a411a980cba905be2e6a97fc0c7019216ca97ec3fd17714bee5d092f984762e9a97bcf83045a2e8297ac5bd17714bce11e823b16022e9c97882a301fa0b0a978c5b917714bbe16f8ba8a557105495552ed85b22ea2975c38f00f9490e1ea9242a5d31544973c23517454b961c78076a5c708e45d052e184623dfc5d052df8c1e2eda96ec275164d4b3e04d81a69aaf016409c4c339aae2d140b08ca8977705840b381691865095e5dd825b04ae2efa5ddcbbb04b232da8a5c4c507d1451e8578c82a0c7418c64683cb1765418e1e683c717612fe65fc8293180d202e190880a9e77106c859855100620e220a3c1ad08e6051a62cc085259d2fd602e836c96ff038479d4b5f80220dea5a9cb5f046e08c45a94b5f9afe08f45b04b0b85fa072417b4b0796be2c2c11a8b0696bf08dc11f8bf496bb451c8a54b51846208dc5ae4b4196362cfe6958237167d2c6e11e82311681126e220906309351e863d08c59046a2c6a5a6cb5f16fe2d345af8b7f16a144fe080913ea5b7234c23f88d096bf08ec11e823116bd2d3611a8b4ca5b3177c51c51cb83ba472c27848a985fe0c044544635878a18d296bc0ff00f542468488364a5ab1a341314c478b364b525eccbd9188d4b56260835d21e5420e25d848921054b4e244917ca5a3182479a52cf8526) (ReplayFast.packedGroup 6 0x341bd41f980162e8c5d581f9054a4d0c5d3829f0f190a965d5832f175e042408b8b9b03f206ec23a80bd1e2605d498e41f980162e8c83d8ba726860b4c08b8b9b037600b415282228017045c5cd800b05aa0ed45d5400b846a2e9c1978baf03f2045c5cd81bb08ea02f4084878d00163c4a1dac235174e07e4007850c83f30cbc5d781171736042414e82a1174a2eac16a86591f6105d60178085010e2e945d884170af20f0a009c17517464c5c0098bb902ea2e8c08b8b9b0366020c1978baf017a04240108027001e0a8c1da81f901ba4c14081810716022e7c5d9815d07f2115c77c8bb705a60b548cb8baa83f3004c5dc8117173606cc041832f175e018405e83f5082e10743258bb1176e1ae4192847506f5004e0ba8ba3262e188406d832f175e05d45d181171736003c14e82a1174a2eac0fc931305aa4c1c2398013176e2ed499f90e1176518861978baf022e2e6c0848021004e003c31080df267e03745d9840f08162edc3918bb08c43045c5cd81751746004c16a8bab1d3e1a5a009c32f175e101c08b8b9b036602f404180610c961ae4324862102ea004c5d14e9f865e2ebc20381751746045c5cd81b30106018405e82d30f1a0876324864b0c421ae4009c21d00260dd23c6c32f175e045c5cd81090042009c00780df267e03745d9840f08162edc8188bb082eb00b40ba878d2686459c5d3478d82ea3e540168e9f05560a7c5d58ba71eda1e3274fc1751d3d3e561978baf0042009c00783f5080e10145dc8bb7055a3e067a580dc9e7b4bb4111478d865e2ebc08b8b9b010606cc08480bd1e2611cc5da8475176e018479e86611fbe05f41f68f95173d05d60b7832f175e045c0108027001e1e341568f8107ea0fe40ba80dc9f03045c197816f0f1a0ab41da8b9b0366020c5d78061017a042400780bf1d3a41c47d88f81176d1e3686985550bb2047233fc11b05150cbe08b8b9b0cfe4bbc5d182d517560cbc58082d3001e0c4c150878ca5df0cbc580867f05a600b4796932c865f19fc1698117173600b41978bab05aa2e8c977822307264c545d9432fa5de0cbc0108027001e0e0498480dd05420aac978d2e7174d4bbe00d8078870f045c5cd8021004e003c1c3432f805e0cbc1c44f47974e0a7c9a343879fb6041c5d58f6905aa2e8a197c67f05a6045c5cd80bd021200bc01680db07ea1064209840d04562edc5d88bb3174606ec043933f1e8e0dcc1978386a03705745cf432f97360cbc5c84f47881a2ecc99f8117173601841fa8419176e06ec05e84131762021c352862b0cfe00bc09f8471070e2ed41c68395175a3d1c580467f8cfe10345d9841b25e119fe017838320362c0497e8ba3265a00b4007867f053e4bba97ecb9120370e4c5d985c3174e19fc39492fc865f44dc1ca832f173d19fe08b8b9b00c202f4084802f26160a7c150829d17462eac5d281b9010a19fc784933f17660e0c1c890cf0c420e4c32d8b012156406a32cc659219d4c2e08b8b9b017a04240108027001e037498280df02062c045cf815d035a050477c8e9d000218c47a452efa2c22ee42a88224a0f70a7c838c02d265519fe33f90ce9edb0b4c113429b84664c9a08bc11705362e9c14f8ba325c22e4214dd30d022e031c7f84117804e0084007829b01ba045c5d58ba905b6295214dc0c905362e8c11a93368b6b003c11a8237174e4c14580455384662c021dac021004e003c06f933f01ba10445d94117822e41c214dd2ef07690a2e2a585530bb502f6143802d051602f411141759766041c080932e817b0a6c5dc85b5175e05d414580bd0212003c1698f6d0b520a6408c8b9b09be2edc7d8865d0d724cc27b6c28b050e3a7e016822485370a2c143802d04460a6c74f8baa8b6b0a2c2da933b051600bc14d932517713a7e976828a8b6b0a2c14383b5805a088a0bac28b050e00b4111828b02ea2ee414d933a85233a7c0a4417585160a1c084802d0522106c20e8417175e2edc5d8817504560b4c2da83b49d3f3a7c8dc45b5805a0a2c14381750456045c17182f882eb0a4420d8baf082e2ec4192841d176e0a2c05e810906ea1acc33081750532046c5ce43b5a0622e6a148c287051600b414883b3844a0a662a4907a852300bc14582870212003c08c811b17360f0c5ce8bb10b6a15445d7872309be2eda145c28717460a645dc93110b622e8c14b8bab26220a2c9858bb685172e8c1488ba505322ee42bc8bb10ac20a5c5d582f5173a0a2c5d3800f004e0a1c98893051602008485d8b9f1eda2ecc05e8109093205d433186690c5e1afc1da83b3000e0c948578baf207a02e45da531197460a645dc84171762106c5d78325083a2edc1488ba5052e2eac05e810905ea2e740ba86631e0e0dd27b6c2991772003c2088f6ca60f0a6423a9310a2c30ff4203840317662ebc5d8808f0e353cee0dc8061267e05748b093070c5618bc358865302820024008904f17723cec38b8baea60f4cfc7a451618372018499f8001000e000c01d81411742197477e90cb0d721c5c5d785511772413e1fe829b1e113d4e007814e9e3739fc5cf47298836003c1518b4f26091a5e0078312848b0a8c78d40b981d205a47a44077852a0912039c10100f5003e0398ba317224c645d9800f07ee2ec43948baf00ee2ed41ca8e9680ef01cc5d193191766003c1fd8bb703a2)) (q (ReplayFast.packedGroup 6 0x2f0201dc04d1ffd004e1fd80e7079212640b986690cca1afc31d83af000e025a007c609034d002e0e48fc28007003c009800b0192031c06081071766000c2da8ba2801f004c978800b00ee2c040078ba12652000e0018baf00ee2c041fd83fd176e2ee42a880b28007045c5cd800b00ee0fe420384051766427c5dc8003176d003e0fd800b018e01dc5808225265a002c063800f020e45845d98bb907f215445d74013802602ec5d192ed00ee2c04773931e802701dc580934700762e9c009807716023b9498f403b802601dc5808239046600ec5d081fb174500ee00580c700ee2c0411982231745004e5d580bb1746004c004800105a6045c5cd81b90016037c03b8b0100762e9c0818b9f02ba3a547a4401385a601dc58080b500264cb205ac00b01be01dc580805f1766427c0838b9f07da2e9a009c00b00ee2c04081801280e709a415e400b801600ee03b930c8017002c5d34035a2923bea009c073173d002e03b8b0100262d3c03b8b010016003c01d8237047a2e8c5d08ba91ed20a7c77281fb05c20b7c77b83f5006a411c5d6822b175e34c405a8f1a84572eac5dc841925bd0876101822480772d3c00782a301ba00ec03b8b01046e08f45d190cb174100ee0078b4f00422ecc03b8b01082e2ec420d8baf1eba1ae4319933f054602ec5d1854f00764bcc7a48b9b1cfe406a01dc0771602002c01e803b175a2e84100c1fb208d02ee5c880778176080403b8ba684034cf405dc0ff02022e9c2e18bb280ef02ec5d7807717722d3c89b8b9f00ce003c01082a3027a2ecc06e8bb1267e0fe420e8325176e0dd42748f070d96108c85781f980a23a1a05dc07717721ca45d380bb040201dc5dc8729174e07e406390c325cd080603b8bb90e524ba20fcc07717721ca45d3841b169e019c00780dd055a4b9a03bc077174608d498d4175853a450a03bc1f904ca05d45d784070b722ecc73d8bad06420dd435c8065226e2e7c8668ba5052a0804987864b26862e9c86580768403460c8bf92fa83f305d45d784070b722ecc73d8bad06420dd478380650b462d3c89b8b9f00ce002c007855903f2013c0fd80330a5a155417285e917363b949148ee7035a2e9c5d28bab26864c0a0fcc5a302ea15645d0807704024be203bc5b9176639ec5d08175175e101c5d6832106ea1acc3428101169e003c5d292fb03ee3da414f840b17620afc12a807682eb05d420685b9176505d65a78067001605d45d3823504762e8c5d08ba9009e07ec01983310516471a0bacb4f001e03fc7b492e1174504f620b82a32609045e0058f52817b0fe47d440bb84762e82059c00f083202ec14f80b3223502ee20c8ba7071200c463c92f4816b057498040b3a306040c5cf8107176601ce5d482d305be0b645cd8f3b175501c62928542806b01c45cd8b4f26862e9c99f8bb3001e01bc01a871b175e03a45cf80df1ff207cc5db84750e9e396c432407181d22e7c99f8bb3001e3c44855403596024d0c7a34021820e0912001cb010006004e0099149174d000e5a7800f00060a8c7bd401380d64282001cb9f16022e9c0ae80b5017608cc5d1802117560c5c00982d3006a138427d8f6f03ca2ed400186790c5e02e201ac3f5001e1372009cb010026462c9714021960208cc5d183f5001e004c26e8b9f1602057400784fb1cb62ed47e78551248a2eba009c2ad2141002e0078027004200bc1978baf00262e7400583f5080e10141ff83f917722edc5d88bb3077646842c6842b055a0a8c5d18ba700e6154a005c00b176e02cc0fc807100262e741978baf022e2e6c00d8021006a2e9c7c48bb3017a2e7c38c8ea7160102f605980351cfe2e9a01ac03525cd02ce03880351746045c5cd80bd016645140ba8baa8167036c03880351746002c5db811717360424059933f26862ecc5d38387053a052432c8ba480e3002c5db832f175e045c5cd800f08e62ed4038933f03f22ecc06d90e080e30cbc5d78117173611cc5da80351746002c5db8021004e01c40d68b9f226e13fc580813d04662e9c32090b8827b036c8444071806a2e8c09e8bab00e205d6150931680e301c4169813d0d2e2eaa09ec117173600d45d182d500e301c401a8ba3065e2ebc08b8b9b00c202f410e800b176e0084013800f010e2ec420a8f8080e301c45d380c7006a2e8c00d829a80e300d45d181171736018405e829d174a021477690ce806b002c5db803501b6003c26f4035806a0cbc5d781171736042401683790d6e3a7411182d3224a4cea01ac07100162edc1978baf022e2e6c05e8473176a05d409e822b177200d4580815d173e13fc1da872f176108ae0098b9d023600b41d9417580e2002c5db81f900262e7408d8117173602f4084802d054a2c0489b8b9f035a00d45dc829902ea08ac1698ef8806b045c0168223006a16f45d342a5822e2e6c038800b176e07e405e8109005a0a9432281b9175600b479e43b5882a3a3a152c00b176e00bc007808700022ec47a48415077618cc26b83c50d9a1384211407180162edc0fc832f175e045c5cd8021004e003c5d98f79081e2e7c06e81ad02022c040ae807108e643845da4071865e2ebc05e807083f30084013800f01be4cfc06e840f1765002e016800b174607e4155932b00162e8c0fc82ab022e2e6c0dd832f175e11d405e81091f62197435c878d1e26) (ReplayFast.packedGroup 6 0x4761c7839b028a1ae473d8f831efe3c545a790d30cee042c0cf92250bd20b4c0338ef71d1a080408e85d90aaa10b46228d0d1ae235a46b781b3219531160ab8bd7105119de6518cf919aa2f2465681ab02ca19dc18b8ceb1dee338235ccf831e2a067c73d8c4518a2000c0c086b9187e431463a46b9990e499c647414587360e3c73d90d3028a30fc6478c8708e63e0c7bf922518a20b4c0a3865d0d7246e41bc8c8d080e10b46494c2d809e438a2a7cceb08e638b20a2c54f21a62d3c1cd838f1cf6013c0338f831efe48947438f15195a35c46b48be91a960b4c16580c701be01840ad847301023bdc17090c3028a356c1008efd03720a3408d8f090532101c6ba454f8a9e3ec40fd8067169e440c08d8539009e489474380c71d9e430a2a7d22505a609548698e7b0a9e3dfc78a8cd5205e30322a7d22521a62d3c61681fb18f215242a780670bb6046c1004c2d85a6095473d85bb19fa40bc78a8c2ca1a74314165467782fe0434071803f0ced426e01f8183213510b602781fb071e31e4156854f231641ac21683532266434c7c250e3a442089262cc1b918b143862399340a1a7430c2f4804f03f6019c7438f1501820a0419682990b3e394c1b650cf82223cac0a750cb88e60a42862c2df244942e62f4917b0a460ccc84f50b78a3e071428a4fef8a4a3fbc43b4d0788ba3a4a64fc28b082e413264bc1ad1a1906d60da81b3035a06e468341b5992e06ac0da8caa992f327c64b4f91849a3e42857d2070a3542ae91490cd0bd24c8a850c4711ec5427e033804d2551234625c84b511a121ce25c8872a12f47bc25b84b511c9391e72385bb1bf941ee237847119cd0fbe1f7916507d141c6053859f23a141ae20b82428abf2e7c2af5061a536176483e505d86a63dea80fc0192511406e0738e4c9fff105c1dd4b1782be2c5a7fcc5891e993fbe2d5902c9fd33fa433c4629860e18a27f4cefd1ec539361e483f71c993f3e94681eb0a3135466a88d4b0b7635d26a8c5c30b723542707ce091bb616f47074e9f98e6354c0ab8cdc96df06ac5b74baf975e3a7a0a3c15f028d3f0e2ef91fc893712a424d45678b12159a7ddc4ab21c50a2604282888d0712243414fb387f23f5a766c26f1d993ec60278f84827b023c09e4fa9820e3fb2347c4c10d1d3e5607592989f1303849284d23882e348a5a4c15b16913e0623791c09503186c5404a8f83362a3a7bec39d227d2aae0c78aaa9ef716547f74f79810248fa7b8c0fb257100ae015901e9edb019c8db45658b2215921f6c0ef07d9282e2ef8a0a8ac7056c2b14a3f896241724ebc4e113ad28ce51984cb147d3da674b916f07dd03de07b914e9da301647684b6f81c62dba7b1c1b325053d7612c92849ea707248354f478396044c0cb817a9e7b0aa42bc90489e77057c7d94f1b8976122c30d85149df712f42cd842b1ddb0d4c1f442ab855608a2251c4cb09453a7e805809c9d2b132c65b4e758992128a738c5e5237a44e42ae82ad2315399e1d48fad074d32de0ed8cb69c7f148c89c8f630aa91d360ee84830e99361e2ee90609b0b3a5c7cb443b8c2610ec2e246978bba1a5a665c3011ce932de8cc915323d932d62c8924e994b4a3421a8514987316945724c339ee22e025d1c303012612e473382669453177451548778b0615f415485b28ff721dc3fd8a2884af2e8c12b8bbc87eb12ac1fa420784a2081a10ec2eb05da0aac10e4bb99a6e33040ae8b60976f48a417b82fd055607241894bb3905e2ed448e9119057a2eca5dac2f105912ece15c890b125e3e7409f8cb7047a2cba038c595088a111c739807108ba0b3a5d8d15306392ebe2cb8e70975b16540384bab88fa46b2589c15d02be2c4a5d4c1ad03c12e9e0b28fba824f05940934b8d86a64a4a5c5cb8d07922e2a5d2cbc519e12e8e0488257196a09746654ba181ce00dc71f8f5c973f0ccc1c14b9d803a00b409c4b9b818e3fa25c8c02d00624994834836a970704c4095893c96db016c7e94b6b92d244625adc3c307d52d4620284e708de0dec95f8484967f102c1dd4b318802425a58fc05900aa06920f8c0c1019607c2449d04511252c6e82c88fe9603044c0bd4ab580a647aa555c113037e05ea547c0f70157014c055480b94e6164c4b5449d894e1324862849c8c7b160c14184170c79188e40584070c452a36016801b0431264602780788f1b41642a0474f8b3209341414337866e0f02397cb5116da08f46c347298e522cfc39784e922811cbe6c2823716b51ca658d823d04622dac2748b668e3718241f94719842204c416746bf83aa0c6c35184b90c091a5e25b812120c11a164b88421129119a60478415216d192e8b1864b1569196621581f48c97458c2418a8c8c9316e4322c5bb1bfd188655584cb158916d60df929c8b1b226c440847d1119154e5c185531872059c598455382c2056c58f450d9a022e640ac8c94893f035c1124457a2460baa1ffc59f08690fd61d687d9093d0ed603582008767329461943af86a24a3a1c3c17905290dd62d18cb2865f165412891031fdd0c961838e5c85cb187473842a58986119c1cb929085373df40cf4295803604ac934428b8b3209342c14245842204dc167422b8b2e167c04e41bd81f602a20b9c5dd1321045e2cf8a8e8177175417440b587f606f435240b38226476203bcc9d0302))) (q (q (ReplayFast.packedGroup 6 0x20414781b90c4510b66438c9120623232186c157205e3dbc60e831718190a461cf90b30a96176c26f8e530a2e391c325858c828b11cc2388df8823b110c4f0407780ee431486782ca80ef48940278e87018e430c2f4810101be03240608f151efe3e0c0028067028a25a417882eb1d1a17d41ca8f9b0c0e442c7c28f910502203417a8555127a1724084807702390516912804f1d0e031c86181010192030478a8f7f000a07ec0338291061a0fac0da81451ca6496453e41459e2a013c74380671efe489406080c70192430c1488145061b07ec14985e907da18d418692391f0a167c14043ed866a4112186c033077a046c29585da828b0a440a282c7009e3a1c06390c30202030478a8f7f1f0600140fd806705260e7c0da83eb0926408c4ee887b11ca0ae40ea8ca685270dfc33f80328523051477b82f8836b2f145d281b5178d05160a281dfa44a013c74380c7218617a4060806705d6077c100c93d02260b2a0efc04f1d0e489406390c30bd2040406480c501823e0c00281fb00ce176c165811b1ca6427c1bf8335073e155417a8f4b09263f648574145a44a013c74380c7218617a408080c11e2a3e0c00281fb00ce05142a88549073e0a6472982cb154204e475f8492836b0f3467b4145a44a013c74380c7218617a408080df0192030478a8f7f1f06001403381470aaa0474165852b0a5a24f40da812b028906d61e28bc5077a33c41e68bc6828f48940278e87018e430c2f480c103f6152c1bf909f05950516912804f1d0e031c86185e90202032478a8f83000a45ec2aa852b0a5a2d6c654887911c607544ec411d979202046568cfd19aa33d46518cf3051e01940d58622817f167c32c4005809e019c73d8b4f1efe489474380c7218617a41008005017e04445508549058e33842e185b919b502fe05f82ca80ef32a464e8cdf1782339403b81ab002502fe5a7804f1d0e031c86190d3023a001491285e900ce0e3c7bf82010192031478a8f8307363bdc0a284df017d05165a7804f1d0e031c86190d3244a17a4033838f1efe0cb40648f15073610b431a86b8817f3bdc05f8cef187632ac6738ced19d22f0c83d803f030a4ada05fcef7021202fc14c811b036a077a05fc5c319b6183c66c4005a44a013c74380c7218617a45a78067071e3dfc1008109065a03241698f151f060e6c73d813b000a051c08e80bf0a920b2c77b86b90c6a05146a881ad052502fe0278e87018e430c1c7839b00ce2d3c9128f7f0bd2051c08e820102120b4c78a8f830aaa176c216844702360c347a581bb017e0a420ddc13b035a32c40dd8d10852339ec1cd804f1d0e3d2c28b8e8d1e2a067c7bf838f0522170c1f68df71bf640c470043ed8c9620a2148cbd905221d0a186c39b1f063dfc9128f15009e3a1c0638067169e430c2f4838f040200140a38555085a176c08d811d027604241698ef7036a02fc149c5c305250a4632d8290852737bc6f5865b18cd051e912804f1d0e031c86185e905a63c547bf8f83169e39ec0338201065a2a84089852b0a4615247c282c7025e3a347c5859f028e0a4c70b83fd1c350a4e1fc84071c49051e149830d08e60de435b8e9d028e44b4682430d9c52378c2de8e20852703241e18292828306b40af814085273a447a58a491c31001609d804f244a3a1c06390c30bd20c1417582c700ce013c1c78b4f1d0e031c06490c3244a17a419680050c6a0804084839b0372037c1698f151efe3e0c73d811d05260c3408d8f4b0a2e0fb43a1854f0cca26d42e18df88ccb055c0ad8d6a8a9f000c6218c85002632221f6c1b902760fb432d85c30ced0fb60dc82910b8631ba148c54f08e6057c148430d80c20b4c14c92591f0a0954332830d01021a5481783ed0b7231c234ac1b90d2a11cc32d82918522313a34acd790b7a3532186c1b900060c345f5865b82b6153a186c1b902ae1c742a7865b181e1a54186466580c219945f28c09183e021c1f64665837201843328d49189a359c146803f1c991996040806107da40bc6344635a2660f0a149c04f1d0e031c861811d000a48942f4832d03720b4c78a8f7f1f060e6c1c783fd07f202fc21690ab1ada308c31a8c8a817f0fdc1fc8c85183e38ec6b38185174e3ccc38e4005a44a013c74380c7218617a45a78067060a08040dc813b01be3c547bf8f8307360e3c35c854905322a8408d811d085a02fc1fc83f71a4e307c6f98dd7000a359a05fd225009e3a1c18280c7218617a45a7806704020e3c1cd8f7f1e2a04ec35c854915420bac1788299023610b47bc811d088e04241698f831cf61c8c05f85c317ad02fe0dc813b00c2037c1498f13017e19942e18f4b0a2e347c3258bd91fbd2f5e69f815718c51c8e033804f071e0e6c5a78f7f244a3c5474380c7218604ec18286b905a606e40a086550c6e037c62c85e90532080408a811b023a3de477c828d17f2345c6e6909b18c51ae62f4917b0aaa0bac1008f850bb20b1c87584670502167c7c5467799ae34846fb8dfb0e4638022a7d0e10281077e2e18c9b0b86336461b8ca7177e334c0bf8012828b0fe41fe83f71c7904760a2839b071e39ec0278f831efe48947438f1505a6037c0cf86b921a619dc08e81b5188a1c740ab8bd71dfa19e40ef88210a9e38bc18b8dfc8a9f153c23983171be931166868d711ad22fa40c1815b24b5) (ReplayFast.packedGroup 6 0x1d2e2c78a1c81a7034c3a583c7079a2c3a60fcbe9059d307609a9053082a45f402e9116982f2d646a641a19002068260ac13509c5157e2ec855e9823072492e4c0f973a0b3a186c17b16022a341674017802e0c32147c017051d0a4e00b8292981b005c7684071802e01c2604c0171ea50cbe00b832e8f1b005c3c64b1b802e2c6a334c0170cd12e4600b8b90927b005c49e4b83802e2e0a449c01711252fe600b8f0097d3005c8234021802e0082135c01704d52f9600b905897b3005c87b4bd7802e31da5eac0171f312f1600b8d629787005c7194b35802e2cd257ec01715f9109600b84249783005c8344bab802e440a5d3c017222100ae00b802a974b005c85d4b8b802e40fa5adc0171fb52c3600b8e7281bb005c06e4a95802e396a019c0170065298e00b8e5293b3005c72a491d8602075418f46bf86021afa45fc54d209922a645488bf06062472471c4a9096a286243cc4b7096a233a402c01701b2492482a47d383ba21aa3e3c017014e1f1439f89451dfe06923e1c59f014e0a0a3dfc0fb08691eee12882f68ebb02bc880805308d51d66057871d80a6015416746e98bb6153600b854c86eb09041ba466584921314053866506560cd480e4665802e3e6401982f5204114060df818f03d50d2e1a58edc867b005c0988d3c8577005c2cc8f91049a1604585802081ab040c89a40d397162c32068c3210679030e21f8d8680db166c776406b858e2c92034c47f1709019e3748c6e804b059c0b08c3680472d0c65381611a99005e33280d3018601ac03380170046009415d8b4d01aa0b1c10c875900d201b43e390830a0101a603380c301a6009415d806b0cca2d3416387a10e3a01a45ae90a702ae08d43dd406d8eba009403580670186034c15d8b4d0046005c10c80d501a201b47888509233a0e8c29d860c8ebb1f1c3acc023002e009403580670186034c15d8b4d0432035454a8759091e1f0a3acc0c301a6009415d80d5004619940358067169a0b1c3aa801704322a543ac85010f851d6603380c301a6009415d806b0cca2d3416387a10e3a01a45ae816516491d56758848b0bae45f2229cb5d030a2c1a06ac71d08a60344061806b00ce03540f981dd16b90096012806b00ce034c06182c3169a084c22982b900d6019c06980c305862d3438e866501a201a416390a716ba07cc0f58aad10090096035806701a6030c1618b4d0cca181c305859d0b3e0b1c3df8805004a175c2f7846714c51c763ac8754804b009400b895f0be6123438e47598eba2a543ac47b3815a067a3d7cb2902b62c623d2c13508291e762cc860c8e87029c2cf82848e471674556471d86da498235cc30717551a5623a8cd68a0301b40338025002e0e9c1d2842b0a0214ec1b6467f8362078233bc1db1755199606980c300d6019c1618a788cb712ec8c6465989761452229c65901aa1e9426584530f6519663d9879d12d21eba325c25105f918d62cd835d09821f4a311ce9720e516361a992cc8aa30d5c24685f30c0e182484c4493a4e217cc2ea8540882b130c23644038baa175c2468eae86cf14a40fd853e852316e42e18e02851f022c8b4420186d60d9c2cd855c83bf00144c841bb879a010c19080bd0d4e0cfa0a4c081010e2f520a3c4151cd904ee7308b00800b0a44163800480ef3d2c28b4005809e3a1c0808077000a051c1cf4077809e07ec00282911dc6489474380c721860b1c1ca8f7f0bd201dc2498f8504aa037c0648f15073a052405f8f910276168c2aa852d077a16e40308de1051e355470e8e13182a06b42019024827701dc09d829103f600140278e87018e430c16392250bd205241ca8f7f05d6124c7c28f15017e09540648f5b0aaa14b41de8e1f1c36494c35986371c2a379c8148c168293013c0fd80050522489474380c721860b1c1ca8f7f0bd201dc09d82eb09263e1406480c105a63cac78a839d00ce077c1408149256206ec7ad85550a5a24f4084820116b60ef2100c4dd1c3e40c471541bb9eb6386a0a4c2911efe013c0fd80051dc6489474380c721860b1c1ca85e900ee124c7c28f1504aa032406082d31e560e7403385a30aaa14ac296893d04022d6c1de8109029213740dd8e110b1a16f46ee41bb88ea16e471141498376101c35b8e9d225a05242a881ad0b86340a0ddce11037616360308df5184238e46b4828f080606b481341bb89b606ec0a486550c6e405c2e18c0883bf013c0fd80050522489474380c721860b1c2f480770276124c7c2860704e217d40ef82fc880f101c1bc4551a25a325c0a444938182442c85c859510190a460fd8c2d059607ec0028f7f0522107c77b8f8300ee013c03382fb05ee0be4914829305e20e7c7438f15018a154414c8e531cae408c2494551a4520b4c8bd8f8504aa107c2e18d510b7231c48178c108a9f1774551409987ee0f242118f31013115260428081010e2ffa216c489097611b2186ce5308d50a460278e870202037c06480c501820b2c0fd8005244a0bc42f482d31e2a3dfc77b8f8300ee019c14883950a9e124c729929124b2176c44982991f0a14ac0848549061a172426f825523fe10b48178c2a8a9f1384811830d0532395c17c430d8bd20b4c030855522f624f47c2810904aa15240d6830d18da320c63d8c871926000c14680810c4515260308d6117d235d46ad8d691a96)) (q (ReplayFast.packedGroup 6 0x24fa1b5cebf06d5393685b81eb0a3d15b6299856c992f04dc64b4dcf8b2220ea60cd1df07e115b62a6856d011a3bb2499c3331d3624ca12dcdcf1b22096c60c4e0381b6473a19cc52d067215522bbcf1d074515b62d6854d0aee15b40668f5c9bbb14b46ee4df385fe0c04459427fa58e09fa41cce4d152e12b447648359c0637ca419cdef046a36ea1e8c83310720f4441a4fc586060bfc4664a0983ae07545044fb194c635e27ccc4df0a2d33760af8cdc9f17226c0ed885e9ef3186c2fb4dfb9c4a37ea7b7cce110b53d762988eed1d3616ca7a9c2c9041634f224dc4c909353d065288f338b5a1cba798c46122e13c66528872e9c63024c7184b6996f608d45b4445388a61e82640c24310ed2fae831914719012f2e1148b4c960b3c141b2901f1f6e04d48298b0508cd2c4e5e58b1317d53c4e3dd809c9e231504785c2cf0a52149c19e4f05898613141b24b97972e08fc11b8e011e5a3722430c861084221a2780c22716991e3616781370f193bfe2228c75059d3be644684cf11293bde26083f08673175c19c4a199b6605846604a179432133c50b4c8b9e32322a776c57f0b02023c2a64c6180b633f21b5c05b06d5019e630823300cd31866308159198d3b4613782fc907b164441e488391060daa75fc02f003e04e2759c43321f238b2757c2691f893a461998e9b173d39ce01c80370005079607481e49cc3103c28c47f98bb2175c3fc4c598b42316413e4d75841e085c6ba4e5b9576133c5674e55a23226441684e5398ea0b2a726c4b7095223ea07dc2c90596016474240178f7a311c1ae84c10b363d5c8e88055002e4b1405480c901f60f0c7594df9a4360fa2453c8a71bf1391e0468e3f8112436a71ec08d01120a0a6b7c7130e8d25666b7895909522b0a70dcbd51c3600ca71dc4c106ba083c10b80169c732b0c25688fc99b70a8466d4a25a4360e8208eca25023938ce1248e2f85fa2c2c5804e2d869a2c345e04e2b885a35b4714c20b059d359e623906125360d746b3928e9c4b0c0417f88149c43084c1ab88c89c3f0ad44914e1d8e8603543e1412d826604b45f24e1b82f2304484a4e199dce385e91482f6966b1cfc59a81169c2b43bc709c59d178938465cd8b8a903b12dc40e4e0386020bfc4554bc5a50e2f123d9c15310023e7406281c10f65229e18082ff114d201606b8804843b41f4623821d0f7923268848245119132c6877859d21a2415c6584825904a476c8738a02989b2d3c6264d2181c23d720dbc029036d2f061a68bc09a3f43a46904d07a1d2347a5d0c32b1a0d0d36293834c8293020c0a4463d8c7a15fa135c08904d50cbe046832e97230f245d041b7803a2e42009c1b700252c6e2cc92c880e34b2c03848c9a1de2c6a412c8c9104a077447e4dfb90320c0c4164df9916a0c0c4844df592460c0c4614df392420c0c460455f8bae157a6f0c01f014a016c8e84ddd8672175c2ad4dd782ba26d26e6c05b06d935e66b690ec9aeb0b1c00b4d71894e12cc47b4943a41612bc4a14d6f92b22a6208ec11d13bd35b61ac834718ea298c9694a9588ca11b42228c7485230a447234005952a00126b5c03505ed35a62d28fc29acf04bc2228b0c9a4304d48299291042e34826b2c02f02a10b1613a82c49ac700c419889d8903b12d440e4d6183923c126adc35900b211b26abc2f716160c4a64ed1cd1939355617c82f702ee47d406e46218c4213248da4d3fa4363c2a69ec33d0595349e16482cb151a355a3fcc7f913b1336e66d827e9a43083c5314d1f898604d47ab905308ce111c5864d178b3e3f82688c523195534362c485911271341649e85569a07084c2a245398a72337a4ebc9d7241212a44b1434d869a4b3267ecaa1027133e602a8059034d33de2919139064e48f2655c35d2599325e531846495bb1574305860724de44a428f8c970a3518d62ce8adc843b149c65540bba59a18d42ea85d9043a04440a780d7039a02ea67ac2bd169933ce06380db086d33c64068556800b00142a04c97a32638fa1b1c52306c6325a674c2210b6132c663a9084981b32c48688b4f0a7a17642ea8c0c99cf2d3c5d58be50a7902ee2948225017533961c781df2271338641381d503b6226266fc4590bb5336e8f8828099632d3c2a2853f06c62f92655c52918e932a625384af1525328e018801f0431327690b8ac2829717a417482eb0442052c88e4c9b9d56027472b4c8f86b2323c1d44c9794c63b3a649c359075201342364c8f809a11a2002c00507453236187831101b900ae00f802a9917448c17c42db85b632267a0814e990f17642968c8588ce31d609b8c749907320c526445788ae0be23e9c7d31489320e2c58a1c98f34a542334c0d981a11aa63bc40d173d2e8e2c98ba298eb04bc0194697887e1a5a2e0c21f20d913be25784cb21be1b4427745bf8b7e17046b24c7182220bb2634c3012299318e0b785ce91a3044c09c487990f2234450a4c59a4522d323e3c4c50f8d313638c907902f222fa519ca330992133c51a4667814e13140d142d7827e0b5a2d4c5a90b560372209c5a90cce104c8164b0580ba298a372c6e50941095e12b81611609311653184669887182c1424a1b857a350a46bc8d7097212cc50d48d791ae12c44674c2d88d60b3c22384450422082c0194c2ba46a2fa2611c1c102a5308606480d903d5) (ReplayFast.packedGroup 6 0xef61138f18839703dc1638eb705e60af41de81cb0c363acc0168f008397072c8b8859b07bd072e15e8eb706ba118c2198ca5081e072c21a43bd857a0b1c07b8eb705e60ef430385ed0a7e176459543bd9f3a0b1c17983bd22e2166c84743bd857a16b475b835d08ba118c3ae8bb314a22c5432c8a510b5a13545198c2f10da058468041cb818e2f2a07bc2f3092642141de8d1f0a8217c42f78491142a3dec7888d09155a12fc8bf8217041e1ecc58f853703960af42d685db23c22fac06380db015a10d426f81a703a629442a280f7142e14322a2c843109e42c441745419ef60ef4249908505e615042a28877210a34242199093097e069c37880db17d5151684282f30a8a21de30d809c8a8b421404e8beb097e147c28a80db1f250ef624982f30a8a17c42f78a151ef64214167820f1152343443b8491077a141c29b88d6877b42141678b0323e621e47bd8a51041e3f6c1538beb02de036c46b8527077a287c432894b10cd235e83885da90ef29442d6848b002e235c26a8a3310ed15167bd8493210a0af42a08217041e15148bf8e6393223f6c5f580c717361ebc40d80a908a5151653184688a830b3c249c2c722320bcc24985ef0a8a15042ce85d9057a2cae8e48b4c89270bcc16384929607166c731425d82d2057c5958b5904ba2c0a3d7cb2514de2eec96d81d50f5d285688c8991059d03de06980f7125b39343d08b5d047e08d40ab8b2c91c7285449689bf0bba238c7e54a1f81a6287a77bcc51168e05646564e238bce3de23cdc4d51c4628cc3cd4ed38c12003c0d281bf2439388e26a843310c226d47114ebd882216ca74cc9291da625b272fc79d0a6939066d684051b69146e20c851a9c6f237c49d82b3174521ce2f382cb093e083c16442cd8bce0b34165812f0e1e0b22294c52910e643b26d3c28301aa0a1269fd0cd1c6e0bda294c59d0a5208342a148738bb24604531465b9d323bda1afc42b097a122432d8873216e0d7c26f4c718bce186c2fa4afd8bce2bf20fad23908563bec2cd83531a7e07d23a3cebd0e8d306635382b713ad23be0ea88ee95fb186c8c342cd859a0b2c24f820b05910cae2f382c906560b2a2bbc5e705920844165852b0bb633f47a9833505150cae5c18f530bb6369c19a832b06fe08840ef857706710b3660c8afd059a2a34387ce5f0e1e430c17580d7029d306616482cb026204ac7c28e5e95fb2e7424fc49f1c6e31c472f449f85d60ba424f900c884f306421943efa2560f021dbce410c290d7e2cb80c9076e109c1f7413386962bf41af813308d93da67e0836908d10fc674b8f6907e13bde863827e893b110c24e4ed78982408477b46a7a1923b5a068c6a701a143164068d049fdf092417b4bc3969e2f0c6ab4f5f898a028c8d34355898a028c1aa441d883a15f21dcc3b900653b5e4f084a713c501ae03583b2900b040476b47938f762f520e5c1cb100909ae12687930e9e0bdc701826a9d9f09346ab4873885612f41a8865b091243b4216851f25563ba41f545ab849a30d42d58d56903b14ac7674533903a21cc40f42078a66081a16dc1cd05b538562ca8fee9193084c70a4551842623221a5c4450695100e201855081770d7405d44ef890213ba149c08b05251a5e23f86968dcb12b437242db85b63d7a643c52f190d30766838c1c8ccb02343324fef81b63fba251c5df094509ae07c826aa1770ad45d150b98516327c1dd50b39e4a1372857c12b059d02660738098923f16442c7891e9cc3398428f412d8bb204b494850ab86b60d245ea4bc384a22f0a853c35724dd18f6126863c87a712e41e9509f8a1641ca35fc58b0d7d426e86692769db3120476c4f3594c2024c4aa49458256082c19e8be907da25126d2c2371b4920f62c4883c9c7f023479a860b1c7d113e062844ea1332aec5678ae31f7629f2140cf151efe0a02841c32d17e941f66798ffca0f722541d6887a96372c6c16750558572415236ec2ff0db9030e18080c2861b0c341535071854e3f8472b430d9fc20c32834c2fd16160c3229ace990a692c7e58f9268a0cf43a409a8c2d06b20d1c831ce2900650b1602a82c4a0c3414c68385391a3d41662ee8fca97eb37345fa82cea0ab0ad44955047a08e23ec25588e4a08f12e42568a729ca70b241058e529eaf12ec7ab43678b2a0d9c113503f8bba39a271cc5910b1e2522418c5910b1e20c26b8cd711c7140c626290708a3b24f428e502f8b122b8a814d20508a93d9652f8e6695ff241425c8a7e90ef2bfc96c8f648cb312ec43b8658a04f44a470a809ca04b454487d4581951e2ad428f45318afe160429883ba9f9f0b3c83c81950e9d2c6e58d80530e9d39368538c491686056465341bda3a2014c0de80a907d203242e44ca5994a03647e74c97825e04dc019832d192d21de7a58e4c883b107443b5021837a0fa2512ca2507d132a62c8896c941332a456284a9153506260ea81889203282481081dd12013f164f582ff12a937ce7e28df31255408642f8a091199407e1a89066a03b20a4259889a9fc3035c1298b0a9fbf453434d4fdb900242547a3c1cd05f10d167928f47212902fe0538345017d2fae8248d56836b12e4049918881a72fac069815903693f661a38c74999311841b54c1794260c044834b139626332412e8c169f1716444ba4f5d9f1620a249fc4670bae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec766826909250c365cf8c770a3502be06182f300d617940b885f30c1202bc49f825d08ce07ec02e87f9088e3a42057c2f300d617942f9861b02e2264406181ef0cb202ba155c2b91c3d095e15986dc82e30b3c061c2f300d60b1c06185e52232095c0b885db026a358c74941718bb22e0c066817084af089c12b8b82844f176c6b1923c8187446416382270185095e86c8b4c844f00a4066822301820b0c5a640c3858e0bcc03585e5044e17c412b80c3221204dc28e4257858e0d9c93740c389223afc60785e501863ef428389d90bb614ac155825706190aae1559119156a3162155c2bd1ffa041c1b540c38922303c88c832d0186095c67a922920be0bda061cebf181e44642f280c3169a48a411182ad018e036c055838304fa155429585a0818721e42488ebf181e11ec88c811f0bca183474985090bb614ac64180c305562d3411182ad1aa10cb62488ebf181e11ec88c811f0bca3cb415e923d0fbe095c29588791906030c79682ab1681030e427886510c6030c40d42ab855622dc46988cf11aa178c46e42ab83aa25ec4e189bf138a178c4e64227a2320b1c179806b0bca17cc303861b0aba14e20dbc3450a2e2aac7b9406b969e01aa07bcecd23e2031c6ab40af90d2206c4318843109e2194183867680d703dc17980af00d606dc113826b80ba082c13585f10bde402c615426b9e0a2c14099900b0bda3f4a113c2c700ba45fc75b82f3057a2a34441886b0432054421a81ff065906de05780f700d60b3c7828eb705e604d45b68365036e17b4306822704d501ae64580af01ee0aac16383bd0a8245fc179806b0be217bc248900b08bd15062618c2c88bf45fc03582110416264455684bf04f6069c287886d1c3644ac50f406b9322097422f87fb10d610d403585359fca3ae222fc991155a09dc21a886a877b03dc05782ab058e26448bf82f3057a2a3443583bd02a210d42f7845f0c823e4c5198cfe88bf45fc15e8435155a1d540f3850f19462a3484a8191089214d42ed85970ae615c417b80d3060a238a21ac7a1086a056c0b38b2f046a2cb221ac06716d10dae06d83fe855710d41b5905305e60aac3fd84911f9e16b452884d51466392a155c435119616b452882ab0e5d10d688c82ce86d70af45a682aba4520aac17b432d8bde337a12bc61b1cc902be0578eb701ee0bcc12b836506d610d402e9203110600bc19681510bda17bc73281ef0f5e21aa21ac36b059d095e0578eb701ee0bcc12b82c700ba1d540f783bd0416298c22f8f691aca10d222fc5f10bde117c1968e5e886b07bc26a8a33086a21aa1ded17f057a2a3443581511259095e16780f7015e3adc1798cc900b604bc231845d04ae1d742f68d170f3a3edc2d683bc84af02bc22e8f9d01ee3adc17982bd10d62ecc2a08b4d24524a2c063922704ae2c4a2a0cb9b179502be07b80af0f66150416382f30be2322c24888771cca1512485d12b07751516436899122fe1514496826911af0bdc1508d5690ef26448bf82bd10d61e8446d81211459150605787b3059e0bcc2f89119173a089c2488cf51cca15023efcb9b1cfe2d323d9c2f3015e17c407b848b0f660b1c8bf89910fbd21866de823717111f7e51984d51fb61f7c68b8c2d0c1621ac430824d1d9e412c0638cda90c316b4528850c8fbf07bc15e892d10d51ece16782f3015e17bc88c813708b604bc3aed1c90dd23d02135d1e9169902be07b82f3015e0b3c4c8825d04d6186c0f7886b0cb3322c3d7426b85e60b3c4c8825d04d6082c32c87fb09aa28cc5cb46599cca1962135c991151a09ac435815103de1eba32cc86d13223f6c3d785459fb626446108b9b0de23b3c6ab8ecd077e287c435426b93222a340a8886b0f5e30845cd85b317d609ac25e8f6084d730840e9924d115228a415e88790de20a445378f4d0c0a0c1c3518f3712150976234846d0bae18242f940af81ee0b1c88c80af04ba2e74113826b1e81150658d8f4084bb03dc05782f304ba18242f68e33192d097688c82c705e617cc2eb83cf0a7102be88c8f9d058e0bcc12e80af0bae3ac429cc1ef14661354412853884bb0af488c8b9d1e0102be15e9119058e04dc1e78465098207bc26a80af176628cc4358c2f04ba14e6699823d169510d60358bbb0fbd0f7e4da87cc839707bc24940f781ee3adc17981cb07be17c42f788c91a12418415e92651d5a089c5f48b4c87bf072c46481cb05e610d41ef80f72252085c10785390c1217b41968e1a8a7344a410b8d070b2a2ab43fd85251d6e34243d9843309aa32043208a33164a21847224435839623241ef81cb01ee0bcc167853b083b2ab404e43df8396341c07b82c7119210d20e5c0f705e6072c2f88367210a03dc0e582f30be217bc15e83df092210d410b8b0320010f7e75b84590a722caa1b3c4611e622c0c24841cb839614941b38213253d0d9e0e5836701ee0bcc1ef82c70a8210743fd81ef057a3adc7ed87af09aa26d44d3441d8b2a149430d8b032122320420e90731c2a308475e85168a830af41b38eb706ba1d5488081ef1fb6124e229892d10350f7e89481cb839642140e580f705e60f7c249917f042e0af473145379fc205ec153449385e603dc0e583df086b0af475b81b71e010f7e2d68eb70eaa13545288a33173221b464a81671c95072e2d680f71d6e0b1c0e58cb1173a) (ReplayFast.packedGroup 6 0x1674292863d1759085610a8a3885df0bc40354215946e085451e82df8bd2148c17885f524b2181c29e8ba114410a662f48363200108569508a3d138624bc15a85e5130608542d1806b05fe16442fa861b146a178418390b122ae13a421d421593860a644c18215125e0b7c5038a3a85bf0b7c51e4299947a0a6416fca37055b188c8de4299947628f44e182f1057216946f382bd042b4a8451b41f194aa3f72099c2b9056a24a2046c08d088a111c2ec85d71d6219040f784c303e217cc12e8607034a05dc0f98eb9018e041410a81330776160c1288c1e8267175c2f9860709863ac422285d90d1e4864099923d043e2f0a10ac5b1013a46c41da828483e3175c75881ef0986190422284470bb21164246923d173e15540f88641233607bc8e183f30c1a17c4769879a83e30ab42eb8eb10c8207bc26186070bea0694147880d0ade0bdc16c8d56811b033c06680cb0182023c04685d90bae3e4c0f884bb12d2186c24585150bee1bc47f985b10abe0bc45ec41f1a1d207c2106c215041a00ca0b4cb81046e36a20aac155047e08d45b2415596ee08dc6d040bd828a37da03cc079047e08dc6cf407996ea08d45b1405180f201440aa823b046a05a414c81df05de404c05e42999b020b7c2a2416980f208d411d8f03020202f62e18d9503be36e203cc07900a2055405e8f231efe14fc16f82ef0462152a05ec07902d237bc0b290cf18cd01e678a90130d0e01e41ca82991efe37b46038de91bd603c41fc8405017a075c65786b2853301e41ca868720263c5414c8d9517e2362c6c98d911e460f3462b87db0c723c1c05e4079a5ae446403d807918ce031400d8157029e333a14cc1552026014414c8ded1e4631ec0ab8ceb05be08c46dc4299872a1a1c78a82cf1e46301c6f481bb1bd50896303871a80a3055402882f282d337bc0af8cce82ab3c540e98c1302d2404c3438e091c0a0f340aa8e9f18e61f6c31c8f07044a01ec03c80c50036053a112c395017a381a0aad0131c12013474380ff0ae101460aa805102d305a47058165219e31ca028c15500a204047048f150ae603fc7378c131b1e1a1c7029017079a18e4355822522320e54703832122d508960aa8051020203fc0e980c5018e3a7c1b3814f005a2b1c08c82250532383a028c1551e2a304c2b98d8f00f63a1c028804d1c0a31cc0b28e0b20260e547048e0706421aba2b9c1551efe013c74381011c1215c62e18dda82d33374705415582aa05a402781df13223a1c06380c90ae217941c791588ae3013c74381df0bca15c42918f7b19e115c64c889690bca3c540e985710be62094163800e8ae3013c743899103be17941ca855b0ab214ac406416985e205a212dc23b1bd905a6167816902aa1a1c8098b4f0bca44640268f23072a096c2ad893d02260be212dcb6b24de3c54914827d1d32430412d8dd31ba206ec5fe416982aa179478a81d30be6181c30d855d104a003c7918f2b0ae215cc6cb816902be0b7c65c4573847637bc0af8ccf05e205322b8c1550bca17cc78a860703a6186c2ae8825001e3c8c178857102d10bbe6dd816518b905561788155059e3c0c79182ee8ae308c411d8d9e85df031c11482ef1b16158e1188d9e85df08d411d8d8082ab055417781d30bde158c1788367009e0b1c7438ea10c4231fc0ab8cee8ac73c54811895f223105561788f1505de158c7918f03018e08a40aa883302be330c11a8cce8ac7074c29f8801033d0bbe2a085630bde123c03d8079018e031400e801b044a053c177806a8ac7150430d81d30be6179c1b3853f1e063cac06481011f31152e6cb816518ad151662b8157197105a60b48d968a83209c67081d7140914fe29f815702be31f229fcc3b02ca33b229cca1519ca442a28ecd45046a34e202ec05d06ae45ca257c45f0e11081623e84cb095e10fc7e189810e621cdc36886f9040a437a28dc5dd23f514261ab8d1e8927166c8d4445f841214fa1d7c489075d0ef61de86bb22d909ee849827b09f110161e68e7d01790f1e02a8fb9043105a60af816502d232e462b815516a90ef61fb83c70e550dae32986b108ea10145af8bd286d33ee458f436782a2054c00d80c51d0d0d160a28e00865b0ad415c882c828b051466c846f19a10c3632092ff235e16ca13bcb25177609dc2b18165165109de5dd8b17163109ae15c82b51241089e426830710ad07fe6cc8e01045a37220b8c5011ee5030e8fc888480d70bcc03580c302e2148c19682ce82e3030c17980f700d605c41678d7d0bca09dc02e826b04323e140ff822684ef4a442ec832c82e3030c17980f71afa01ac2f28171061a12442f9860904ed0c362f284bf04ef3864113852b0a5e14b42ec8e1b0e323f845f580db173e1d6c75d8558839709dc15e40f785e601ac2f280af0be205c419685d90a4614b418680f700ba0da468b8fb481ef0bcc061806b02e20cb4291830d0eaa17644c885e522b603dc5cf854b01b6032406c82c323e2054c0e540f781860bcc0358171065a1764291830d22b61d540f7852b1322322c70c80f70ab2124c4068656865b17942ed82270ff2462c06d8b9e861b02bc248817113220bcc2f880c300d617941968b9f01b6032406c8c212316054c18684bd23e23ddc249432d80d60bcc2f280c302e21fe42ed852b1322322c70c8559101a191c0f5875b05ee)) (q (ReplayFast.packedGroup 6 0x66c62d801b16c2059c6d9819d01ea144430680191b56015c78683e704f22b3200cc0130c4634dc0c88d130336316c00d8b6102ce36cc27f8db50a22138400c8daf09320ef200cc6231a6e004c0ce860d00362d84076819b18b60644689810d02fa00646d683f900ca0f742ba83691b362b3477a8fe71b51006e78a80128033004c78a8013083e188c69b8b610032006c62d8a8f03363ba42cf8ea5143204f41ed860d0a2207ba09ecee9151e1c847cb401b96c2188c69b81591982466c017801b26420d0a00dc6231a6e2d840ac8cc10382054c00c8dab2336006c009808901ea0e040a58ba514f1006e8918d131d2e3f5410a8daf083236d424c84cb0779006600986231a6e03d4193801918b6059c6d9838d24760d0a00cc19b03d603640e0903d1431004e3118d37002606fc0e182f88027004c6608253003236ac5fb86231a6e006c0c18db31432056c5b08c5b00ea0e3c09e90871b5104f66d68473169e1e5c03080e7010206e409e8db517ae36dc8278f07080d04f66d680e709ca0b9c09e8daf07924aea173c60f1b6d060e00c8dab04a6004c66086231a6e03d43438b6102b2316c7f3850105f1006e3118d371fce0b9a009c25300362d840098dad0c4634dc8158c5b17ee448c68981830382053c01380f5172236bc17d83438b7236da00dc6231a6e07040a7801b0f35004e3118d372056316c5fb91231a26060c0e0814f021200646d58013071a0e3c1a18db28027406474b8db5002636ba1a1c16716c10bee15184171f0d0aa68158d3684b336cc50c81672056316a129c0f5003236ac0fc8a7880332fdc3118d370032094c12c8fe705f509663118d370f2e2d841e6825904aa405c31f86cd0e56138429a42598c4634dc7f380f5057e0a7417b425380321aea020c3cd0c721af438880410b7a095412c8d7f1b6e366c0fe8f3d0552094c6d78561076106ee08f82ca80332fdc3cd8019009e013462d807b1b120f3402186231a6e1e5c0dd85b51b5a1aac1ca8343089a36ca2dac3cd01ce188c69b86390d963104211817d030613842da8d128f2f0ff41fd8db717ae36d2311c0f50c462d843cb8cc102ae3c0c62d479b81ea3a1a3cbd1230c462d8407a879718b605946d98ff10d0e36ac6898c5b02fe3cfc6da807b073a0e546d88e4101e213a42fe8f1517ed01ee07a807a8f2f188c5b080f50e05188e03781d317721e5c7a3806f03a6188a3cbc06f03a6448c5dc475d836213a41fd82890cf643fa2fec3cd0bfa3102087c10f19811d6e1cd91188d4f0fdc6d740f59e9603d231ed26b1b5d03d631e8db11b6a03d4274875a81eb36d407a8bf70d4e1d6e69b81031b3a03f453b4725a0563302353c6a716c203fc39246a78c7a36c41fd80df01921a9c3658423078a0f241e68daf048636aa353c06f03a6031431786a681eb03e407a472f9f923e2207ac0f514f11c966ce863d0b8636c238dc3c507921c562858dae8d771aec5b046f1a33e344a36ecb7f0082095412c8d7f1e7a366a35dc23f1b391a9e7c486239772058c311463d820e36740808a768c47403462d454187f203b421186cb1e0e18bc9a2420d91d2083412a809d12b215044749201041a09542f086a7060e180c684861d183241749208a090b460ab22a0c943240223a42a082e511d22d3c9008a21025638b44ac45939b160b1c6ed4541a402166c4ac44598aae156c20d8f58841b23a490089d7041a2562212c5e50be50d362a08f6e841b10943e286670226022c5e084250f8a199c089808b069a0832212c2131c390ede53a845886c72b841db89050c462a9425b85dd0b262844180821306c60ae457285890849188e2c98cb115c1164e1db89050b2612dc5528aff0c4618f45704623876e24142c984b7154a12cc56d8aff075e294a2c9c97714220edc482830105661aec53f80930b260af4311869b0d161bec7188ae904124a94167462394220acc1db862312091aee4bb8ae114220acc1db890506020af42c886bb04120874552914d0d36188a35dcae114220acc1db89050602203c35785dd15ee2bcc55282c71c751abe2c887d4895f0c1417b43b795c20edc257867791920272257c3b715b6284453a897705fe164415b84af1966168c33b8a7f084217143cb87148cef16541db82e4895f090453a89770b22284417f85250b2a0edc30e90090c1a2a9425285dd0e4a1a34257465982f23bcc76890ae876f2b844648a1115c24a1c40789770b220edc53f8659048219dc104820f04ae0c141a68bd48cef166c5e24659876e29fc570880f05fa05e471643b79422196412082f7060a397456986991cb20eda32cc5911422196412b820920a619dc55285dd21591966570880f060a0be4569816f02f219642ee8aa5026a414c7ab8b0c8cb312ac2c88a1105fe0ae48d18e6b0c0a1c7c36982090d221a4c167905320a2047c552865920ed0ede55f84cf076d19de2558ad2884b1814351862286ab167c21283551669045e21281168cb30f2c8204657894e39d231ec35d0b3613040978c0c8c47247445145e39d9e412c1578c4c893b120424e45b38bbe169491945739b8a37f41198b928ae3132c8e98fc28abf123c540842b1ec90a6e87a829a8a973dec8b94545a45232ca29fc4cf04291166292824d209a0a2c17b92c120f22c2c2d58e57103910ee37b806b0b9910162f285f486c7) (ReplayFast.packedGroup 6 0x167c00d85071b61006e00c80f5002202ac25e9227000e107c00d848908c2361200dc01901ea004405584bd244e3c0c5b0801b1b5600541fd8db509fa3a0200dc01b00a6001c193838d040228ba00dc01901ea004405584bd244e167c7818b6100263c3c13780911f7236746cd85071b6a14440798db10eba34da003c0f500323c0c5b084e1002636b4003801b1b620fe400a8dab08c201241e28540812313dc27e8fb8809300546d580ed00220064270801301ea40ec89d8bf706523e246d7863307924bda00dc007003636ac0088f7117ee118402d801909f636d42878d3700263cc446883d51a2636bc0c084991045006e00c850f1a6e13ec6da81b101ea3c0c5b080e91c82001c6d6806509c2004c01e8f490c5618c4317836b0cf633040f290110e9236a41848f08800f36b407a80191e062d8400980071b62143c1cb84fb1a6e36ac7208258800f006424480111d7e03d47818b6109c20fe407680151b56016c00386cb0846170c1e285b91b3a0db46db82a3227a0afa00ac0110032138400981b9256a3d44395401180321384009817d00362fdc029819b032a34dc68981ab002236ac00a8db101e2078433c862f256a1e6c5b04015802236ac00d8bf7033634dc0ca8d13035600640be84e1002600545b0803d01d21fdc0f0401580362fdc02980f51fd6006c5fb8053003203d46d69005002236ac1908f7d1b66019400d8bf7033634dc0ca8d130356020c029817d003203d405680911f4a09d485e84f91afe366c6da804903ee3e0435980150e06043a048c4e10026367407781e10cf23c1c7c08db504f63622008c01b17ee066c69b81951a2606ac0be801901ea00441f1824f012239ec5b0409189c2004c07481e10cf219ec317809119c635fa048cb2707c64b74137827b1b3a366c72082888023006c5fb819b1a6e065468981ab010605f400c84e1002636c407881e10cf219f431786cd012236b403283f90d0200445b08ce300760ac46bf82c51b3900466d880911b5a0fe400d8bf7033634dc00c84e1002605f407880f50eb600446d9409181ea02449758b608123006c5fb819b1a6e065468981ab00321384009817d1b6203c40f0867d0d9a19e4317806f19c635fc0e0803b878a0f643538422803700640be84e1007636ac00d8b6101c634dc0488db101c2004c7c481ed0c6236d433d867e8123024468980e31a6e006c5b0803b1b5600640d78db308c20e5c28383e106ca14ec5a941af811603840be84e1002603d47c4862d0c6218dc33d81e1235606bc6da8da9081e30245ad8d9b1a423672127c38b216902460718091003212fc89040e3803600ec6d5817d0032063c6898725002606cc07185030a1e36d46d990a10caa198493a849909b236ba071cb611b62025e01b801304f20f141e48daf20d60d0a00dc01b01c636c400c803b1b56025c07a875b1b6605f42708013049e36b41fc801180221c0c6604011835a2ea423980110ce9093e02d92e481c700ec73d8daa812f039c021ce7b1b6100ee01d80e101c6006c5b0403b82fa006427080f5008636cc1278cc1012e3df401d8db11b5a0fe42fe409782fa13840098b611fee36c42878d37012e2ea2127c0431b6600640be84e1002603d40888f3f1b6a1c0c5b08ff71b62143c69b81b10e5d025e33c862f1f11010e07a80971982010c14681c79a26006427080131f1218c433d8b6f0551010e04b8cc102fa03d40e38043078a0f341e58db11b5e2fe44e3824f24260532021c043002603d413c828d8e062d8204bc28d08e611c46d68db50832010c0be801909c2004c17383c5012d0b9e20c8019008605f4270801305ce025e04b863b0cf62ea47c98d36851b010c0be828d0d6e18ec1bb80971b5a0f14173c3cb0e290a360be801909c2004c74e867b1ec62ea4689818f1a6d09e67c480e11fe909660748d3084a72d840098f8914f22d4c7878bf680231ac4329837b0022050a0f6c0f1002600dc7c4862d0c6e025c84e83c50c7907061628a78837701ec5b0400796c2004c783862f1e92001c38b41b981ea0f141e680ab17ed06a653c8f2f16a5067627390a30171060e7428cc0829711c47e38db481a33ecc02183cd01a104f623784731b6a401c660410d9e062d82075ce971b5d01ee07a8f028033004c26a801880af3cfc6da40459eea3e2200cc9b51b69004e3118d3700322d8412c80131b62188c69b850f00322d8411f85351b3900660098db12026004c6d886231a6e00642818db51b6639ec6d5807b072636b47c086b30d523b8c7c18c5b008a35fa00dcee31a6d00663118d3700323b8c62d40199b66004c6d88e7b1b56188c69b80f5023e056c2268cc103823a2c20a801b098a064c68980191b5e33cc5fc401980322fdc1e58a59093213546da401b823e188c69b8db302b6330474580192246069200cc6231a6e00640cd81bb18b500660098db10c4634dc07a8f1516c200640f6850f1b6628640b38ea518b5006678a8b6100be004c6d88f711b56188c69b81a9037e07140e181c11a2636d46d48cc10106056462d9003151e36741e283d701d60a346d783230802190c598401381ea00643118d37003607ac0098f150c4634dc0e08cc100262d8450c81590a22316c5478e651dd1006e3118d3703de006600986231a6e03d40cd8c5b00362d840ac8cc1038207cc00986231a6e))) (q (q (ReplayFast.packedGroup 6 0x3b66468d6a81d712d46c340e783223842071c36124fd038624680e10a122282070c48d11421224246889b111a22542638357203a20a423d855109aa20fc2c88303056a038c37386fb01c23ce457d8aed02fe3d5435a8af081c7223444d8895098e1bd43ff887b2472228a070c4c70dce1bec79c8afb243e3d5435a8aeb03022bc206ed22318e902e61ab8f7a8157177437d4099a0f6229204bc29720350246293854280fb16a461a407b8a62380c8254075a3a202a48ee8ed680c3148c29e903d1ce1017e0498ae880af05d446b4049897a4232022c5e7008a12442fc4045a27a0b341658045227a15dc19581ef09aa209464e8d58808b38fc86e40418082253c54c859d0426157454d404193c62a7c10682ff0082095415e82b7008a01243578af3153238642ca8af5153608dc2f2853915cd01261049129153101160208999140e2a72020ca9f041a00f6178803b856e0bfc12a82c9057a082457b86ae804f0bfc15983072481006e2c4859112dd0066543888709062ac200ac8a5154e048448340138d5a19440944011807202e478b8fa0800f0b2c00c8007004e36b400a8cc1002240ac28b81cf1dc100460138dad0036001c0088019002600ec25d84650bae39dc129403b802a330400d8dab000e36cc008917516c200ec0248d368027009c6d6840d00260e0c0138dad0036001c008801906620f3c75f401381ea004400c842b01562fdc318867b002a33042708013205634dc5b791c51a2500560138dad000e36cc008801909c2004c07a803d005e044c689807b002a36c4129862b0c62194c33d8f632142052c6da842b0a0602ac69b8b6f17ed005603d8b61007a009c6d6801b1b5600541fe85471b6d00f601e8d13008206ec69b801b1b56001c6d980110032138400980f5007618c433d8b6f17ee02240299227015604e41a58e528083006c6d58011003203d402b8db50a0a140c6d881b91dc62d84020804517ed015e01e8d13000e36cc00980f521423a74318810d0093006c6d580110032004c07a92b51f1236c45fb8513008b489c73280aa807b2aac0228db5000e36cc23880271b5a006c6d58019002603d469b851700922d8401e819c809301347f540458036001c0088019232a0f3c021c13900b20b2201dc03d0171009e00d80071b66004400c84e10026009c22584bb08ca045401d8cc108e6495c36f865306d63d8c3788db48077006401384bb0036001c2328115089636ac1908db3002640ac69b8b5100ad009e008802717ee014c0c1803b01ea00640038db300360dc4239821508563c0c1d040278076001c6d98019004e36c42158043198211cc10a403b81ea00440558bf7004e36c41b880071b660064270801300863304239803b1c82140c69b8045255e344a022cfe916dd010e0038db3003636ac008801322ea2d847c4862b0d623e046da9191038d00ee0038db3003636ac00c84e1002611cc7eb86b70dc2121a013c0071b66006c6d580110032138407a83f90372039c00a842316c21b2c3818f072376330200dc0071b660044009801b1b5a009c6d88f7117ee00ec6d7804316c204f40224043804e010a01dc007004e36c473d8b6106520f54921808f00223dc45fb801b1b5a016c6d980131f1218ac31886530cf61b8401d844b06da44a458681110226330468984731ec500ee0038db300220064270801324ae1214660846f022240ac6da919f00bd009e00d8dad0022004c07a80270d9618bc01d8daf00922fdc7c4810c80930f640554027803636b40138049000e0fe420f801909c201ec5b080ed08460f141d3913a80bf344c5b78d368093004475f403b800e36cc783813d2371009e2258dad000e36cc1fc801909c2004c09e84850dbe1ac41bc401b8036009c5b0401b803649546d8401b80762fdc00d871b0083004c7c486330d9a18c433d862d0c6e0384008801909c2108c1fd83fd07ee36d46db8daf233e023c36e8d131b3a2dbc3cb8d36807700440098f711b62009c5b080ed00761b2c3178ce31afe3c3c53c402780b603d4972401b864e001c6d980110032138400980f5021204440898cc11a26018404181b300362fdc0558f711b62009c0a581430cba1b3401d807d16c100ee0088f711b6203d4055801909c203b401d402787b236bc1fb838f16c203b401d86c70d4a0a1c0d4401b822233040898d130366020c0308027064e001c6d9801301ea006c1c7838b16c236c40708f89012e18ac0c086531a6e42846da81c50832151c06e8db7050e3f8a00dc1111982044c68981b30212001c6d9801909c2004c0a581431dfa3a7433c863116de34dc03a8f8916c1001e00c8007003601040248dab00b611841938f4f227612f42cd83f0809300640488db109f636d402480f51e0602646db8409003213ec6da850f1a6e06c4020804901ea3c0c5b0801b17ee00dc070808100be004c7a4882f109e18ac15986a51b3a0a1c15f40999f5229e2048c041000e03d47818b61002a0fdc0754041809203d47818b6100362fdc01b80e1000e004c1c8838d1e9236c46d5862f008216e46ce8fed1b6d012600d8bf7000e03d47818b61002609540248db101220e345bf83cd1b5502460488daf1d2e001a048c0491b62095407a80191e062d8400d8bf7006e138404c404981ea0064003840d07220ffc283401b81ea006400892270156) (ReplayFast.packedGroup 6 0x2fec75c85af0be22f7c5de8f3b1801016e7f7805b018e036c086405b82f2012c03e8baf0456028439f8b351ebe016c0c040a180fe05e41aa809b098a08ac04083d508162fe440287c7020e1d0c8828f9100b240c42e491e1225648342f28e51160d026e115807f010e020404290f117fe052415d824702ee0bd478e8117183630a473c80a080fb026c03e804b016e002c08783bf12163e442f39086821f288470140b78136412c1f780a78bca099204dc04b010201f4043808517fe052417a824d1836026c32081a717ce129405384d5184d029e0418087010202143078c290822309427487ab0f961fac3fe83150b1615aa04dc04b0102021c0a4808517fe0bd460d8177049a029a03ec04b010e0204042807d17fe052417a824d02ee306c04d80a78102021c0428bff1eb2136c61480a18c1e309a04dc04b029205e40bb80c9010e02040a48aab17ce053c26a8bc7184e26d40ae8f03161d01f6025807d0142026c09340a1882e313203ec081010a0efc3a7824d058e2fea025c04b014e01f43f59079032a133c3ee407da0f2026a025c07d0096181c0508179021e02da0cac0830f961ff41fa87ea821f043c14540b7814e020c05b87cb0ffa1fac2d284ab12961f7205bc0a70137026c05b407d814e0654137807d066e0efc1e080db066a48346ab409b810e020451f82970d821a4c8c7407d8136028403f817702f201f445f92c1209506560ca82ce824f021c04287ab0ffa41d437f873524f61e642f383ee816f021c3e787010f91012e0ca81991f720b3a008c17d0162002405b8083010e0214270861b097e0aa48058aad04da3ee4139804b1a3206540c88c651a820ab415f8dd90a3e059400881e116e219e41cc864f024e3752156c48f05de0b42025c8cb155a09cc30d900b097e1c8c041808514da0efc4e383c1055a036428a802f0322053c2478c99010602140258b390e9205843e08d1a855b12fc30d85192226123c95e426d8c36232c80584bf0e4609b42a4861b14da271c3e0851484db020404382ad155a09c45f9826d0476302a156c4bf055a068c0f481e7155a09c425f861b048e19a45fc8515091e0bbc16442ad91962ab4138861b201612fc53683bf138e0fbc0648515222617bc28082d08553186c55682b105522ab42c382c509160ab2162caad0b0e307415642bf897e186c0c8922d1cc21efa158c96904c90abe3a282b30e790ab604080850f3e1df43dc87b705fe0acc96a851a855334242cb8087010202143c387ad1006044483f90748547186479b4297810e02040428a3f20de41d2146c36303060d8c5da8a210bce0bc4107849e8513176422290b881470abc852408f898a165c8a583f30146023a083c1070866167c213427ba04a3bda13cd2a70065023e04783b884eb15fc134cfff0b05099e4808f5c84b33fbc04e4253972a371c1198dfe845308a406d91c6849f308c8728518844b3c547d58284840338cc71540678a7e290a012c025171e2dea012c02500cd07de66b815916f507b6178895f00d5073e6c682311b45071e15a8438838b4b0c75741c1891a0bba0ddc873030506e60dc8231047634d20dccd2d046a34aa0d9d23906c506c60bc854d0b2e0bdc6b0857e81cf039c0c88c20835f12ec6b68a94835321c40d7882f0352210c0d580ae83530b4c0d4886f0b5621b20d7c255057a213c17f8591057206a443781af1086179c178803d176a288472a820916e6115c18283111e4e095c34d886d04821a2c29582671542479c433817d095600da0d7c84f004e168c0d4886f10da0ab405741a9835220bc2d281af1086009c42741af90e221b416f80ae8357084c5da41a990da4a84057404585e201120cec8f5171a3e0c0bf4189880610ea0c1c2f1059906063038da7001d039e0df80e6804f17840134037806e09e20bfc9690abd05d61ab85288297130c833411185fe04420a1c52f0b8102ee68880ba827b177c277412986020622088c59120a1043e295856c821b2d3c6aa410985ae174c43f40af939204244c28307149e02bc522810d196e3b2c46c873708761be4515874d10d504360578a4509960852057c109149e2614183810d11b202bc5158a29096e332c2c380490e9502be0868109149e186c2458a4b0bca02bc2fb410d949e10ec5148a2b0212293c30d8985060e292c08689351f9612a4520410d930a0c1c2f085ab1cca293450e8a4124f60eb439891a50dce090490a90408213293c07c8a4f148a042417887d3007a0b2416589350572047c08688d90602370c34d866d1c6a05bc17c907922ee0c145268af71ff1043617882cb023e10ec51587730429042652284a7148103e61788c7081eb26cc1838a0481e71f647dd40618bca1654209806081e30d24885407786a210ac244835f044a489c774807681db397417f91850d3500ae07880ed00560b1c88c8b4d01e60bcc16c82f71d6a4a8452740f380560b1c8948a4e81e300ac17982c7223203b484d8b4c805700ac5db911901da29e2015d11901da29e407982c901e207f402c8b4f1a7e17a40158c7519fa148c52740f3826a03b452e84951bc6293c89e905481e344640768b0b05fa38bc555813501e2297424a900d1bc60ecc19640ed857a03b4078c2c90426293a076c2bd1eee3d145a782f301da03e407890d7149d03c615e826904da293c077c55d06c5)) (q (ReplayFast.packedGroup 6 0xb0c04f8b1a8017002c00683b7107d003600585950a4a0034025876106c600ec05c807a8077005c10b820f00560b2c7bd829905e5005e2ca855c8017002c006c01710be003402d82ff107d005e44a83b7107e012c024885f105214942cd84ad002e00ec440821d06ba01c4163915a809314942cd804900f7220444a80178952177415a885f05fe187c35786d304121fa2006c85f00b620fc15c801700920034440889500d7177425486ae802f217c02d883f0b3620a403588811ace005c070802a80d70ae42ee84b70d5e0824077405ba10a084c5c6802a809716442c4883f076e2292024c8a10a1206a2008d1890a3615a4313926c801b082445087611e160b3c015849300172234452887b112a026477c80f28013162437d40038bd22a841f680328003000c00087a300b61eb4201879e8003000c3a2800900021dec1818083010212dc090818d0cde1b4c87e87a68007000c00080090602020c040873d03aa002c3bc91ed0d3619b40c584ad0f05002e004800100061cf40ea830100b6020c04082f100161e1457e8e230efe11ec3c084b7024210fc2288ec30315002e00080030e7a002482186730dfa3b643c0400380120c040418081010a0acc00182a304c617fc0c586710d423cda001c003001207543a082b301020214183859101d9000e00483010002016c0018083010202142f382b702220af4346869f06320c141788d1d238a0baa004c0030ece00043b18081010a0acc0048765060e002c2ff80ec80130034001876700021d8c15980090ed2177402d80870102021417882bd002230146ef8dcb041a15d4846400d80061d9c00487690bba00043b184a50021002e001876700021d8c00487690bba0042004c00300121dbc3b380010ec60acc17f8081010a0444346869f24c61cea004c0030ece00043b182b300b60204042861b0976122c76a8765060e447c07640018012020c04380010fd6002c335869320ca1f72005c009000200343f584ad0f560c040418081031607543a9400180161fb4000805b0c3600340418087010201243d383010f3a12ec3eb84410dca07543ab4049810612b42e78013860a412a000c00d0106021c04280130e0a1bb402480010fda12b483287a7060216242b54001801a016c30d80130e0a1bb402486c50e0e19cc37f804b0f52000458187c88097003400987050dda0124371807f0106021c256904120ca12842e5804b02ea0852025c7a30602162438f40498106021c3f890650fc9004e0438085001641d4401400d8006021c04280130dd61bfc00690750ee9003600986ed001a0122009c00300261db2024c0030eca1664004876f0ece016c39b9081049a168c024807a8027020c04390650ed5002600180090ece1db40258765001b016c00181ab0ee1002600483010f5a002e9508264801312cc0418087010200243d490370dde19cc0c581d70e89002602d8083010e410c0ed866b0ce21a4c3509037001206ac3f6400980160c6a000c589001a00240008083010e020418084b907a6146c0c6818b03aa004c1a0405b80061ddc3da808301021fcc256830100b6000c3bb84ad0106021c33586930942110c3f3405b831607543af40038006021c041806b0d121a4c02d87f280d7000c035878b00fa1ed2035c0030fe601ac37586ff011e204453a8806811f021c042907480d7000c041808700b741943f3401185fe0204042805a80070044001405b8b22263a025c3070106021c81b8f29220d002e18387948007020404280030bce288417884570622002c17e80b317f5002e2f382f108ae020c04382f500b63492001c04b013a01fc005817901420b2c167808f000617942f685ef00d62ebc04d832f19462fd48b9804f1f4d026e17b8d571c0629546798fab1ccd023e261843b03821e946ad805d068e153417b8d571c06028a001c0a1059e002c0bc81771fb6026c025809d00fe021c0408003014e064475c900f03e6190490e8d57020a09445f4808f12162f1c6058b0f02b20cb2053c2cf02f23f6c03f80a701621c742a680b705ee3fcc52a80ac816f09447668be91ef502c60438081010a2f1c5f38bff02ae0bd43a083071835029e167817900fe44ac053915d1216036c6ab857b1d89029e0bc912b161a1c7476687930362380c48540038142002c0bc8fdb0096027403f80810006064438e86e9014e44ac22440a78102000c78a8087010a30f46328c4f164247d40ae8eef055e31aa050c00b02ee026c025809d023e04d47c780b3010e020404284d50142029c0ee8bdf17da2f9c17a857917c6183c5f740a78e820c1c05840a18f0a1e643ee87eb099e1f32005cfdb0096027403f82f91ee60bf484a8e031f362954128800b067a3cac05380a081630f441ef87408143020c043912b19422cec6858dd71a51002e608800b0c16182438e912e81371ea404d878f0f56021c3a280e30f4d026e3d5808705e21ea416586f70e8a047c3d18483093501f604080850221016e2f3807f01060204510812b05e22ed45e7912b161a3b32025c04b00fa026c0508ef100b502860418081010a031406c8177179a199c5d382f880b7012c03e809b098a08ac0418081010a016c5e68bdb0cce069412682471a4637845ee866501420c4c3078bd08143483432085c880b701f45d7804b02fa02c40048081010a016c17a91051806) (ReplayFast.packedGroup 6 0x20c0a58c9d0f9a2592047c0b9034a045c041818903520c1c2f0820d254206ac047896283570c1c10687cd20b22a120d4c03d0172069408b89a92542244c2c88997041a1774498884a822f25a408b41a5807a26b45658083034a23244b341a581722b2c04187cd140e2b442ca8aad0c4100f604180b9144204ac178806b176a179c38780050572020c44880b91442047c03586f7007a0bc42f3895f0bf23274561820d08f62aa48e581dd0f1106662ca853c829704d4246814b088e0f92047c4e1106e255c4ea808f090210f205ccacf0fea020c05c81958426384a05cc96b01722b542d2819514021ec415b92410bbe2aba0cac30501722b542d2896b032a202c5398a010f6226bc15b82f7048205d454b86f30bba15a48c483c90ac902e605785950106065453987f5033209441b1910b017242ac5d58a970de60c1417a8aaf052a12fc564842108fa128a0ccc5250b2a3f34659827501e24b0417b4195959e06541a980ae832b2b3c0ca852306c506569668ace8143168c050418da47202ba0c0c2f1059a047617886c3091a349a041c11d015e020c0c088f7031a27ec15c8acb12d21b0c0428d7108f6224464e91ca831b26ac04289fb1d2a2aa208ecacf0107020c6588083042604745c680ae823b02bc0418213032a04740c641958b12163c8948a70831b239c54b819501d90476041818d0302177437d861f0d361b4c877859d20ae42146818bab023e0cec089845505f2455408e4083830202bc041896b11f601242c882b510722a5c2ee861f0da60d8c91c8a7317460824937833b0e2640a2041c0af0302100c041905d247207d4925820d03321774549419981221bec3988ac51ad22b42041c0af08060604041891f118a03b44f6869710a9020e04180af080606340c081a51282238452c85911fbe06620d2c083015e100c0c0858f034a239c2ee920f11760b7c47c41a58b1e100c0ca803b0d46066620181950bba2474907831f03b6212c1788c71111d065601e8a83132e3a540208969152506366878a590972239a0c5c75915d101de03b83ae8303060447b8181060227ea0c0c181254223e418089fc8303060418183011249060645782ff118900b6016825123c6192a0bac04900d505762d28ade822305e452a8e03174e0a6a057c175015e019c30d81110c1a12ec10a81a9030201ac4e588db130e05745164181815e0444556806682eb02bc08b806682bb075487e869d23d902be03580ae8287190474740af80ce050c2f28111176e02bc67b910a82931a6c6e14143815e291c10a84cb00ce261c4e582ef0f9a44f449b4111822202ba09dc2ef00cd0446088806b176e182c30380670b2a389c4e689891272009c2d191b314a10446035860b0c0e019c0578e270222272c4c38a07126d0446303811080cf01ac4e7806705fe24ec3648213015d019e4e7806b13160ae40339156824f0d441f54091824e2adc2ce87e304260d8c09d8e2101220bbc729413b9512177444489f3156e049c1b181ab134a0c1c109813b14d2232489488f10d7e2af209dcab7024e084c1b1913d171a0bba093cab706c625744f988890b22049c559821508062a2410684f4824f16444f982ff024e1a8c10a8403033a2a2401d8a68824f27cc192828d13490466252820d211a425a076c9e513d603b417889e701da00144e040ed81da270208bc61b02230bbc202410f8a4615142ab40ed93ca27ac07685a30b4a27a44f381078a4a32cc91491b081db27ac4f289df01da186c02086071f861cd431389e70aba48e44e8858f08421714109826a81db27ac076896913cd03b607689eb13ca277c106804109963f0c39b86f9020e11ec3ff84f110a227440eb8d09118103b64f580ed020f10944f340ed93d627942d289e900c2279a03ec07d16d102461a7809081c748e4035407f80fe020205ac59b1ecd000600080b481c3000481c40b780020dca059c0010d49001629180b31ef623fc2f486d9000a0b8c89c855707023d6a002c52301660b242f488ff1ef61b647559259061e0c445a782ed043e0b2c02c813b0526001404e40b3816e0d6c2f4852302860b2429d80b319cd02de2f482c919ca0d245a792590a460e347468b0d02322a842a9800a81672a8416540b18996177c253849d242210f2056c12b0e1d01ae03582f1016501ae05880ad015e084c0e38209139e294c49d85e905fe4184518806b148502c605680af0426083c10b8b4f035222a405882f114a624ec46f92590b22298c05b8214816302b4057821311520af40e3820903522bdc10a80b10166294c49d88df1c6e148c2c88a23195602de34b8a30816702bc16f8872816302bc4e782df139502b61678bb50055029e2f4906d19d21552011cb590045028e8c582c881434acc1b1409f9c063e6a04dca5500ad026616481c505ed023e492872712c5021e12c8bd4810b2b2c4b48ac281070ad415c892481030914531407f8416087c125913080fb08fc6d2407b846e368a038c237197d012e2a59048808b09c48b9403d93c2012c1068045007a2532025c61b091e3b52024cb4f06ae01c4097804b088a0122038c3571c421424216805b9492135413381ef20aa0af46a7404b86ae43b42848e2100960b1c13381ef20aa286a025d0a706c50126586878c807717747e8400b80162282006d04b049a3e8c7e7874f0542)))) (q (q (q (ReplayFast.packedGroup 6 0x25820c6c03d031201ac1e280f3097e065414a818d05f906560c48195060a12ac0b781998b9e25820cac06b05f20bdc0bc818d865e004a079c61d03122ebc0c69009005625c44a484b1032a168c34280f312c106560c48baf0d0a063401e9009005611040c4809d032a0eac8398012832b25c48fb8a26831b062404e85950025051e2ef86572422125a015c36300ce051c25f8189169e00ac00980f10aba0e1c58641478312255401e809d008214ac26482b5031a3f1407682e5057a455c530899f08420fb42f485db167e051c6ff418d83120274295803d008213241068955169e15f42c185a304823f1415a8591031a171c2a786110e621a2c22f825e831b0ad42c88e69154608245e241899192004a0c0c3591fb23c7a0a4c1350549042624084cb060e0422096c48d015d04a61838078824f2b844af85e7136d04762f48adc8223047403540f7891206ba024c403009103ce23e857081bb0eb426780f2802312d400840bf8d2e002a05dd047016220e205cc39f015d02d665e8090816300b40574015815e00540248012815730e438540a9923a002a015d2390025005601e8015245e284c00a897905fe2a9c25485dd0e3e1a4c0158ac0802b005481780a5a5420d8a00acaa70952177450980a5120e305c3028673002a0c147a681d5001500564838a1305f205bc0058015025100ae267802b23a902964098195002502863498e59113e3b2a049cd090025022615c890880ff176c64f8e6d051501de7918f15050901761a48525259616541078b0d067a09d408890aa80570c148df8b088027283401e805d01422aec015801318c641e2015ce5b157601fc0158903097e017432c8719014200f44048ae30b661694398894b0dce05bc84c8279017e293a02ec07f012625d401e82cf04120284044854f1576396c3e689bb00d600b4216807700ba12ba050c03d095612a453e8aa3005a019a049c97505fe00ac481803d023e04d40058aa3095211047c58d8708fe2aea044c2ff1f161f82015c17d0056396c044858700160754180902f1b86093400986990142185a044c00b011205f440480930056091403382011f61024e00581d506022a8c6348148811300f456c81d715761204058402b80560b3c10482cb12ea0ad42c88903060600f483484ad0482024c734854f005a01ac07b402b92ea16444818303001600ac7178241012600b40448aa2812725d415a859112060c0c53e8759012606d415e8ae881131a5c55d407f80fe2b6455d84cb1e421ce439b86a30df222840ee84811d9101fe18282f902de00f456c88a103ba127455d407794fa12ac50685df099e173c30a816f0e621ce437386a3213241e472e897480db168c102405f80da01aa02dc3a1015d00be4f8805b00be27dc6fa802f013a045c048402f80be37d44fb89f1031203b44fb805f1bea214c2ca8aad13de120c01789d300be37d44fb8595155a27bc2108525057a0aac26a888b1c0237fc03f8397033100be01789f080bf27c44fb807713ee017c4fa85a50b1203b401789d30a36189c04892a1022e0aac93e89ee80bf00bc02f407f85de0af41558de480bf01fc38689d30112230c894821323e6029449182bd0556017a052c209042642ec491408993ee163c2ca8aad031227bc0768421007644a434882090426248c1558cb506ea171203fc9f713a6163c2ca807f11862ab40c480ed041a02aa03fc9f70b1e45340768077880602ba03ac9690121016e9508090805f0634048402d805e12341a8868f026a445422285d7248e00b202ac37d074500be02a802f182901561a8805509120ebc03b834b0b3e00b202ac4d5005e2924179826703de3562016c137098243cc63a802d1c6601d2017c08900fe01540c0802f0856022402a805a80ff0d442608c47017635d403f4089805e10ac37b861d175d01fe1a8929280ab00bc215805500db388424686c30305015630e8d16805f00bc2cf901f1e2a0d442608055034a289202ac02f0b3e407c0528f1509820d448798f97185a015423283a100fe3a8a02ac12f08b6224a017c02f0352130404480b500da0f0c06480b900aa142405440b98b36311c1a884c109261ef409681bc8113071c0d4835103b600bc05c835109820fa40938607035603742608089043e0782044c089078e3bfa0f0c5d90bd2155a06ec351011203748ad41ab83562b82017c1ab02ea328c222801f005e00c40e38351208a0e8c49982c905c233d20edcea30745071e0d581a9038e0d4478a83eb0982172475180b5014e2b820e3c0c9038b3a1c7d581c1809a0b3a0d5c1a906a21a3c88a84450356013478a8e8723ba0faa05cc1a901720d4426081c108d60b3c3238c9a838306a41a881c107520e8c22d8ea3024e02240298547112616b20e0c04d101a3a1a0d4c597203e3c540d481ab86a212341d441a986a2165c80f8f1503523b7c40e81a5834a0e8a0d4c3510b2e407c78a81a908b60ea20d4c4c1075e18747b041a586a213041c88df881731a0c03b408f860e009c7278256810b179c2fa408380a2354a01ec0af0172020c201803d13da03b404289f9011e081442a408f817200f42d185a513fa27fc91c909f2379021601e80b912d227f2041c9fb007b02e401e81a5011e26ac0578969010a020c5488aa923ca327423e887f1121020e05c81a5015e25a401e808f1356) (ReplayFast.packedGroup 6 0x214303805f03f600145108ec11c8e016411081df0016179c0298139127a0ed4019894500060dfc19c83a300fe3c72029c001000e017c51081df022604ac08a881d000e02ec03581ef000a45dc4128053047e2d1202fc001000e179c17682e9039a3222005c001000e01ac2e6805f080604440c140078592002c8c5800714aa026c03440078016010c05180a7000d002e049800101ae031c02180bb0016179480785f50106181c0538007053e376c196823f044a2e02053c21b046208d40b48d8f1efe376a005c0430176002c70680d7201e020c04cc89909960242009c4cf0025024e06392ad05923eac1508a788107010c0418092808b024426589b28087000418280bb0086179c03582e905d6011404c86c3043e088424680852246181c3048a21176a03ec02c902b201a04ac9688d3d127a068c06c83ed06fe029c76690d48133000402183050bce0bac0008183008b000403585e7000a100c1648a21015a03ea021c001060a02ec17c82f705920b2c5a780af022648a40fe80590066038c7ed848d0086065c0798099008a18342f5833317d244ac6ee80da81e702bc5a78bab0149038e00082c90596016418282f703fa0be408980af169e038c5d58be520b617ea071c001060a0be44008e8d05ee026491480db936e001c11a8ccc817f0004057848f0152186c0db851e817702bc7418000815303e400040a59ef619da047c18f03dd019e3048607001e497c04e8cf91d9a06c40cc405b8422418a029c0011a860bc452a8bb7009b06e47d58b5c802f00447ce85d108cd0056240847f008100460008609098212ec261803d0be6175c2f284d503de004400a801719e63af439988250122133c6a785bb1af5005600086090be6175c26180110976179400a80af074e399c06d80c908360b041a681ef1aa1005600086090be6175c2fd84c3002212ec0f785e5057a04ec6478e8725fe0d346a8401389922212008c01508c6421400084bb002600542608609009a0044212805300b6019c0a980d9089e399a033c05f0001016e000805f06cd014e0008609084a12ec0f7846304ee39ec7438ea725fe20946a84011897607bc2318eb7002209da026c609113a007e2128000802b119430583cf1dba11a47758015156a007c83e802b858e0a12013c1ef069a2d0200fc0010c1217ea00bc001080610ca00ac00108ca18242fd8015058e11a200ac4650c1611a405780770751004e000801f18f2182c30480af084a0d64234804d00b2014c6218283053a3ff47bb838900b5004600084c1246a017c0a840018002004c02480668017035c763400988fe1d1c505400186c6000400580bb001203b44768301014a25540098595057a0ae4079852b002e0824357808f133e01ac91c8f3503150026000800b0176177400488cd057202946f988b30d5e082400a83628013002c07980090021005600b8012802302946f980bf005d00260798c69015100060008011031a2772000c0150b4a029401385dd002a002c05d8df300121cc400880af0026000447988e51f8648e40fa8ada8003002c05d80270bba00540528df300121c3439880f3002641542e280af0d3600440d987d114d63f0c7938dc3061207640004027802200540768a610b4a02944aa80270026267c07183628023005400880ed0b4a02944aa82b7001623b41e28f35017603cc15e80270026267c0c58565023a00aa054c69b057202a2008c14d0016177400a80bb014a37cc004873100220dbc2ef8fcb12c100460a6801501e6002c2d280bb0bba02946f980090e62420428d86ff060a0bdc82a82411d6a0d8c2b380110a42246c2f48458829b0054079800b0b4a177405d80a51be600bc2ef872d060a0bdc12085a50bba004c1b192a112564154008411d8b4a0bfc30285650d46069420f8f370412074c08e83628003177c30884d100023daa079c0a506c641542c8892b1c72162400a80130bfe161c300923900d6246c18392371e4e168c34d902d0dce0eac01e91d712c103be0f492ce8157133c04840a5814a004a005c00b015d024e6a98b811866058c0a68c7280ab38f432d803280571084020400b8026002c2ca8189169e02ac82a82bd0056012494380930c16015417c8295054e0b745f280311d89015602a801300922d3c943817917ca002c055859506c649642f480a70666112202ac1790026002c2ca80ab03122d3c82a82bd005649e4943809d019210a47438b4d0a76015458640ab802606240058595057a1b245db8beb018e0bcc034cfab14f100ae00280aa8017002c271800b00261b241078b4f067a06a4033400b81de0bf412082f9060a05d40158189007a03cc0be81ab0c020bfc82a800b088212a40178a5b099e177c2e7885d0c2a422c39886630d161b4437386ab21be01a46b791d702460c8c19f8209079609820d5c0ef05f20c1401e8175005612a42ee80f31f9616448ea89f681df004c077806b035303c41b140ef82f22d3c0098b0d01dd05d62618b4f00264a1c68f905302ea04d41a7820f1c35069615b86a30d2206920bbc0c503ce05dc88741a58fde1c220ccc03304a209a477640938c0e024a0cacf2509bd03ce0c480f31292063600983632472019a079c18d078a03cc25f8189032a42547b980c5221906560c4892b031a246c183816f007a12ac0cc418d8312063400a803d01ba)) (q (ReplayFast.packedGroup 6 0x234000410382fe000207fc25d000103ee78d800081f32dac00040f79d620002073d22d000103964af800081c72ab400040e192d2000206fc5850001036e76d800081af123c00040d38be6000205dc61b000102de2f78000815b17b400040a78bce0002051c5e50001027e2468000813717c4000409589160002003c0870006001c163803f0145001e11f8087000e000c163823d1b19001e000806f010e002c8c192291e5a3b942f280310a5e080c951809507521234003409588ba31846e687c30579024e1638002810f021c003407580ea0002043c001015e100c01e875509aa324426784c91561021602188b88107010c40f407b8f26096201cc793010d001e01c807b000e020c00182c709c2028417c8b4d011e1ca47bb90b280d7000c79182c700d5020e0018f23058e0284035c03f039e08d46c14007807201ec17b82cf000e020c039800b1fb60284042902500d50216050800b00f202140178307109102160a3803c810702bc03d82f7059e001c23d807301421384041806b09ce094a041ca5f216501ae27080830c823a3c01e84c904a5001e16780a100f63e0c7bf80071a7608d46a5400780020b3c7d580c9018e3dfc050800b1fb602bc2708003010a01ac05385ef072a42cc62980070c8a3922035cfab01923dfc7c180a100163f6c270847b09ce42cc6ae8dc71bfe01ac67d408581520774053848301d901ee270800b14aa40540508003012601ec163809b1f56020c3d0808503a2072412984c909963d0c59e82371a2902160498003058e002c0508a551f56026c3d0810b09c2405404181ad1fb609ec1898287010a094c26584cd01c202dc0748b78810b002c04f40839a761e445a3407b8016028452a8305059e3c0c04a8b4d0e52074484340398072021403d8083059d02860058bb680f70214005807b1dce077c7728b87047e37b203dc085001601ec7d58f7f14aa36e411a8dec80f7002c02b80010006002c7ed82c7010a02bc2b9848f041a01040508d57201e09ec42b82b900f62de2050c001000615cc03c80930016380c52a848f1fb60b1c5d3827b110a213421f80ad067640f45c281550d9e11d4050803c815b07f403c82f5112e02668428f7b054d021600080af0016000c1828085058e02647ed82f705f207f405385ef0be2123c11380a904f607bc32081bf1d72039c5d7803d02f203cc8449083074633fc28584cf01a62992054c001091e000c2f78f83072a3eac7bf80c701923a840038cfb1ae6055c64840a79b8a08dc11a8b931efe37f204cc00b1c310216182800b1c2e0b3c01f8d83046a08dc6c68f2316ad00fe118823d04762d9c79181ce8073002c001808500720b1c01f8083060a089c5db82f9017e140477181031699020e00182c7010602645c38d951e46096a04cc08300060b1c0058a55176e3c0c5b3823116ad020e00182c70016020c52a8bb70132028e11b8d82813308e41178fdd1b45025600182c71dc6011c5c38083847a3652023c00b14aa05c201fc003058e047c0b0815f007e020c6978b4701fe08ec6a5403f80060b1c0058ee316ae2edc0b88b6702061d4201cc085015e11ec00582cf007e0254023803900af01cc46b4039847e3e5404a8d4b18da06b408580391e9218ac31686310ca6193433d8141169204940c381e4808f0b3c0058bb7008e3eac02b8b67046a2de2035c00b05aa0c5c4204047859e002c0638d57008e01cc0354047801629540648bb7008e36e204ac15b02be3142035c235001629540648ded008f01fc113403f859e002c5db8f83008e2c8c5b3815b021600fc0818a5516f22e1c16a82b9108100fe7c1800b1ee6039c588803f037e015c0f58b7902fa0394092864f0c720ad404a40478002002c7b980e7037e0b3c5db847b02c239cc023805703d607cc81984bf0c363d2428a862b0c62194c370848708e60654035841901323702023c00102c2032406f810314aa3d24315862d0c62194c32686e1090e11cc04c8db918be3704113810b008e25a47d68dbe813308cc6f68b3718d9021600580a3010a2edc1678fdb198a3e0c59982330132040c66a40a38146021600182c700162d3c5db8f9d198a32ec042822d045e031c06280c919aa4c1459940a38126002c0518f15059e3f6c7bf8cad19d630fc5e48cd502ca061418b822720462062051c0930016028c599880105f1028e049800b176e0bdc1678fdb198a08cc0398cd48133002c5db82cf1fb6331402b915e8127002c52a8bb71fb6331404282cf00ae3eac66a82331665021600182c71e0632ec1178b3281072d1c7818c5080ff065428b406b9c06137a034c12d0001017e00180a91af20b1c5db820680a7000430d848d0022100c0168b4f0c1a03dc2d08e2b041609242c0805280b31d54000405391ae09f2021c0ed0086002c02980411d2a0104265820d01da0c0442380150572472a029c0010016014c001813b12d22672029c001000604ec4b4887d008603b418081d50c520116267803c808703b41808a87001600044ca80ed05721b6c91b8a8b0b46041c048400b80020bc4001400798a6156404c8045012204fc66a8235198900165018ab10572437c2ef86cf0daa3964351861306de24742d18ad7189a23f2001c2c90002001c0dd800100be077c00385e70086288400182eb1702403411f8f451bb5000e000800700d6) (ReplayFast.packedGroup 6 0x251a014c2bd001600e40248037062a00a4083803e8093000c17f8301106a229c45682b9116211fc05b813f01ae335a01bc2ff006e02ec08384bf0c1a165401f8307007a244448680dd123100fe05d84bf0c1a01d430181770272425201bc037013900e627081dd006e027400182ff060220d445386b9115900de7bd912920ba024c02e81ef05723122019c43f08fe361a016cb4f014a3c4c8554029814a409c04e835300b900766338c4b04763e0c62b401799ae08d466340118106000e001801101b602ba008c0af002200dc07b8059002e037c02f40178022007400b80370292014c008c0af0052027c008803708ce11941a3802d009200cc001860d169e31d47f785a08067027c008803708ce000c069809308ca0d1c06f80a1040e31d2014c029013e004401b800301a6029c0478464805302bc01b8003013e0044069846518f2119c0538347005200cc7334029806e027c0088465068e000c06980a708ce31e40148033819e036470180391602027c00180d3014e380c17c40298052027c00180d3014e00b42279094805300dc04f801108ca0d1c00180d3014e119c63c802d0092007404581130066113c21b802902f629540434029886e29543dd401d80d200742618028803b00dc01f8055003a119202ac09503dd00fe25d81ee806f000c2eb806901a500a600180af006e11942eb80d2803b00dc0574017800612ec04a851e800702bc304809b0006005c23683a5017204dc7df4017813602ec057802d000600fc0568359068e00a400b812f08ba00742ed403fa17e3a8452b401d8a5e24f474d80c1086e295a00bc00b003a00a4057809b026a00dc00b8003009202ec01f4029815e0d1c1ac801d013600dc00580170006012430480bb08ce13542ec8447059e08643fc802900ce00fe15e8133011a04ec05a401d815e1824303809b1c8e00741ac803f1c52311201fc0af068e0d6408e802d015a181c049812f08ba015200ec003015e1824303809b08da0e94049807680070334057809b003a00fc0058f770192000c02480bb0c82047404040cd815e182404d801d007e1034649800b1eee032400180bb0c823a1c1d480fd08ce032e0498b4c803b02bc024800b0176006c1c0801d0182032c06690e921b22f64040c82500990076057801b0092182405d80ad0136020464380fb003a176c07e87a508da024c05082bd003620940dc40fd817600f426a800b0136005c15e80af00920e3c22e82cf04ee3e140098cfe81f702bc02486090136060454a4081815e0dfc016800b0c1202b4303809b023a321c07d8081190903ee00e820b04fe48a4125845881e302842d185a5136e26e4295811081cb07744d8408f94aa07e201bc08f005a0d641a38357003603c4072864104860c340f78a7b006e070c01c40378022119c01e8641201e00b4223801b029e48745c580370156190475c801108ce111c0a78e8f003602441a2815d051204ca01bc03d0c823a3c0f7817d09e6006c01b80ab0a1900de0098b991c9230c401b8e4281cb023c00884670bae039201bc3c9006d03c61a3801b07120164320408f868e006c0478389070a3fec07d8640811f3b8c04740038452000a05ec10b000502de6458002816302dc00140ad815a000a04dc09b0005014e0058052811f02bc01683470092449c016808f014e04140b8408f81ca13ca021c0431155023605e8345028a1a5200dc00103de006c0c9800b02360be200dc00b0035022605191588037028400d800103de403c044808c80e31e840ac823f00e10236001809b014602746ab860d0a5615bc2ab40898002190480781ef0146002c5a78bb70bc61c647b9828f02f24312015c01310c1006e001801b0146034c05d860703de14d4044819b00550226005801b0146034c05d81ef0bc6002c05180d30176403c00d8e29044607bc968811b0c8216c42ac8719066600e200dc01b0146034c05d81ef026a028c06980bb003607bc30480b10119009605d81ef0c12049200dc08901da028c06980af017607bc96880250036403c312800b0146034c05d811b0c8207bc42c8483011d022605180d3015e02ec0f792d1004a403c312800b023608340e980890572254417f899b060e164457c8f4c8113028c06980af017607bc96880250036002c10681d30112403c31282ff023619040f7808f090620ea047cbb7021a03f403e40898146034c05d92d1004a023c07885dd24623d34183808881e3373c24185be811f177407f40258006182430380a30aba148c2c680f1161a0b1c0738b1e8037028c06980bb201e1894005811b0c8207bc10681d300821774012808f028204a405180d3017642c427585a31952043c00d4129a4e648dc2db920e811f0bfc5db810d122a03f409440258146034c05d800b201e18940f7811b0c82215c49382b5176e043417c80fd1fb6023c0124141922a03fe2c88874811b03fc23392810322023209dc02f018647e4477413982de04b62e7803c824b3e7c0d0411b94aa4052073c11b0bb501ee0519138806300c4014801d00f5021e7f7811504b2168421780e680d7010c4754007800e02ba01fc01107123eb42228464800f0284003808700060b1c035803e822f205c1838818807f00fc5ab4001822e000208ec14b0001045620e8000822346c4000410b83da0002030c0610001041e0ce8000811b))) (q (q (ReplayFast.packedGroup 6 0x2bc842801905fa32cc0b78025020e083404e812d018500961679085041200340028a6708a600940149023014900a6001832d0022389440a85330bba1aba012c00302de14ec08a803d104204642e74019859e083c84280af05ea3aa40128098802b0b3c057800b00f20bdc7d5804f018e032400a92ff003242145f5804b004b4174839834907750066002889c802b0004002803d09aa004c6f882351b790036854801b001602bc7b981bf001a07bc0f58c2101ae10c4733400d801600147b981bf007a005406481e914aa135c03c800d044d00560058005169a3dcc01e81bf02de02bc104801b03e6038c081801500f20bdc1208271065a216c00bc003060e211c422882b0bba0bfc735401580360c14002800310fa01d425485ce8013216c002c005023e002c00481f101420b6c00e803b1259002600c8005002a0484005811f015e02841678fdb0046009445a8009118e07bc4968fab018a032408084dd005e132c32482048013035c0178009027e005a012c005023e0b3c01e8023015e02840058fdb004a0bdc17c817903fa03cc0148fab0192013c9588f5902023e0c00c800900620a442e180a88053006401782f902de001408f82cf0046002c7ed80a1125a074c00d849d140900760058a5500510066002811f057200dc00c82cf00163e0c0578fdb0066007406b81ee80673e0c08f80330036002c0578fdb007a0094038814301562df201dc033001602bc52a811b1f1a0b3c7ed80248067006c005917f059d006615c8019006300dc00280150246002c08f80af01420b3c7ed8025125a3c547d5804f22ba067c06380c90202295426a81791aae00cc018903501e608649588255101a0efc6a88157197e2efc66a8cd300c6025a00cc2b9006e001400a81210016047c16780af01423f6c4968fab02022954019803b1a6a329c6a8801905aa203497f8061117900ee01b800b000a055c0ee8165002e035c1ca80f500f6209201bc005023e008c167403380a21472012c0d7086a3c547c190228047002c02b4015800603b415c8003000a047c00a90850016266c001802301da01040ee8307063a1a6472c91070079008e0018015000a047c00080bd0162008c167806b023e038c25f80ef03963eac00e40158006001408f82bd04d602bc00a800101ae008c00e8f15004a42a48114025800601aa011c0030176002c12784bf00d5007608f8022802b000c13582bd01da002c002811f0082077400a80b1059e006400e8c23004707dc0b38b8e803b002c002811f1fb609da00cc3671f0635340ad8ca6802b000c00c80ed0082077415e826b015e002c002811f002a3c5476980d306ce0e741cd839521522f846a58d471a92135465e80d08033000c076804103ba083413582bd008607bc57785911261005600180ed0082077413582bd0016001408f801508f6059c5c780d3004a2d0a00ac00304d60af4020800b000a047c0508fdb1c9a07dc3209089007a00362648cfe8013000c076847f005d0016011800b014200142cc824d001a235c1408038800b000c057800500120be40b7801d002a035c1068091129600f200ac0030066008c01b8e8702020324744800500120bdc12391791e2a18d42d6807f0522005400c403784220702019c0a10072007400482f7000a02840398f32803b008c00482f7048e002c05080050b4a283c4de8307003a00e47fe85b9000d00261828037001607c40508038800b000c01180af01c24a8400585ab041a00240208a0313620c1c0024009806600ec004802e807700cc0ee82b90ee6268c55c8307176249ea019c003006603b2004c20501e2002401e403981961e8201bc0a10016007452a81c480533eac167401d80460bdc028824722f20074771851c804700a4057800b057a00dc06b80e10072049c03a813f004611fc6378f9d19ad008e15e8023016e30da011c00301da038409380d7057a002c7ce803b00463c0c21880be8077011c1838cce807300a40994037805200dc00180ed140604f40174037801600a401b85dd026600e448b896d0212256a01cc003041a164417f920f01ca48c201bc003001600a40208033933604245434029815e000c014802f01da11fc21f82bd0016177c0198909027e00dc86f86cf0daa1b5c32f847702da132c03780a1124e035c03e4033800600a401780ed001600cc050897f01460384291855700da25f2019c0030b2200bc2ef80ed08fe10fc09f80370066437c18186cf0daa396436b865f08ee11e40b5816d09961344269806501d2078c33a80b30616169c3094037800603b410684b5020e00044ed40298006002c01480370b220adc01c803b12e648dc03a80910b460834051810f241e1774545403b8006265401d820d096a041c4c6403b800626542ee8591126201d44d04039800600dc15b85910052002c01c803f060a01140198085005a138401d4045800608340838003041a0004270803b096a264a01fc5df06321a6472c80450c2900ee00180410002267201cc2b7008a455a01bc2b90052002c01b8911246e02442d180a10a46044201bc00300520af40058037060e243c21f847f0072024c8948b8d245603ac48640398006243c23f8c6f027a035c48a403780160af401485df016e028418c92410d46169401b8093042e319c52a8e8700e22c7201bc00322522e3491589530076) (ReplayFast.packedGroup 4 0x2431a832d0ac6164a004c005113a001c0058003000a047c01c8f0314aa040406480c71dc6285407c80891d420e5444b8d5f1065001e001811f000a00e47818101000e024c77181b9001603240638f2b142a425405f8b0109ae089c81384e909da07fc1ca80891139000e002800b001a02bc1678009060a0be417b80031d9a003c01e8179151a004400a824708a63eac0648101032a005c0008089044e004c4128395071e31546bb401780120014001889c801f0b3c004830505ee000c766800d000a003c44e85d5017a17641678b4f0a5a14ac02d8f6d013a114c00a400f859e002418282f700063b34057800d000a005c01e9023001e1354009889d19fe028c2ad8395003d005e1678009060a0bdc0018ecd001a001400a84531f56013c06492b11eb2044444e40158016045a001c003059e0c1417b81fd04820be41048b4f015e0034002800b210a0cb400a85d50b1a20c400b832f17562fac29e80c70c163eac53381a708a600442998dfb103220542ee87e0802f000c01e8179002e00442998dfb207e20b200ac0af05f205bc17b8005017a00b40088dfb002a00f407380130a4a20f40b94015815e07f419785368013005400480010016380c859801d000a26d467f4009800a2274001800b002a380c7d78009001a001452a804d003a)) (q (ReplayFast.packedGroup 2 0x6001800900023dfc16740018006001c002889d0006000400581f11e8a3ddc00284dd005600f2004c003000e43647a28f77000a024c791889d0146006c0008b4109ba225c4128729026204ac0108d04800f0af4842821325464a7c4648f230baa02f40134003800a002c001811f00723c547818a55000e) (ReplayFast.packedGroup 1 0xa1000a002c0018f771e8a07c415e800105ee008c94b80d5053a00d416780771ffa02fc1138ea10e51))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28044 : (runProg 6 (evenMask 217) (s28044,get4 s28044 0) p28044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h76 h84 h90 h93 h94 h96 h107 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4675 u50 50) u51 51),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5630 u60 60) u96 96) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z6978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3192 62),Z7727,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4866 u60 60) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5748 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2249,Z7146,Z2249,Z2249⟩,Z3503⟩,⟨⟨(R u71 Z367 71),(R Z5040 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1516 62),Z6713,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2488,Z7291,Z2488,Z2488⟩,Z3803⟩,⟨⟨Z654,(R Z5439 u96 96),Z654,Z654⟩,⟨Z1797,(R Z6839 u28 28),Z1797,Z1797⟩,⟨(R Z2769 u125 125),Z7492,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4742 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5659 u36 36),Z961,Z961⟩,⟨(R u56 Z2044 56),Z7017,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3326,(R Z7759 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z290,(R (R (R Z4892 u50 50) u60 60) u76 76),Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5775 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2320 u61 61),Z7182,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3618⟩,⟨⟨Z453,(R Z5237 u96 96),Z453,Z453⟩,⟨(R u1 Z1663 1),Z6742,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7349,Z2507,Z2507⟩,Z3874⟩,⟨⟨(R Z701 u94 94),(R Z5474 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1866,Z6887,Z1866,Z1866⟩,⟨(R Z2821 u120 120),Z7581,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z5681 u36 36) u50 50) u109 109),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7049,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7837,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),(R Z4981 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5812 u60 60) u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u126 Z2391 126),(R Z7217 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3671⟩,⟨⟨Z514,(R Z5260 u109 109),Z514,Z514⟩,⟨(R (R Z1736 u36 36) u50 50),Z6780,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7428,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R Z5588 u36 36) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1922 u109 109),(R Z6907 u28 28),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u56 (R u52 Z2891 52) 56),Z7613,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩,(R (R Z4491 u36 36) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4838 u36 36) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1099,(R Z5715 u60 60),Z1099,Z1099⟩,⟨Z2177,Z7103,Z2177,Z2177⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5004 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1376,Z1376⟩,⟨Z2454,(R Z7252 u28 28),Z2454,Z2454⟩,Z3729⟩,⟨⟨Z555,(R (R Z5283 u60 60) u107 107),Z555,Z555⟩,⟨Z1757,(R Z6808 u28 28),Z1757,Z1757⟩,⟨Z2719,Z7463,Z2719,Z2719⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z780,(R (R Z5609 u96 96) u109 109),Z780,Z780⟩,⟨Z1962,Z6935,Z1962,Z1962⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4603 u51 51) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4688 u50 50) u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5636 u60 60) u96 96),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6985,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),(R Z7736 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4871 u51 51) u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5756 u51 51) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2279,Z7155,Z2279,Z2279⟩,Z3527⟩,⟨⟨Z387,(R Z5209 u96 96),Z387,Z387⟩,⟨(R u63 Z1562 63),Z6719,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2493,Z7300,Z2493,Z2493⟩,Z3823⟩,⟨⟨Z675,(R Z5450 u36 36),Z675,Z675⟩,⟨(R Z1817 u107 107),Z6853,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7512 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4235 u51 51)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4749 u60 60) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5665 u36 36),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2061,Z7026,Z2061,Z2061⟩,⟨Z3341,(R Z7765 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z294,(R Z4925 u36 36),Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R (R Z5790 u50 50) u107 107) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),(R Z7192 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3633⟩,⟨⟨(R Z464 u26 26),(R (R Z5241 u50 50) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1692 65),Z6749,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7385,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3878⟩,⟨⟨Z705,(R Z5481 u109 109),Z705,Z705⟩,⟨(R Z1870 u116 116),(R Z6891 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2863,(R Z7588 u28 28),Z2863,Z2863⟩,(R (R Z4439 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4804 u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1054 93),(R Z5689 u36 36),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7071,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3388,Z7847,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4985 u50 50) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5821 u60 60) u109 109),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7224,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3690⟩,⟨⟨Z519,(R Z5266 u60 60),Z519,Z519⟩,⟨Z1741,Z6789,Z1741,Z1741⟩,⟨Z2652,Z7437,Z2652,Z2652⟩,(R (R Z4003 u36 36) u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5592 u36 36) u50 50) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z6912,Z1928,Z1928⟩,⟨(R u57 Z2935 57),Z7627,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4842 u36 36) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5720 u51 51) u107 107),Z1103,Z1103⟩,⟨(R Z2186 u122 122),Z7121,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3449⟩,⟨⟨(R u7 Z339 7),Z5014,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1389 u89 89),Z6057,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2463,Z7259,Z2463,Z2463⟩,Z3737⟩,⟨⟨Z564,(R Z5288 u109 109),Z564,Z564⟩,⟨Z1761,Z6814,Z1761,Z1761⟩,⟨(R Z2743 u61 61),Z7469,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4083⟩,⟨⟨Z799,(R Z5613 u96 96),Z799,Z799⟩,⟨Z1971,Z6941,Z1971,Z1971⟩,⟨(R u121 Z3059 121),Z7697,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4715 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R (R (R Z5645 u51 51) u60 60) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2013 71),Z6991,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7741 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z247,(R (R (R Z4877 u50 50) u76 76) u109 109),Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5762 u50 50) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7164,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3534⟩,⟨⟨(R u65 Z415 65),(R Z5213 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1591 93),Z6726,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2499,Z7304,Z2499,Z2499⟩,Z3830⟩,⟨⟨Z680,(R Z5458 u50 50),Z680,Z680⟩,⟨Z1849,Z6869,Z1849,Z1849⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7531,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4773 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5670 u36 36) u60 60),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2074,Z7035,Z2074,Z2074⟩,⟨Z3355,Z7788,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z302 7),Z4930,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5796 u50 50) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u62 Z2362 62),Z7199,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3642⟩,⟨⟨(R u90 Z483 90),(R (R Z5250 u36 36) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7407,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3882⟩,⟨⟨(R u7 Z714 7),(R Z5488 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,Z6895,Z1894,Z1894⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7592 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R Z4451 u51 51) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4828 u76 76) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),(R (R Z5698 u36 36) u51 51),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2159,Z7077,Z2159,Z2159⟩,Z3417⟩,⟨⟨(R u71 Z327 71),(R Z4992 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5828 u51 51) u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 Z2418 63),Z7241,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3708⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5271 u50 50),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1749,Z6795,Z1749,Z1749⟩,⟨Z2658,Z7443,Z2658,Z2658⟩,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5598 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1948,Z6923,Z1948,Z1948⟩,⟨(R u57 Z2945 57),Z7653,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4545 u60 60)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4847 u36 36) u60 60) u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1109,(R Z5728 u109 109),Z1109,Z1109⟩,⟨Z2196,Z7127,Z2196,Z2196⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R (R Z5024 u51 51) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),Z6337,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2477 u64 64),Z7266,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3756⟩,⟨⟨(R Z620 u29 29),(R Z5296 u60 60),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨Z2751,Z7479,Z2751,Z2751⟩,(R Z4099 u50 50)⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5619 u50 50) u96 96) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1975,Z6950,Z1975,Z1975⟩,⟨Z3116,Z7702,Z3116,Z3116⟩,(R Z4635 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4738 u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5655 u36 36) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),Z7001,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7751 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z270,(R (R Z4884 u51 51) u76 76),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5768 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z7176,Z2310,Z2310⟩,Z3614⟩,⟨⟨(R u65 Z428 65),Z5218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6733,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2503,Z7337,Z2503,Z2503⟩,Z3861⟩,⟨⟨Z687,Z5466,Z687,Z687⟩,⟨Z1857,Z6882,Z1857,Z1857⟩,⟨(R u126 Z2807 126),Z7561,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4777 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2081 u120 120),(R Z7043 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z309 7),Z4956,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5803 u50 50) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u62 Z2368 62),Z7206,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3651⟩,⟨⟨(R Z488 u76 76),(R Z5254 u36 36),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,Z6767,Z1706,Z1706⟩,⟨Z2596,Z7414,Z2596,Z2596⟩,Z3886⟩,⟨⟨(R u7 Z722 7),(R Z5495 u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1903,Z6900,Z1903,Z1903⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7600,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4475 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4832 u50 50) u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5709 u109 109),Z1079,Z1079⟩,⟨Z2164,Z7096,Z2164,Z2164⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R (R Z4996 u36 36) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R (R Z5841 u50 50) u60 60),Z1372,Z1372⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7245,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3718⟩,⟨⟨Z548,(R Z5278 u107 107),Z548,Z548⟩,⟨Z1753,Z6802,Z1753,Z1753⟩,⟨(R Z2662 u116 116),(R Z7450 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4030 u51 51) u76 76)⟩,⟨⟨Z772,(R (R Z5602 u50 50) u96 96),Z772,Z772⟩,⟨Z1957,Z6928,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7674,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4571 u51 51)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4853 u50 50) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1118,(R Z5736 u60 60),Z1118,Z1118⟩,⟨Z2213,(R Z7134 u28 28),Z2213,Z2213⟩,Z3471⟩,⟨⟨(R u71 Z363 71),(R (R Z5031 u51 51) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6497,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2482,Z7283,Z2482,Z2482⟩,Z3762⟩,⟨⟨(R u93 Z631 93),(R Z5308 u60 60),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1790 u36 36) u51 51),Z6834,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨Z2761,Z7485,Z2761,Z2761⟩,Z4195⟩,⟨⟨(R u1 Z823 1),(R (R Z5625 u96 96) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6971,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7715,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4655 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4679 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5632 u50 50) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6979,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3193 62),Z7729,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5753 u107 107) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2255,Z7147,Z2255,Z2255⟩,Z3505⟩,⟨⟨(R u71 Z368 71),(R (R Z5045 u50 50) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1520 62),Z6714,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2489,Z7296,Z2489,Z2489⟩,Z3806⟩,⟨⟨Z657,(R (R Z5445 u36 36) u107 107),Z657,Z657⟩,⟨(R Z1813 u107 107),(R Z6844 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u125 125),Z7496,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4743 u76 76) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5661 u36 36) u60 60),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2052 u36 36),Z7021,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3328,(R Z7760 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z291,(R (R (R Z4896 u51 51) u60 60) u76 76),Z291,Z291⟩,⟨(R u71 Z1165 71),(R (R Z5777 u50 50) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2321 u61 61),Z7183,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3619⟩,⟨⟨Z455,(R (R Z5238 u96 96) u107 107),Z455,Z455⟩,⟨(R u1 Z1666 1),Z6743,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z7350,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3875⟩,⟨⟨(R Z702 u94 94),(R (R Z5475 u50 50) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1867 u116 116),Z6888,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,Z7583,Z2825,Z2825⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u36 36) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5685 u36 36) u60 60) u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),Z7061,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7841,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4982 u96 96) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5817 u50 50) u109 109),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2393 126),Z7218,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨Z515,Z5261,Z515,Z515⟩,⟨(R (R Z1738 u36 36) u50 50),Z6782,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R Z2611 u122 122),(R Z7434 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5589 u36 36) u96 96) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1923 u109 109),Z6908,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7615,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R (R Z4494 u36 36) u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4839 u36 36) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R (R Z5717 u107 107) u109 109),Z1100,Z1100⟩,⟨Z2180,Z7107,Z2180,Z2180⟩,Z3445⟩,⟨⟨(R u7 Z336 7),(R Z5006 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,(R (R Z5858 u50 50) u60 60),Z1384,Z1384⟩,⟨Z2456,(R Z7253 u28 28),Z2456,Z2456⟩,Z3732⟩,⟨⟨Z557,(R Z5285 u109 109),Z557,Z557⟩,⟨Z1758,Z6809,Z1758,Z1758⟩,⟨Z2735,Z7464,Z2735,Z2735⟩,Z4055⟩,⟨⟨Z782,(R Z5610 u96 96),Z782,Z782⟩,⟨Z1963,Z6937,Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R Z7693 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4604 u51 51) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4695 u51 51),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R (R Z5639 u50 50) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3207 126),(R Z7737 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4872 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5757 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,Z7157,Z2280,Z2280⟩,Z3528⟩,⟨⟨(R u1 Z389 1),(R Z5210 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1571 63),Z6720,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2495,Z7301,Z2495,Z2495⟩,Z3826⟩,⟨⟨Z676,(R (R Z5452 u36 36) u60 60),Z676,Z676⟩,⟨Z1845,Z6857,Z1845,Z1845⟩,⟨(R u62 Z2780 62),Z7513,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4769 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5666 u36 36) u50 50),Z969,Z969⟩,⟨Z2067,Z7028,Z2067,Z2067⟩,⟨Z3351,(R Z7767 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z295,Z4927,Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R (R Z5791 u51 51) u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2356 62),Z7193,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3635⟩,⟨⟨(R u90 Z472 90),(R (R Z5245 u60 60) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z6750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7398,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3879⟩,⟨⟨(R u7 Z707 7),(R (R Z5482 u50 50) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨Z2864,(R Z7589 u28 28),Z2864,Z2864⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4805 u76 76) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,(R (R (R Z5693 u36 36) u50 50) u51 51),Z1056,Z1056⟩,⟨Z2136,Z7073,Z2136,Z2136⟩,⟨Z3390,Z7850,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4986 u51 51) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5823 u50 50) u51 51) u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2407 63),Z7227,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3691⟩,⟨⟨Z531,(R Z5268 u107 107),Z531,Z531⟩,⟨Z1743,Z6790,Z1743,Z1743⟩,⟨Z2655,Z7439,Z2655,Z2655⟩,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5593 u36 36) u51 51) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z6913,Z1931,Z1931⟩,⟨(R u57 Z2936 57),(R Z7633 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4843 u36 36) u50 50) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5723 u60 60) u107 107),Z1105,Z1105⟩,⟨(R Z2187 u122 122),Z7122,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3451⟩,⟨⟨(R u7 Z340 7),(R Z5016 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u89 89),Z6089,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2469,Z7260,Z2469,Z2469⟩,Z3738⟩,⟨⟨(R Z569 u28 28),(R (R Z5290 u60 60) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1762,Z6815,Z1762,Z1762⟩,⟨(R Z2744 u61 61),Z7470,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4087 u107 107)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5615 u60 60) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1972,Z6942,Z1972,Z1972⟩,⟨Z3103,Z7698,Z3103,Z3103⟩,(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4716 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R (R Z5648 u60 60) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2016 71),(R Z6992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7743 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4879 u76 76) u109 109),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z5763 u51 51) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7166,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3575⟩,⟨⟨(R u65 Z418 65),(R Z5214 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6727,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2500,(R Z7322 u28 28),Z2500,Z2500⟩,Z3831⟩,⟨⟨Z682,(R Z5459 u51 51),Z682,Z682⟩,⟨Z1851,Z6874,Z1851,Z1851⟩,⟨(R u62 Z2792 62),Z7532,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4774 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5672 u36 36) u107 107) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2077 u120 120),Z7038,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3359,Z7791,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z304 7),(R Z4935 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),(R (R Z5797 u51 51) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2364 62),Z7202,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3644⟩,⟨⟨Z484,(R Z5251 u36 36),Z484,Z484⟩,⟨(R u65 Z1701 65),Z6759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7408,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3883⟩,⟨⟨(R u7 Z716 7),(R Z5489 u51 51),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,Z6896,Z1895,Z1895⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7593 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4462 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R (R Z5700 u36 36) u51 51) u60 60),Z1072,Z1072⟩,⟨Z2160,Z7078,Z2160,Z2160⟩,Z3422⟩,⟨⟨(R u71 Z328 71),(R (R Z4993 u36 36) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R (R Z5830 u51 51) u60 60) u109 109),Z1341,Z1341⟩,⟨(R u63 Z2420 63),Z7242,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3710⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5273,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1750,(R Z6796 u28 28),Z1750,Z1750⟩,⟨Z2659,(R Z7444 u28 28),Z2659,Z2659⟩,(R Z4023 u76 76)⟩,⟨⟨Z758,(R (R Z5599 u96 96) u107 107),Z758,Z758⟩,⟨Z1949,Z6925,Z1949,Z1949⟩,⟨(R u57 Z2947 57),Z7655,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4849 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5730 u60 60) u109 109),Z1112,Z1112⟩,⟨Z2198,(R Z7128 u28 28),Z2198,Z2198⟩,Z3458⟩,⟨⟨(R u7 Z344 7),(R (R Z5027 u60 60) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6357,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2478 u64 64),Z7267,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3758⟩,⟨⟨Z621,(R Z5299 u50 50),Z621,Z621⟩,⟨(R Z1787 u36 36),(R Z6829 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2752,Z7480,Z2752,Z2752⟩,(R Z4103 u51 51)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5620 u51 51) u96 96) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1976,Z6953,Z1976,Z1976⟩,⟨(R (R Z3118 u116 116) u122 122),Z7712,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R (R Z4643 u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4739 u36 36) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5656 u36 36),Z917,Z917⟩,⟨(R u71 Z2022 71),Z7003,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),(R Z7753 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z287,(R (R Z4887 u60 60) u76 76),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5769 u51 51),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u61 61),Z7177,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R Z5220 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6735,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2504,Z7339,Z2504,Z2504⟩,Z3866⟩,⟨⟨Z689,(R Z5467 u50 50),Z689,Z689⟩,⟨Z1859,Z6884,Z1859,Z1859⟩,⟨(R u126 Z2815 126),(R Z7568 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4350 u51 51)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4778 u50 50) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5676 u36 36) u107 107),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z2082 u120 120),Z7044,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3376,Z7819,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z315 7),(R Z4958 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5805 u50 50) u60 60) u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u126 Z2386 126),Z7210,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨Z493,(R (R Z5256 u36 36) u60 60),Z493,Z493⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,⟨Z2605,Z7418,Z2605,Z2605⟩,(R Z3975 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5497 u50 50) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u109 109),Z6903,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7601,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R (R Z4478 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4833 u51 51) u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5710,Z1082,Z1082⟩,⟨Z2166,(R Z7097 u28 28),Z2166,Z2166⟩,Z3428⟩,⟨⟨(R u71 Z332 71),(R (R Z4997 u36 36) u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R (R Z5845 u51 51) u60 60),Z1373,Z1373⟩,⟨(R (R Z2451 u109 109) u127 127),Z7247,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3719⟩,⟨⟨Z550,(R (R Z5279 u50 50) u107 107),Z550,Z550⟩,⟨Z1754,Z6803,Z1754,Z1754⟩,⟨(R Z2663 u116 116),Z7456,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4031 u51 51) u76 76)⟩,⟨⟨Z774,(R (R Z5603 u51 51) u96 96),Z774,Z774⟩,⟨Z1959,Z6929,Z1959,Z1959⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7688 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4857 u60 60) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1121,(R Z5739 u50 50),Z1121,Z1121⟩,⟨Z2242,Z7140,Z2242,Z2242⟩,Z3472⟩,⟨⟨(R u71 Z364 71),(R (R Z5034 u60 60) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6521,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2485,Z7284,Z2485,Z2485⟩,Z3763⟩,⟨⟨(R Z647 u109 109),(R (R Z5431 u36 36) u96 96),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1791 u51 51),Z6835,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2764,Z7487,Z2764,Z2764⟩,(R Z4203 u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5626 u50 50) u96 96) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z6972 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7719,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,Z4658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4686 u50 50) u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5633 u51 51) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z6982 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7733 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5754 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2264 u36 36),Z7152,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3519⟩,⟨⟨(R u71 Z369 71),(R (R Z5049 u51 51) u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨Z2490,(R Z7297 u28 28),Z2490,Z2490⟩,Z3808⟩,⟨⟨Z663,(R (R Z5448 u36 36) u50 50),Z663,Z663⟩,⟨Z1814,(R Z6845 u28 28),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7498,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4745 u50 50) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z5663 u36 36) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2057,Z7022,Z2057,Z2057⟩,⟨Z3333,(R Z7762 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z292,(R (R Z4899 u60 60) u76 76),Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5781 u51 51) u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2348,Z7189,Z2348,Z2348⟩,Z3620⟩,⟨⟨(R Z461 u26 26),(R (R Z5239 u96 96) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1672 1),Z6744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z7356 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3876⟩,⟨⟨(R Z703 u94 94),(R (R Z5476 u51 51) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1868 u116 116),Z6889,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7584,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4434 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4802 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5687 u36 36) u50 50),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z7063,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z7843,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4983 u96 96) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5818 u51 51) u109 109),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2394 126),Z7222,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨Z517,(R Z5262 u50 50),Z517,Z517⟩,⟨Z1739,(R Z6783 u28 28),Z1739,Z1739⟩,⟨(R (R Z2612 u116 116) u122 122),Z7435,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5590 u36 36) u96 96) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,⟨(R (R u56 Z2902 56) u64 64),Z7623,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R (R Z4495 u36 36) u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4840 u36 36) u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1101,(R Z5718 u107 107),Z1101,Z1101⟩,⟨(R Z2183 u122 122),Z7112,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3446⟩,⟨⟨(R u7 Z337 7),(R Z5010 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R (R Z5864 u51 51) u60 60),Z1387,Z1387⟩,⟨Z2459,(R Z7254 u28 28),Z2459,Z2459⟩,Z3733⟩,⟨⟨Z559,(R (R Z5286 u50 50) u109 109),Z559,Z559⟩,⟨Z1759,Z6811,Z1759,Z1759⟩,⟨(R Z2740 u61 61),Z7465,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4063⟩,⟨⟨Z783,(R (R Z5611 u50 50) u96 96),Z783,Z783⟩,⟨Z1966,Z6939,Z1966,Z1966⟩,⟨(R u121 Z3046 121),(R Z7694 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4607 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4703 u51 51) u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5641 u50 50) u60 60) u96 96),Z897,Z897⟩,⟨(R u71 Z2010 71),Z6987,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7738 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5759 u60 60) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2282,Z7158,Z2282,Z2282⟩,Z3531⟩,⟨⟨(R u1 Z392 1),Z5211,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1574 u29 29),Z6723,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2497,Z7302,Z2497,Z2497⟩,Z3827⟩,⟨⟨Z677,(R Z5455 u107 107),Z677,Z677⟩,⟨Z1846,Z6858,Z1846,Z1846⟩,⟨(R u62 Z2781 62),Z7517,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4771 u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z5667 u36 36) u51 51),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2069,Z7030,Z2069,Z2069⟩,⟨Z3352,Z7777,Z3352,Z3352⟩⟩,⟨⟨Z296,(R Z4928 u107 107),Z296,Z296⟩,⟨(R u71 Z1174 71),(R (R Z5792 u107 107) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),Z7197,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3637⟩,⟨⟨Z473,(R Z5247 u36 36),Z473,Z473⟩,⟨(R u65 Z1695 65),Z6751,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7400,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R (R Z5483 u51 51) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z6893,Z1879,Z1879⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7590 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R Z4447 u50 50) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4806 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1058 93),(R (R Z5694 u36 36) u50 50),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2151,Z7075,Z2151,Z2151⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z4989 u60 60) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5824 u50 50) u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u63 Z2409 63),(R Z7238 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3696⟩,⟨⟨(R Z540 u76 76),(R Z5269 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1744,Z6793,Z1744,Z1744⟩,⟨Z2656,Z7440,Z2656,Z2656⟩,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5594 u36 36) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7637,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4535 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4844 u36 36) u51 51) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5725 u109 109),Z1106,Z1106⟩,⟨(R Z2188 u122 122),Z7123,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3452⟩,⟨⟨(R u7 Z341 7),(R Z5019 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u89 89),Z6157,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2472,Z7261,Z2472,Z2472⟩,Z3739⟩,⟨⟨(R Z570 u28 28),(R Z5292 u50 50),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1763,Z6817,Z1763,Z1763⟩,⟨Z2746,Z7473,Z2746,Z2746⟩,(R Z4091 u109 109)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5617 u96 96) u107 107) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1973,Z6943,Z1973,Z1973⟩,⟨Z3104,Z7700,Z3104,Z3104⟩,(R (R Z4627 u50 50) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4734 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5653 u36 36),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z6996 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7747 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z268,(R (R (R Z4881 u60 60) u76 76) u109 109),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5764 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7171,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3611⟩,⟨⟨(R u65 Z422 65),Z5215,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1609,Z6730,Z1609,Z1609⟩,⟨Z2501,Z7327,Z2501,Z2501⟩,Z3832⟩,⟨⟨Z683,(R Z5464 u107 107),Z683,Z683⟩,⟨Z1853,Z6875,Z1853,Z1853⟩,⟨(R u126 Z2803 126),Z7534,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4775 u76 76) u107 107),Z35,Z35⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5673 u36 36) u107 107),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z2079 u120 120),Z7040,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z306 7),(R Z4953 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5800 u60 60) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u62 Z2365 62),Z7203,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3645⟩,⟨⟨(R u90 Z485 90),(R (R Z5252 u36 36) u50 50),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z7412,Z2556,Z2556⟩,Z3884⟩,⟨⟨(R u7 Z719 7),Z5490,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,Z6897,Z1897,Z1897⟩,⟨(R Z2877 u127 127),(R Z7594 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4463 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4830 u76 76) u96 96) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5703 u36 36) u60 60),Z1076,Z1076⟩,⟨Z2161,Z7079,Z2161,Z2161⟩,Z3424⟩,⟨⟨(R u71 Z329 71),(R (R Z4994 u36 36) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5833 u60 60) u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z7243,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3715⟩,⟨⟨(R Z545 u107 107),(R Z5275 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1751,Z6797,Z1751,Z1751⟩,⟨(R Z2660 u116 116),(R Z7448 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z770,(R (R Z5600 u96 96) u109 109),Z770,Z770⟩,⟨Z1951,Z6926,Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7661,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4562⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4850 u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5732 u50 50),Z1114,Z1114⟩,⟨Z2207,(R Z7132 u28 28),Z2207,Z2207⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R Z5029 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1487 93),Z6405,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2480 u64 64),Z7273,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3759⟩,⟨⟨(R Z625 u29 29),(R (R Z5301 u50 50) u60 60),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1788 u36 36) u51 51),Z6830,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨Z2755,Z7482,Z2755,Z2755⟩,Z4107⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5621 u96 96) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z6960,Z1977,Z1977⟩,⟨(R (R Z3119 u116 116) u122 122),Z7713,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R (R Z4644 u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4740 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u51 51),(R (R Z5657 u36 36) u50 50),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2023 71),Z7004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7754 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R (R (R Z4889 u50 50) u51 51) u76 76),Z288,Z288⟩,⟨(R u71 Z1158 71),Z5770,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u61 61),(R Z7178 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3616⟩,⟨⟨(R Z436 u89 89),(R (R Z5235 u36 36) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6737,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2505,(R Z7343 u28 28),Z2505,Z2505⟩,Z3868⟩,⟨⟨Z693,(R Z5468 u51 51),Z693,Z693⟩,⟨Z1862,Z6885,Z1862,Z1862⟩,⟨(R u126 Z2816 126),(R Z7578 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4422 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4780 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2083,Z7047,Z2083,Z2083⟩,⟨Z3378,Z7822,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z316 7),(R Z4960 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5807 u51 51) u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2388 126),Z7211,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨Z500,Z5258,Z500,Z500⟩,⟨(R Z1734 u36 36),Z6774,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7420,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5499 u51 51),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1920,Z6905,Z1920,Z1920⟩,⟨(R u56 Z2888 56),Z7602,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4486 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4834 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5711 u50 50),Z1088,Z1088⟩,⟨Z2171,Z7098,Z2171,Z2171⟩,Z3430⟩,⟨⟨(R u71 Z333 71),(R Z4998 u36 36),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1374,(R Z5848 u60 60),Z1374,Z1374⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7248 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3722⟩,⟨⟨Z551,(R (R Z5280 u51 51) u107 107),Z551,Z551⟩,⟨Z1755,Z6805,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z7457,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z777,(R (R Z5606 u60 60) u96 96),Z777,Z777⟩,⟨Z1960,Z6931,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4863 u51 51) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5741 u50 50) u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,Z7141,Z2243,Z2243⟩,Z3475⟩,⟨⟨(R u71 Z365 71),(R Z5036 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6661,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2486,Z7286,Z2486,Z2486⟩,Z3764⟩,⟨⟨Z652,(R Z5436 u96 96),Z652,Z652⟩,⟨Z1792,Z6836,Z1792,Z1792⟩,⟨(R Z2766 u125 125),Z7490,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4207 u36 36)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5627 u51 51) u96 96) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6973,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3190 62),Z7723,(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4687 u50 50) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z859 u89 89),(R Z5634 u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1996 7),Z6983,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),(R Z7734 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5755 u50 50) u107 107),Z1129,Z1129⟩,⟨(R (R Z2267 u36 36) u60 60),Z7153,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3524⟩,⟨⟨(R u71 Z370 71),(R Z5052 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1560 63),Z6718,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2491,Z7298,Z2491,Z2491⟩,Z3809⟩,⟨⟨Z664,(R (R Z5449 u36 36) u51 51),Z664,Z664⟩,⟨(R Z1815 u107 107),Z6851,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z7500,Z2772,Z2772⟩,(R Z4231 u50 50)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4746 u51 51) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5664 u36 36) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2058,Z7024,Z2058,Z2058⟩,⟨Z3335,(R Z7763 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z293,Z4922,Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5784 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2351 62),Z7191,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3632⟩,⟨⟨Z462,(R Z5240 u96 96),Z462,Z462⟩,⟨(R u65 Z1689 65),Z6745,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7377,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3877⟩,⟨⟨(R Z704 u94 94),(R Z5477 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1869 u116 116),Z6890,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7585,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4435 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4803 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),(R (R Z5688 u36 36) u51 51),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2119 121),Z7064,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z7845,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R Z4984 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1328 90),(R Z5819 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2402,Z7223,Z2402,Z2402⟩,Z3689⟩,⟨⟨Z518,Z5264,Z518,Z518⟩,⟨Z1740,Z6788,Z1740,Z1740⟩,⟨Z2651,Z7436,Z2651,Z2651⟩,(R (R Z4002 u36 36) u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5591 u36 36) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,Z6911,Z1925,Z1925⟩,⟨(R u57 Z2933 57),Z7624,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4506 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4841 u36 36) u76 76) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1102,(R (R Z5719 u50 50) u107 107),Z1102,Z1102⟩,⟨(R Z2185 u122 122),Z7119,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3447⟩,⟨⟨(R u7 Z338 7),(R Z5013 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1388 u89 89),Z5985,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2461,Z7258,Z2461,Z2461⟩,Z3735⟩,⟨⟨Z561,(R (R Z5287 u51 51) u109 109),Z561,Z561⟩,⟨Z1760,Z6813,Z1760,Z1760⟩,⟨(R Z2741 u61 61),Z7468,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4071 u96 96)⟩,⟨⟨Z788,(R (R Z5612 u51 51) u96 96),Z788,Z788⟩,⟨Z1969,Z6940,Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z7696 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4615 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4704 u51 51) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R (R Z5643 u51 51) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),Z6988,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z3231 63),(R Z7740 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4876 u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5761 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2285,Z7163,Z2285,Z2285⟩,Z3533⟩,⟨⟨(R u1 Z398 1),Z5212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1590 93),Z6725,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2498,Z7303,Z2498,Z2498⟩,Z3829⟩,⟨⟨Z679,Z5457,Z679,Z679⟩,⟨Z1848,Z6866,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7522 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4772 u36 36) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z5668 u36 36),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2071,Z7031,Z2071,Z2071⟩,⟨Z3353,Z7787,Z3353,Z3353⟩⟩,⟨⟨Z298,(R Z4929 u109 109),Z298,Z298⟩,⟨(R u71 Z1175 71),(R (R (R Z5794 u60 60) u107 107) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2360 62),Z7198,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3641⟩,⟨⟨(R u90 Z476 90),(R (R Z5249 u36 36) u107 107),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R Z5486 u60 60) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7591 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4450 u51 51) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4826 u36 36) u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2157,Z7076,Z2157,Z2157⟩,Z3415⟩,⟨⟨(R u71 Z326 71),(R Z4991 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R Z5826 u50 50) u60 60) u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),Z7239,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3707⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5270,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1746,Z6794,Z1746,Z1746⟩,⟨Z2657,Z7441,Z2657,Z2657⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5596 u36 36) u60 60) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1945,(R Z6922 u28 28),Z1945,Z1945⟩,⟨(R u57 Z2940 57),Z7652,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4539⟩⟩,⟨⟨⟨Z141,(R (R Z4845 u36 36) u76 76),Z141,Z141⟩,⟨Z1108,(R (R Z5726 u50 50) u109 109),Z1108,Z1108⟩,⟨Z2194,Z7124,Z2194,Z2194⟩,Z3454⟩,⟨⟨(R u7 Z342 7),(R Z5022 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1393 u89 89),Z6305,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2475 u64 64),Z7262,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3741⟩,⟨⟨Z599,Z5294,Z599,Z599⟩,⟨Z1764,Z6818,Z1764,Z1764⟩,⟨Z2749,Z7474,Z2749,Z2749⟩,Z4095⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5618 u96 96) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1974,Z6945,Z1974,Z1974⟩,⟨Z3107,Z7701,Z3107,Z3107⟩,(R (R Z4631 u51 51) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4736 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R (R Z5654 u36 36) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2019 71),(R Z7000 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7749 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4883 u50 50) u76 76),Z269,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5766 u60 60) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7173,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R Z5216 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,Z6731,Z1614,Z1614⟩,⟨Z2502,Z7332,Z2502,Z2502⟩,Z3854⟩,⟨⟨Z685,(R Z5465 u109 109),Z685,Z685⟩,⟨Z1855,Z6878,Z1855,Z1855⟩,⟨(R u126 Z2806 126),Z7535,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4776 u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z2080 u120 120),Z7042,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z7812,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z308 7),(R Z4954 u36 36),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5802 u50 50) u51 51) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2367 62),Z7204,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3647⟩,⟨⟨(R u90 Z486 90),(R (R Z5253 u36 36) u51 51),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1704 65),Z6761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2593,(R Z7413 u28 28),Z2593,Z2593⟩,Z3885⟩,⟨⟨(R u7 Z720 7),(R (R Z5494 u50 50) u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1900,Z6898,Z1900,Z1900⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z7596 u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩,(R Z4471 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4831 u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5708 u107 107),Z1077,Z1077⟩,⟨Z2162,Z7086,Z2162,Z2162⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R Z4995 u36 36),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5839 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7244,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3716⟩,⟨⟨Z547,(R (R Z5277 u107 107) u109 109),Z547,Z547⟩,⟨Z1752,Z6801,Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z7449 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4027 u50 50) u76 76)⟩,⟨⟨Z771,(R Z5601 u96 96),Z771,Z771⟩,⟨Z1954,Z6927,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7667,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4567 u50 50)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4851 u76 76) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1115,Z5734,Z1115,Z1115⟩,⟨Z2212,(R Z7133 u28 28),Z2212,Z2212⟩,Z3470⟩,⟨⟨(R u71 Z362 71),(R (R Z5030 u50 50) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6493 u28 28),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2481,Z7278,Z2481,Z2481⟩,Z3760⟩,⟨⟨(R u93 Z628 93),(R (R Z5305 u51 51) u60 60),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1789 u36 36) u51 51),Z6832,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨Z2758,Z7483,Z2758,Z2758⟩,(R Z4115 u60 60)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5623 u60 60) u96 96) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u122 122),Z7714,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4654 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4741 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5658 u36 36) u51 51),Z958,Z958⟩,⟨Z2030,Z7016,Z2030,Z2030⟩,⟨Z3319,(R Z7758 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z289,(R (R Z4890 u50 50) u76 76),Z289,Z289⟩,⟨(R u71 Z1161 71),(R Z5772 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u61 61),Z7179,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3617⟩,⟨⟨Z440,(R Z5236 u96 96),Z440,Z440⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6738 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2506,Z7346,Z2506,Z2506⟩,Z3873⟩,⟨⟨(R Z699 u94 94),(R Z5471 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1865 u116 116),Z6886,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z2818 126),Z7579,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4423 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4782 u60 60) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z5680 u36 36) u109 109),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u57 Z2086 57),Z7048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,Z7824,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4979 u36 36) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5809 u51 51) u60 60) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),Z7216,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨Z503,(R Z5259 u107 107),Z503,Z503⟩,⟨(R (R Z1735 u36 36) u50 50),Z6779,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7423,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5587 u36 36) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1921 u109 109),Z6906,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z7607,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩,(R (R Z4490 u36 36) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4836 u60 60) u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,Z5713,Z1098,Z1098⟩,⟨Z2173,Z7102,Z2173,Z2173⟩,Z3439⟩,⟨⟨Z334,(R (R Z5000 u36 36) u60 60),Z334,Z334⟩,⟨Z1375,(R (R Z5853 u50 50) u51 51),Z1375,Z1375⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7251 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3725⟩,⟨⟨Z553,(R Z5281 u107 107),Z553,Z553⟩,⟨Z1756,Z6807,Z1756,Z1756⟩,⟨Z2665,Z7458,Z2665,Z2665⟩,(R (R Z4043 u60 60) u76 76)⟩,⟨⟨Z779,(R (R Z5608 u96 96) u107 107),Z779,Z779⟩,⟨Z1961,Z6934,Z1961,Z1961⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7691 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4602 u51 51) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4864 u76 76),Z194,Z194⟩,⟨(R Z1124 u94 94),(R (R Z5745 u51 51) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2246,Z7142,Z2246,Z2246⟩,Z3501⟩,⟨⟨(R u71 Z366 71),(R Z5037 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1515 62),Z6705,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2487,Z7287,Z2487,Z2487⟩,Z3801⟩,⟨⟨Z653,(R (R Z5438 u51 51) u96 96),Z653,Z653⟩,⟨Z1794,Z6838,Z1794,Z1794⟩,⟨(R Z2767 u125 125),(R Z7491 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4215⟩,⟨⟨(R u65 Z847 65),(R (R Z5628 u96 96) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z6976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),Z7724,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4666 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28044 ok28044)
