import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s33811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 1008906378532012072) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 963880277460566088) (lf 1663051) (lf 1663051)) (node (lf 125909249589412) (lf 909828290133966874) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1138699) (lf 123154362794024) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 8486322023603420708908) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 882809992917844030) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1035937872303685643) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 963870381587300406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 7969903241739952013320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105569)) (node (node (lf 10537361549) (lf 918820090991296540) (lf 10537361549) (lf 10537361549)) (node (lf 125907840344261) (lf 1026937269984591930) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 8191237151226128269324) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 116553870213160) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 8265096220299510841420) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 8191210142822503530532) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 94564040310828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 135255098540210) (lf 7305793463174249873470) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704491029) (lf 1035945571368353878) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 918834385582129206) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 7674512144379207122956) (lf 6510288981) (lf 6510288981)) (lf 3326217)) (node (node (lf 1302683) (lf 1116978477548437532) (lf 1302683) (lf 1302683)) (node (lf 56629748359235) (lf 1117019159478976570) (lf 56629748359235) (lf 56629748359235)) (node (lf 122609909481630) (lf 7305658332095684329492) (lf 122609909481630) (lf 122609909481630)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 112156226453544) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 9150611993433217990732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136354878750920) (lf 972878685722574886) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1187975) (lf 116553870163979) (lf 1187975) (lf 1187975)) (node (lf 12013838485) (lf 8412634126500250615852) (lf 12013838485) (lf 12013838485)) (node (lf 121510599237781) (lf 828752500516749320) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 7969930297422576746566) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782210711) (lf 85765799608348) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028272) (lf 8412724203990356328502) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904298930377) (lf 8191048000041778364428) (lf 136904298930377) (lf 136904298930377)) (lf 3424537)) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 963886874261880896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890961617) (lf 8191327227616722354196) (lf 123709890961617) (lf 123709890961617)) (lf 3408201))) (node (node (node (lf 581639) (lf 9060024331) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 136347495645224) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 9150621005030519259220) (lf 14027448519) (lf 14027448519)) (node (lf 7449927727) (lf 855785095679164458) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 117656804573248) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 8486529189186280128556) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 936849886690279432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16711884985)) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 963880277192015930) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 8781415867995595816972) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 1035951066443415616) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892579) (lf 8191210135125922136086) (lf 1892579) (lf 1892579)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 4295442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175256455500754599946) (lf 1008916274136957000) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13208400242012121219142) (lf 828753601907441700) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 614411) (lf 136348770959400) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 918828887084318764) (lf 12819226795) (lf 12819226795)) (node (lf 14027432137) (lf 666609718516678668) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 999903583229689918) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 112156226453515) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 1035927976698970166) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8781623031379431981064) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 10537312397) (lf 1008892084880883740) (lf 10537312397) (lf 10537312397)) (node (lf 125907571875973) (lf 1008923970718318650) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690001951) (lf 8191246158425383026700) (lf 53332690001951) (lf 53332690001951)) (lf 3277107))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 125351036977192) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 963882476483821644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726941383) (lf 7969930278730879074340) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 1116987273641459756) (lf 97318457409680) (lf 97318457409680)) (node (lf 963886882651390098) (lf 828744803935240200) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023543) (lf 8191246185913173721150) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 125351037190155) (lf 10537312389) (lf 10537312389)) (node (lf 4362592303) (lf 954863182601158710) (lf 4362592303) (lf 4362592303)) (node (lf 66526963769417) (lf 6051207673089068548108) (lf 66526963769417) (lf 66526963769417)) (lf 3326221)) (node (node (lf 10671579287) (lf 900805693421453340) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 109957203165248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 855785094202769428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 1117004865827602472) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 8412679184486756958292) (lf 1695823) (lf 1695823)) (node (lf 15235375275) (lf 7969849215037097885734) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302667) (lf 123154631229498) (lf 1302667) (lf 1302667)) (node (lf 101167016476820) (lf 8412670155297269645356) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573217428) (lf 828753600028393480) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577650871) (lf 8191327257303536304202) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 954848888546983964) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 1117012018962530504) (lf 7969732107153134878732) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277083)) (node (node (lf 3422871587) (lf 8486466129995403804700) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 1035944469373550656) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248821465) (lf 7969732112650693017622) (lf 17248821465) (lf 17248821465)) (lf 3195211))) (node (node (node (lf 1630343) (lf 85766202163211) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1035953265466703912) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1117010363385856086) (lf 14966972619) (lf 14966972619)) (node (lf 1958063) (lf 891813893100847152) (lf 1958063) (lf 1958063))) (node (node (lf 5436219409) (lf 123151745286155) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 900819985864540214) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7231979435594699227144) (lf 122610110881943) (lf 122610110881943)) (lf 892989)) (node (node (lf 711654513434574986) (lf 9150359765465805717532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1035937872303685690) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321741) (lf 7969786150348663422988) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 55528357437477) (lf 918828887084204072) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 1117019159478976576) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859747) (lf 7969885235038023893014) (lf 1859747) (lf 1859747)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 117653516009512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8412724213885960978504) (lf 1679437) (lf 1679437)) (node (lf 16040911075) (lf 7010528450110397169700) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 94561892663307) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1008900880973905964) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 6051162634893771505672) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 936856486981271620) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 116554273030155) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 7896107283534492270646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348809) (lf 6124985642184786214924) (lf 53332287348809) (lf 53332287348809)) (lf 3449251)) (node (node (lf 990878240020267148) (lf 900805692213428252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 123151745499194) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376087631) (lf 7969930265536739541004) (lf 6376087631) (lf 6376087631)) (lf 3473719))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 954873077803057192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 1008918473160212556) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 828759099599880230) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 100061598367755) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11289668611578869858322) (lf 900814489514475564) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632852) (lf 7674521149379438624776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8781623061066245931070) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 1035951066443415563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819284142) (lf 9150539923744552026166) (lf 12819284142) (lf 12819284142)) (node (lf 123709622509781) (lf 8191029985643268849676) (lf 123709622509781) (lf 123709622509781)) (lf 3260687)) (node (node (lf 14966579351) (lf 7822338307344378200092) (lf 14966579351) (lf 14966579351)) (node (lf 118210990497987) (lf 1117002666804314176) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212121) (lf 7305793440084505690132) (lf 123710025212121) (lf 123710025212121)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1035944469373550632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 1026937269984641108) (lf 7449747535) (lf 7449747535)) (node (lf 15168258218) (lf 7674737338654227218470) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433735) (lf 136347495383051) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 8486466138791496826924) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (lf 1693419988264583256)) (node (node (lf 5972877321) (lf 1035913683047612444) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 117653516058682) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 11476967587) (lf 1035913683048022044) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1026938369496236096) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040483) (lf 6494019608349008805910) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 4899086345) (lf 1035913683047514123) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 819749694476828716) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8486529212276024311894) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 7969849220534656024624) (lf 1958065) (lf 1958065))) (node (node (lf 14026940557) (lf 136347495432203) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 100061598400566) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 8191210127429340741640) (lf 122609976631495) (lf 122609976631495)) (lf 2097372)) (node (node (lf 1286173) (lf 7527091322972686172188) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 112156226453562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 909828289194442764) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 125905692565667) (lf 1026915279751708712) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 8486421118188385828936) (lf 114912455598217) (lf 114912455598217)) (node (lf 13134604257418382426180) (lf 6272640667264605274138) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 126450682773544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 9150611991234194735176) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 7969786163542802956324) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 954857684640038923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 900814488306450476) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7969624018563054534664) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 936859785516154954) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 117653784674315) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8486403093894271664182) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7010429357724455305228) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 6375596059) (lf 85767947288604) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1026943867054456890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926440472734) (lf 828744804740546580) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1026930672914726952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 8412724216084984234060) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040037) (lf 882806693175001126) (lf 2040037) (lf 2040037))) (node (node (lf 385035) (lf 109960223064122) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 7969687068957837836296) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 7969930296323065118788) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838725143) (lf 1117019159478976523) (lf 5838725143) (lf 5838725143)) (node (lf 105015575691422) (lf 9150548930943806783542) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904298930391) (lf 828747003226963980) (lf 136904298930391) (lf 136904298930391)) (lf 3227927)) (node (node (lf 123155906789520) (lf 9150503880653881835548) (lf 123155906789520) (lf 123155906789520)) (node (lf 127008023109831) (lf 1008918473160097856) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345490649) (lf 8191246162823429537812) (lf 141302345490649) (lf 141302345490649)) (lf 3227975))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1035945568885194792) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 8191327237512327004198) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695919) (lf 109960491499584) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1116987273641672748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 7969786148149640167432) (lf 52232641470535) (lf 52232641470535)) (lf 16712130745)) (node (node (lf 153937533632520) (lf 774704902110019612) (lf 153937533632520) (lf 153937533632520)) (node (lf 15235342531) (lf 126450682822714) (lf 15235342531) (lf 15235342531)) (node (lf 12765561280206010400794) (lf 7010528436916257636364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211559)) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 125351037190208) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023779) (lf 972878684648833046) (lf 15504023779) (lf 15504023779)) (lf 3244369))) (node (node (node (lf 900799099506311300) (lf 100059182333963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 7896026213243641315372) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1117015860944044122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105521) (lf 7969903263730184568880) (lf 2105521) (lf 2105521))) (node (node (lf 1450129) (lf 963880280480464968) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 8191237149027105013768) (lf 135804653068439) (lf 135804653068439)) (lf 210014640521278)) (node (node (lf 10478164998020038606860) (lf 8412535038512355262492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747289283) (lf 1117004865827602490) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832804045) (lf 7453340366678639755276) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 125905692565637) (lf 900819985864507432) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 8265096218100487585864) (lf 14564335817) (lf 14564335817)) (node (lf 13134604257418382180388) (lf 828755800259641370) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 1026920777309929512) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 8265105225299742343240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 7305766421785276301338) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 125351036780551) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9150404810258172526636) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (node (lf 958547) (lf 891817192172601406) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 100061598449718) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 7969930263337716285448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 14832345243) (lf 954848888547131420) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 1035944469373550650) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034775) (lf 7453376395475658784780) (lf 53332690034775) (lf 53332690034775)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 117653516058664) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 8412670172889455689804) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407143526599) (lf 7969876235535350530084) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 1026915282369413164) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681310224) (lf 1008900880973955116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 7969876249829001691198) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 1117010364392734806) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 7969660049559096819724) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 1302679) (lf 7527172387765978988572) (lf 1302679) (lf 1302679)) (node (lf 56630151028807) (lf 918844280247222336) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843297) (lf 7969741118750436147220) (lf 1843297) (lf 1843297)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 1008918473160097832) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769868) (lf 9150621000632472748108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040878283) (lf 999900283486847014) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302673) (lf 117653516009483) (lf 1302673) (lf 1302673)) (node (lf 12416491669) (lf 9150503889449974857772) (lf 12416491669) (lf 12416491669)) (node (lf 119311307415701) (lf 7010501413119470108680) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 8191291226307494019142) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 85766202261532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223011888) (lf 8486511180285328752694) (lf 175926223011888) (lf 175926223011888)) (node (lf 9150593986187843240136) (lf 8781343810401557757964) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3490073)) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 116554273030208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101305049) (lf 6272586621870053474326) (lf 15101305049) (lf 15101305049)) (lf 3424585))) (node (node (node (lf 1122439) (lf 117656804573195) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 1026943867054456872) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 1008923970718351446) (lf 14966989007) (lf 14966989007)) (node (lf 1648378493358686254) (lf 7969849217236121141290) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957261) (lf 117653516058635) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 972878683709308936) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410315055288)) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 109957203165242) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241869901) (lf 7010555458514021908492) (lf 6241869901) (lf 6241869901)) (lf 3375401)) (node (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 1117015860944044096) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007363) (lf 7674728322658879438870) (lf 15504007363) (lf 15504007363)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 109955995090984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 1026930672914874440) (lf 13893214411) (lf 13893214411)) (node (lf 13208400242012121219110) (lf 7231871364596804927524) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 819749693805658119) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 954857684640153644) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 792710508083281932) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 1071961177267748926) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1008918473160097799) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1116992771199598646) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 5534689831825006821388) (lf 53332287348821) (lf 53332287348821)) (lf 3252619)) (node (node (lf 14832345237) (lf 1026906483658801180) (lf 14832345237) (lf 14832345237)) (node (lf 125908377247941) (lf 1026938369496236090) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338127) (lf 8781541968785162420236) (lf 6510338127) (lf 6510338127)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 126450682822696) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726941351) (lf 8191327236412815376420) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 100059450884103) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 7969930293024530235454) (lf 991351) (lf 991351))) (node (node (lf 117108525670533) (lf 126450683035659) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 8265096208204882935862) (lf 4362592287) (lf 4362592287)) (node (lf 6510288969) (lf 6272568601973985820684) (lf 6510288969) (lf 6510288969)) (lf 3162383)) (node (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821732469624815622) (lf 1008916274136809536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 972878684514615316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 116554273030184) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 8486466160781729382484) (lf 5436465227) (lf 5436465227)) (node (lf 15973761226) (lf 8191210143922015158310) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433739) (lf 125351036928011) (lf 1433739) (lf 1433739)) (node (lf 11946721428) (lf 9150539918246993887276) (lf 11946721428) (lf 11946721428)) (node (lf 972894631594852500) (lf 7010510420318724866056) (lf 972894631594852500) (lf 972894631594852500)) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 85767947091996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 109955995140154) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454570696) (lf 6272640659568023879692) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375389)) (node (node (lf 6644097059) (lf 9150548916650155622428) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 1117009263874179136) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248821457) (lf 828753600967917590) (lf 17248821457) (lf 17248821457)) (lf 3244363))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1117018059967332392) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 972878686393663536) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 125351036977163) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 918834384642457654) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 7305766411889671651336) (lf 135804250415303) (lf 135804250415303)) (lf 761917)) (node (node (lf 86871888846986) (lf 819740897981153308) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 1117002666804314170) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321693) (lf 8781442889593360089100) (lf 6510321693) (lf 6510321693)) (lf 3522857)) (node (node (lf 55528357404677) (lf 954857684640038952) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027399367) (lf 7822338331533634011208) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 8191246163922941165590) (lf 1876069) (lf 1876069)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 6040272936) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8486511190180933402696) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007367) (lf 7969759141945038684196) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 94562295316491) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1026915279751823404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265082710607389065360) (lf 6272523563778688778248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13651122103079349665842) (lf 972885284000301124) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 900819987072614454) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769431) (lf 6272559594774731063308) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 1302559) (lf 918820090991345692) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 125351037190202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 8191327223218675843084) (lf 6376087583) (lf 6376087583)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 963880277192015912) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 1026932871938129996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1892581) (lf 7010555472807673069606) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 1008906378532012043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 8265042159511796252716) (lf 1499315) (lf 1499315)) (node (lf 102762974708232082422267924) (lf 7969669054559328321544) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974951) (lf 7674737355146901635140) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 1237015) (lf 1237015)) (node (lf 12819284126) (lf 8265105215404137693238) (lf 12819284126) (lf 12819284126)) (node (lf 119311441764553) (lf 8781325796003048243212) (lf 119311441764553) (lf 119311441764553)) (lf 3293455)) (node (node (lf 14966841503) (lf 918820091930968092) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 954875276826345536) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212113) (lf 7969876226739257507860) (lf 123710025212113) (lf 123710025212113)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 1117009263874179112) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 1035944469373599828) (lf 5302214727) (lf 5302214727)) (node (lf 130857051963562) (lf 7969885243834116915238) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695879) (lf 136348770959418) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 9150548925446248644652) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 6494019600652427411464) (lf 52232775721031) (lf 52232775721031)) (lf 206716307144792)) (node (node (lf 5972860937) (lf 1116978477548240924) (lf 5972860937) (lf 5972860937)) (node (lf 15235326147) (lf 6040322106) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625001034) (lf 7969741114352389636108) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522845)) (node (node (lf 12013838499) (lf 1116978477548650524) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1035945568885194816) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806307) (lf 7969786155846221561878) (lf 6778806307) (lf 6778806307)) (lf 3490125))) (node (node (node (lf 4899282953) (lf 1116978477548142603) (lf 4899282953) (lf 4899282953)) (node (lf 3154468903) (lf 7379517379178834346028) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 9150611998930776129622) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 7969876242132420296752) (lf 17248936145) (lf 17248936145))) (node (node (lf 1187977) (lf 136348770959424) (lf 1187977) (lf 1187977)) (node (lf 135802505322663) (lf 1008906378532044854) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 7305793433487435923464) (lf 122609976631447) (lf 122609976631447)) (lf 7449862207)) (node (node (lf 15944730714125) (lf 7822239228152575868956) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 1008918473160097850) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305045) (lf 936849886958714892) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 15369281699) (lf 1116987273641295912) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 9150503904843137646664) (lf 14564270277) (lf 14564270277)) (node (lf 13134604257418382426148) (lf 828753601236353050) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 136347495383080) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 855785095276511268) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 963864884028997643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 918828887084367916) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 828743704423596040) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 9150485880549023481910) (lf 4362575917) (lf 4362575917)) (node (lf 8120901719) (lf 7231790286609372577804) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 4228112407) (lf 1008892084880932892) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1035951066443415610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123160269340830) (lf 7010438369321756573716) (lf 123160269340830) (lf 123160269340830)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 8486511192379956658252) (lf 121510062301325) (lf 121510062301325)) (node (lf 1876169) (lf 891813892429758502) (lf 1876169) (lf 1876169))) (node (node (lf 647199) (lf 109960491499578) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785941) (lf 6125057697579801018376) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 8191291225207982391364) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 1117019160754192486) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 1008906378532306998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762043081) (lf 7010456379322219577356) (lf 136903762043081) (lf 136903762043081)) (lf 3277079)) (node (node (lf 15033680028) (lf 7896161312436369653788) (lf 15033680028) (lf 15033680028)) (node (lf 7896134315035445444742) (lf 1026932871938015296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321433) (lf 7674755343157132083220) (lf 15101321433) (lf 15101321433)) (lf 3260743))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 1117010363385823272) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 1639370194458083372) (lf 828759099868315690) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7600842271574581133446) (lf 112155286831115) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 8412724198492798189612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 855785093397463048) (lf 52232641372183) (lf 52232641372183)) (lf 17249018073)) (node (node (lf 1269787) (lf 7379472334386467536924) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 136347495432250) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 7305676342096147333132) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 15235080355) (lf 8486529180390187106332) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095364) (lf 126450683035712) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876195) (lf 7305766419586253045782) (lf 1876195) (lf 1876195)) (lf 3342673))) (node (node (node (lf 900799099506311300) (lf 3892641803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 819749696221659180) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 1035953265466703962) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1712305) (lf 7969930285327948841008) (lf 1712305) (lf 1712305))) (node (node (lf 1712273) (lf 109960223211592) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925142) (lf 900819985864589366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 7674737322161552801800) (lf 135804116066455) (lf 135804116066455)) (lf 210014103650366)) (node (node (lf 85837127663780156267462668) (lf 9150404801462079504412) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311491) (lf 963886874261880890) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832803997) (lf 7969849200743446724620) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 15369281669) (lf 918834384642424872) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 8412670170690432434248) (lf 14027399305) (lf 14027399305)) (node (lf 15369789637) (lf 7010528444612839030810) (lf 15369789637) (lf 15369789637)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 1035927976698888232) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175202411205714526218) (lf 8486466154184659615816) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808365607) (lf 7453340374375221149722) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 221195) (lf 125351036780555) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 94562295431212) (lf 16040468655) (lf 16040468655)) (node (lf 15101206735) (lf 9150621011627589025888) (lf 15101206735) (lf 15101206735)) (node (lf 958515) (lf 936853188446388286) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 954875276826345483) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 1008906378532094006) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061472918) (lf 8191291192222633558024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 86322065875085) (lf 963856087936090140) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 1117009263874179130) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338139) (lf 7674737324360576057356) (lf 6510338139) (lf 6510338139)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 6040322088) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 8486457149184428113996) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407143526567) (lf 7674737337554715590692) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 1116987273641295879) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 1026915279751872556) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 7969660047360073564168) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 7674737351848366751806) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 1117010363385823243) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592315) (lf 8412634131997808754742) (lf 4362592315) (lf 4362592315)) (node (lf 5973385289) (lf 8191020978444014092300) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 1564831) (lf 7822320292945868685340) (lf 1564831) (lf 1564831)) (node (lf 56630687899719) (lf 954873077803057216) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690051161) (lf 7305703368091958116372) (lf 53332690051161) (lf 53332690051161)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1026932871938015272) (lf 59926403964941) (lf 59926403964941)) (node (lf 990904631520952460) (lf 963886874530332756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040878251) (lf 1071957877524906022) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433745) (lf 6040272903) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 954857685043019820) (lf 12349489316) (lf 12349489316)) (node (lf 121510330671253) (lf 7305649318299359805448) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8191327255104513048646) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 900805692213231644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 1008925627905638600) (lf 828752500785184780) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522841)) (node (node (lf 6644080675) (lf 9150539909450900865052) (lf 6644080675) (lf 6644080675)) (node (lf 1646665) (lf 1008922871206674496) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 6272631657866327261206) (lf 15101305041) (lf 15101305041)) (lf 3457353))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 1035951066443415592) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040730831) (lf 1026938369496268886) (lf 16040730831) (lf 16040730831)) (node (lf 1958119) (lf 855785096081817648) (lf 1958119) (lf 1958119))) (node (node (lf 3288473609) (lf 117657073008704) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 9150620983040286703660) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 999900281473581064) (lf 119311441748119) (lf 119311441748119)) (lf 958573)) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1008916274136809530) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 7305703363693911605260) (lf 6241869853) (lf 6241869853)) (lf 3408169)) (node (node (lf 55528088969251) (lf 94562295316520) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512069) (lf 1035953265466703936) (lf 13490512069) (lf 13490512069)) (node (lf 15504007331) (lf 7969876227838769135638) (lf 15504007331) (lf 15504007331)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 112155286781992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1035937872303833160) (lf 13758980291) (lf 13758980291)) (node (lf 13208400238163494748198) (lf 7969741127546529169444) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1269899) (lf 819749693805658123) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 963864884029112364) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 104465953628222) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 891820490707484740) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1035940071326973963) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051498) (lf 7527172402059630149686) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882133) (lf 5682263784414951669772) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 14832345229) (lf 1035913683047759900) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 1035945568885194810) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338079) (lf 7674755338759085572108) (lf 6510338079) (lf 6510338079)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 136347495432232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 8486466156383682871372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143297191) (lf 8781623046772594769956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 100059450884107) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 7822320301741961707564) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 7231799291609604079624) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 8191291221909447508030) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 136347495645195) (lf 14295474325) (lf 14295474325)) (node (lf 4228341815) (lf 8412670160794827784246) (lf 4228341815) (lf 4228341815)) (node (lf 8120967257) (lf 6493929530858903093260) (lf 8120967257) (lf 8120967257)) (lf 3211535)) (node (node (lf 14966579355) (lf 8486403079600620503068) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 1026930672914726976) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401457348688) (lf 7674701299961603538964) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 1008922871206674472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465223) (lf 9150548947436481200212) (lf 5436465223) (lf 5436465223)) (node (lf 15973761194) (lf 7305793449980110340134) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695883) (lf 126450682773515) (lf 1695883) (lf 1695883)) (node (lf 12349374612) (lf 963864884297777196) (lf 12349374612) (lf 12349374612)) (node (lf 990909030104334484) (lf 7231871349203642138632) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693419988264583256)) (node (node (lf 1543675913) (lf 1008892084880736284) (lf 1543675913) (lf 1543675913)) (node (lf 13356277955) (lf 112155286831162) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454554312) (lf 6494001588452941152268) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391773)) (node (node (lf 3422904355) (lf 1008892084881145884) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852103) (lf 117653784674368) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191888) (lf 7231871356900223533078) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342667))) (node (node (node (lf 4899020805) (lf 85767946993675) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 1117019159478976552) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8486511197877514797142) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 1071957878195994672) (lf 2105583) (lf 2105583))) (node (node (lf 1187981) (lf 125353654517824) (lf 1187981) (lf 1187981)) (node (lf 135802102669463) (lf 954863182198292534) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7674701293364533772296) (lf 119311441649815) (lf 119311441649815)) (lf 1711431637323710524)) (node (node (lf 85772310036618) (lf 819740898383806492) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042021381) (lf 954875276826345530) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241820749) (lf 855785093665898508) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 10773096719422698307588) (lf 963864884028997672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270279) (lf 8265060189303468556360) (lf 14564270279) (lf 14564270279)) (node (lf 59930162520133) (lf 7969930271034297679894) (lf 59930162520133) (lf 59930162520133)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 123151745237032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 9150593976835685220424) (lf 59928820162635) (lf 59928820162635)) (node (lf 15504007335) (lf 828759099465662500) (lf 15504007335) (lf 15504007335))) (node (node (lf 42334217805837) (lf 900814492534374444) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1035922479140782124) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 936857586492899398) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1035944469373550603) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 8265042165009354391606) (lf 4362575931) (lf 4362575931)) (node (lf 6510288983) (lf 6493920523659648335884) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 2080595991) (lf 954848888547180572) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 126450683035706) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 8781623033578455236620) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 109957203165224) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1035940071327088716) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040039) (lf 7969786164642314584102) (lf 2040039) (lf 2040039))) (node (node (lf 253969) (lf 1035927976698888203) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 8191029983444245594120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 7969885260326791331908) (lf 974935) (lf 974935))) (node (node (lf 3691175955) (lf 1035953265466703883) (lf 3691175955) (lf 3691175955)) (node (lf 12819218590) (lf 8412679167994082541622) (lf 12819218590) (lf 12819218590)) (node (lf 136903762043093) (lf 6125012663782550487052) (lf 136903762043093) (lf 136903762043093)) (lf 3326223)) (node (node (lf 15100780689) (lf 8265060165114212745244) (lf 15100780689) (lf 15100780689)) (node (lf 127008023060679) (lf 963882476215304256) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321437) (lf 7674737328758622568468) (lf 15101321437) (lf 15101321437)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 117653784674344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1117009263874228308) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 7969903258232626429990) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 109960223064128) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 1008900880974168108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775720983) (lf 828759097586614280) (lf 52232775720983) (lf 52232775720983)) (lf 17249018103)) (node (node (lf 153937533648916) (lf 6715389547731715719196) (lf 153937533648916) (lf 153937533648916)) (node (lf 13624729795) (lf 123151745286202) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955625000986) (lf 8191102043237306908684) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195173)) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1117010363385823296) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913024067) (lf 855785094336987158) (lf 6913024067) (lf 6913024067)) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 1116978478823964700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 7527091331768779194412) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 1026943867054456922) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248936113) (lf 7674737344151785357360) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456905) (lf 918844284475113544) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 1026920777309962294) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 7674728314962298044424) (lf 118211661586583) (lf 118211661586583)) (lf 210014640652382)) (node (node (lf 10478164980977407000588) (lf 819740900128636956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853827) (lf 1026932871938015290) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305037) (lf 972878683977744396) (lf 15101305037) (lf 15101305037)) (lf 3326251)) (node (node (lf 11611185285) (lf 100059450884136) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 7896161336625625464904) (lf 119310502109321) (lf 119310502109321)) (node (lf 13134604253569890156580) (lf 7969741122048971030554) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 109955995140136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 7896161338824648720460) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 936849888569327652) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 94564040146955) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 954857684640202796) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107619411) (lf 7010429355525432049672) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 999917876880851032) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 7822338321638029361206) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 7305577262904345001996) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 6375596055) (lf 1026906483658850332) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 1117015860944044090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269275294) (lf 828753600833699860) (lf 123160269275294) (lf 123160269275294)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1117002666804314152) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711983305) (lf 909828290939273254) (lf 16711983305) (lf 16711983305))) (node (node (lf 81605370723245044590002182) (lf 112155286781959) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 918828888023990316) (lf 12416606373) (lf 12416606373)) (node (lf 117112149942421) (lf 6272631650169745866760) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 8191327254005001420868) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 774704900767809564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 1026920777310224438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622493385) (lf 7305604284502109274124) (lf 123709622493385) (lf 123709622493385)) (lf 3293463)) (node (node (lf 15033680016) (lf 954848888949997596) (lf 15033680016) (lf 15033680016)) (node (lf 8486430125394151096454) (lf 1035940071326974016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345490641) (lf 7969930269934786052116) (lf 141302345490641) (lf 141302345490641)) (lf 3293511))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 123151745499176) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7010555475006696325162) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 112159514787904) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 8486511174787770613804) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 882806691161735176) (lf 65426780905495) (lf 65426780905495)) (lf 17249018041)) (node (node (lf 32437673631771) (lf 7527046286976412385308) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 918844280247222330) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 7969759128750899150860) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 136347495645248) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369789635) (lf 7674701301061115166742) (lf 15369789635) (lf 15369789635)) (lf 3375445))) (node (node (node (lf 109960357789828) (lf 117656804573224) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 1117018059967332442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248690353) (lf 8191327243009885143088) (lf 17248690353) (lf 17248690353))) (node (node (lf 14027202705) (lf 109957203165195) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 918834384642506806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 7969885227341442498568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 10478164998020038557708) (lf 85766202408988) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377182403) (lf 116554273030202) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832738461) (lf 8191210129628363997196) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 1026915284114751620) (lf 954863182198259752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 8486457146985404858440) (lf 14564270217) (lf 14564270217)) (node (lf 15369789605) (lf 828759098794573850) (lf 15369789605) (lf 15369789605)) (lf 3375457))))) (node (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 1116992771199516712) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500821782538) (lf 9150548940839411433544) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 61029808136231) (lf 7674701303260138422298) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 136347495235595) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 900814488306401324) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 9150621013826612281444) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 972881985465417790) (lf 974947) (lf 974947))) (node (node (lf 3422773267) (lf 963882479503720524) (lf 3422773267) (lf 3422773267)) (node (lf 34638710399003) (lf 1026920777310011446) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 8191327221019652587528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 121506572230797) (lf 85767947239452) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 117653784674362) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338135) (lf 7969885229540465754124) (lf 6510338135) (lf 6510338135)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 123151745286184) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947140) (lf 9150539935839179931724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 127008828350631) (lf 7969885242734605287460) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 1116987273641295883) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 1035922479140831276) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 8191020976244990836744) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 7969885257028256448574) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 123151745499147) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 9150503894947532996662) (lf 4362592311) (lf 4362592311)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (lf 3244301)) (node (node (lf 1826975) (lf 7896107269240841109532) (lf 1826975) (lf 1826975)) (node (lf 98530627489893313900199942) (lf 963880277192015936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 7969786154746709934100) (lf 53332690018385) (lf 53332690018385)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1035940071326973992) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 8265105231896812109908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040681643) (lf 7231979452087373643814) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695889) (lf 6040272907) (lf 1695889) (lf 1695889)) (node (lf 12349489300) (lf 8265096202707324796972) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217476) (lf 7969732104954111623176) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781943) (lf 8781623065464292442182) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 918820090991149084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454570708) (lf 7010501415318493364236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195163)) (node (node (lf 2886000675) (lf 963856088204754972) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1026937269984591936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101272273) (lf 6493992586751244533782) (lf 15101272273) (lf 15101272273)) (lf 3162443))) (node (node (node (lf 1368199) (lf 85765799510027) (lf 1368199) (lf 1368199)) (node (lf 96768634421388) (lf 1117015860944044072) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 1035945568885227606) (lf 13893198023) (lf 13893198023)) (node (lf 1958095) (lf 882806693846089776) (lf 1958095) (lf 1958095))) (node (node (lf 5435957257) (lf 6040322059) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 100059853570102) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 1071957875511640072) (lf 122610110881991) (lf 122610110881991)) (lf 893021)) (node (node (lf 87421711769747) (lf 8486276978811053899804) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 1026930672914726970) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749)) (lf 3424553)) (node (node (lf 55528357404707) (lf 900814488306286632) (lf 55528357404707) (lf 55528357404707)) (node (lf 110514274869385) (lf 1117018059967332416) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859779) (lf 7674737329858134196246) (lf 1859779) (lf 1859779)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 116553870164008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 1117002666804461640) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13208400242012120989734) (lf 828755800930730020) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1400971) (lf 94561892663303) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 94564040261676) (lf 16040452263) (lf 16040452263)) (node (lf 15101206729) (lf 5460866824533992112136) (lf 15101206729) (lf 15101206729)) (node (lf 811059) (lf 909834889216999492) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051482) (lf 7822320307239519846454) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 6051198665889813790732) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 121506572181645) (lf 1116978477548388380) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 1117010363385823290) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087639) (lf 8781559983183671934988) (lf 6376087639) (lf 6376087639)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 918844280247222312) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9150548943038434689100) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805189808295) (lf 828755801064947750) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 100059853537291) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 7896107278036934131756) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 7305586267904576503816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 8191327250706466537534) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 136348770959450) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 8486457137089800208438) (lf 105015575691422) (lf 105015575691422)) (node (lf 8120901705) (lf 7010438364923710062604) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 12819095703) (lf 9150485866255372320796) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1035937872303685696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401323098192) (lf 7969849205141493235732) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 1026937269984591912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 1008922871206723668) (lf 6376005711) (lf 6376005711)) (node (lf 15973564586) (lf 7969876236634862157862) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302663) (lf 136347495383047) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 8412679162496524402732) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 7305658325498614562824) (lf 990910679573102740) (lf 990910679573102740)) (lf 206716307161204)) (node (node (lf 5972877333) (lf 1026906483658653724) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 116553870213178) (lf 13624713411) (lf 13624713411)) (node (lf 52232909905947) (lf 828753600296828940) (lf 52232909905947) (lf 52232909905947)) (lf 3440925)) (node (node (lf 11208532131) (lf 1026906483659063324) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 1008923970718318656) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859683) (lf 7969741119849947774998) (lf 1859683) (lf 1859683)) (lf 3391821))) (node (node (node (lf 2751602697) (lf 1008892084880637963) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 819749694074175532) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 1958097) (lf 7231979457584931782704) (lf 1958097) (lf 1958097))) (node (node (lf 11879456909) (lf 126450682822667) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 963870381587251254) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 7969849198544423469064) (lf 135804250415255) (lf 135804250415255)) (lf 2105565)) (node (node (lf 86871821664394) (lf 7379517370382741323804) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 963882476215304250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820701) (lf 882806691430170636) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 11611185315) (lf 94564040146984) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 8412634141893413404744) (lf 13490512009) (lf 13490512009)) (node (lf 59930162274341) (lf 828752501724708890) (lf 59930162274341) (lf 59930162274341)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 125351036928040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8486529204579442917448) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577847527) (lf 7010555471708161441828) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622121) (lf 1116987273641410604) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 828739306377019400) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 972886383511928902) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 8412616117599299239990) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882121) (lf 828743704692031500) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 4228112411) (lf 963856087936139292) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 136347495645242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160269340878) (lf 8781650055176219508748) (lf 123160269340878) (lf 123160269340878)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 1008916274136809512) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 1117004865827717196) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892553) (lf 855785095410728998) (lf 1892553) (lf 1892553))) (node (node (lf 253963) (lf 4295442443) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 8486403088396713525292) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 7010456377123196321800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974903) (lf 8191246189211708604484) (lf 974903) (lf 974903))) (node (node (lf 3691241495) (lf 1117018059967332363) (lf 3691241495) (lf 3691241495)) (node (lf 105015575691422) (lf 8486466144289054965814) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709622509769) (lf 6272586616372495335436) (lf 123709622509769) (lf 123709622509769)) (lf 3162391)) (node (node (lf 10604478608) (lf 8412634117704157593628) (lf 10604478608) (lf 10604478608)) (node (lf 127008023044291) (lf 112156226453568) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 7969885233938512265236) (lf 123710025179345) (lf 123710025179345)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1026938369496236072) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 7969930279830390702118) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 109955995140107) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1026915279752085548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 7010555456314998652936) (lf 48934106488855) (lf 48934106488855)) (lf 16712130777)) (node (node (lf 153937533648904) (lf 774704901707366428) (lf 153937533648904) (lf 153937533648904)) (node (lf 14161600707) (lf 125351036977210) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955624935450) (lf 828755799320117260) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162407)) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 123151745499200) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913024035) (lf 936849887629803542) (lf 6913024035) (lf 6913024035)) (lf 3211601))) (node (node (node (lf 79174032212100) (lf 94567328481320) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 7822239236948668891180) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1035951066443415642) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105553) (lf 7969885249331675054128) (lf 2105553) (lf 2105553))) (node (node (lf 14026940553) (lf 954873081225707592) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 1035927976698921014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 7969876220142187741192) (lf 122609976533143) (lf 122609976533143)) (lf 210014640652350)) (node (node (lf 10478164998020038606868) (lf 8264961085922410414108) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907571876035) (lf 1035940071326974010) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304989) (lf 7305766414088694906892) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 15369347237) (lf 100059853537320) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 954873078205808712) (lf 13490495625) (lf 13490495625)) (node (lf 107598678076771388835266596) (lf 6494019610548032061466) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 112155286831144) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 954875277229064268) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 7969849213937586257956) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215841098488869093392) (lf 963864884029161516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 7231790284410349322248) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 1071975470918910040) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 1035945568885194763) (lf 5704425491) (lf 5704425491)) (node (lf 4094009373) (lf 7896125297933001785398) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 7453151215494289850380) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 6375858207) (lf 1035913683047809052) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1117018059967332410) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 7010510426915794632724) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 954875276826345512) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 8486529206778466173004) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2040009) (lf 936849888703545382) (lf 2040009) (lf 2040009))) (node (node (lf 1187979) (lf 112159514787898) (lf 1187979) (lf 1187979)) (node (lf 12416606357) (lf 8265060173910305767468) (lf 12416606357) (lf 12416606357)) (node (lf 121510599237829) (lf 6493992579054663139336) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 8781623064364780814404) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 819740897712603164) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 1116992771199811638) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (lf 3326231)) (node (node (lf 15033663632) (lf 8265096193911231774748) (lf 15033663632) (lf 15033663632)) (node (lf 8486466154191170060422) (lf 1117004865827602496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321425) (lf 8191291198819703324692) (lf 15101321425) (lf 15101321425)) (lf 3342663))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 125351037190184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 7449927759) (lf 7969786166841337839658) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 116553870213131) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 891813890416492552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303956054201)) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 954873077803057210) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321755) (lf 8191120057635816423436) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 1026943867054456896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369789603) (lf 7969849206241004863510) (lf 15369789603) (lf 15369789603)) (lf 3391829))) (node (node (node (lf 109960827576454) (lf 6040125451) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1117019159478976602) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753461969072) (lf 8781623053369664536624) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1204243) (lf 1008916276754251848) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 954863182198341686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 8191246156226359771144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018081)) (node (node (lf 10537361557) (lf 900805692213379100) (lf 10537361557) (lf 10537361557)) (node (lf 117111747322053) (lf 1008922871206674490) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008927826794610844) (lf 7969876222341210996748) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522861)) (node (node (lf 1368103) (lf 100061598367784) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 9150539933640156676168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 7969786158045244817434) (lf 15369543845) (lf 15369543845)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40d642187d508f540ce3878096a06303b406d472f8e5e1c7403a47358e6a02f2817c0c301aa0aa2816c4c30a9940ae38e87d88e17016c38550298e5602f2813c23b053d3e767ce820aa04b04b4266482d909620b434949f5864a27d2577c32715dd1e1638e87848ebf1d7c1074fad865a22da383c013017a3eb438347738ff61dca811c065036213a40a25021832206da80fc171036d1ece41987b28f7f1e7c3df470f8e1e02f2396c72d01793ebe18580bd1f5e058a80ed00906853eee0e78fbaa0371c7439350198abe12742c18554a02f06ac7d450159ff2089c3b4883c9ff31a8c7fc501386360a641a15011862a0c9419e500f90b21e5e4258796a01b06ac7e047298fb61e7c3944fc3811603bc12e8fc2a017012478a500990721e92803c1e3059540161408214a0071b3c800c6ed106e212c424476990521da20b6c08d02d93e4603180471f213ffe03281091ffb068c0a146d18d46126429385610da11c4e38987e49ff73d0c2d54ff98d561b3a7fbc8590fe3212c3f8416d821605fc0b64f859fde1e563ca88571f093de67bc8ee8907320ec41c47338e6602f27fac11d058d3fce3f6880510b91f7e42587de9ee30cf47b887949fe31ad42c386f882df06a40b74fef855a0cb41874fbd81da3ef27f6c29106693fae238859c9f33030c0648f989fd30a447d14f9f80ca06bc7cf4fe780323e427f2c2310edf02f47d6876e8edb210c3b6407d809201f27f1c06301ee0fec03f4fe18b6e140a7efc1c70c0e08423adc8330eb51c76419871c80ef03ac03b4fc580ba02f47e2813c9fbb215c3ca4fdb81f6171c0de4fd981ae0ce23c1c76f0f060a7a392c8450e493f5e3c0829e9def1a4c3768ef710553f5637c88558dda3bdc42a4fcf9dc6201a7e1c04f01553efe422876e8ebf3f0c3ad475780be3f3a387c72b10861c8a382c7570ebe1c1438787190f7a3efa3dcc72f01791c2e05e872b0e5e1c1438587190f723efe7df80749fa720cc3dc4fd18ebe1fec3de4fcf838e082a7e6c34b09b60eba786c0491e191e0e42287829f9702447e4c45f01b53f1e0d28fc08e7320cc39c4fc58e723f0e419872e9f830a3419a42a1817a1ccc15087878e1e1e1a7dfc00507513ef604581891f311cde42187369f770a3403382e304291d2641187489f730a247d14fa59f4a1d5a7dbc28d05f93ed642187568e8f21143a34fb38186031419a47b590861ed27d8c0bd1f5f1d1c7d6c8450e593eae0d28fa985060cd20b5c08d02d53e9e0d58f8e8ebb04240a1473b8e76208c3ae4fa590861c627d1c1a506693e86387875e9f3f0b940a14f9d8ebe02f4387873282df02340b74f9b838e08220b7c11102dd1e0605e878110861caa7ccc04d01553e5e06780d106713e56033828d039e085a7c9c07313e50fc602583f09f2303cc03b4f8f811a05ba773c46d0b410cce3558ee686630ccc06a83309f1b0dfc3c9c579098d1c5638a87929f1714d43714f8983b2076c35046d189621f9436887138e2620fa7c3c56b0b553e163d0833e9f07057c0bb4717906a1c5c42a8f818d561be27a6cf4d0f293dfe33f829506793df615982c69ef71b0c18186e29ef31a2437c4f7790061c4c7bac7a9067d3dce792802e9ee31c5c3d04f6f8f421c5c42a8f689edb074402781fc9ed7127c29a8f649ed31adc37c4f67893e15ec7b2c12d09913d8e19f86eb0b553d8619f82d91ebf1e843c5c8570f153d762d48f5b8fbe212c3ff4f5982760b62417c82f0d253d5e3a787e190761f823f7c7ef10ae1d2a3a1c7130e853d563fb88050f353d4e3ee8f5190ae1fba7a7c7ef1e9b215c41a4f4b81f20aa2388c7110f1e0b623f4c8570fd13d2609d84e09e8f0a2411c4f458b523d0e41c883b10013d0635b832705ad3cfe00c802b072939ce6bf82471ce53cf627b84f102353cee03180f500ed3ce62b981ba80fb018c1fe807c9e6f15d40dd450586aa141279ac75710861e02799c0c701ae06e2798c069077a1b141dd407980c603cc03c47bb8f76208c39d4f2f877a1876309861d0d413cb60d3859c9e570334069802e9e531a942fc8f278dda202c41d884c9e4b074c0ea86a09e4701a423383ba9e431b042cb4f1f8dc2153278ec1a3036d3c6e23880da9e33043c2544f178d2a1a6c2804599834e16622d6c5850b593c560798f1380c601da788c0f300c60fd403c4f0f821204c20dfc575088d06ee0df80c303753c3603183fb00f53c2e03180f500f53c2603183f700f514160488467081d13fe282869709fd3c1e2e585c50de116f62de85b30de13c0e28084ff0d8a0f822cdc091069e3c0a1f0c46100d20f841a683bc8b2f166c06b85969e0b069c2df84630b390fc603180f707e201e2781c42f08be103a780c6ed067a212442587a29dff07ec0f9802e9dfb15f43784efb8aa63be637687ef1def215c4234ef583ae08e2779c6a30d9e17cc778c8371013212c4044eef849e3bb6376877d1052213a775c5750de116462c8855b08ae1bd2774c55f0aa93b9e36786f71dcb20d4771c85710a93b8635186af0a361b4276fc6a30a521b4a76ec6a30d621b4276dc4a1094600ba76cc2ad06463b5e18a830c9dab075c143821c9da7157c2c18ed1893a154a765c51108ee3b2a28bced10a26145c5d54ed1974e14a45e74ecf97aa2f8c2888bb09d9b081411346cd8d461b32765c3a507b5) (ReplayFast.packedGroup 6 0x12642ac511380be1ef47e98fa10f72002c10551118112115c4025031811640c2887c34d07c60eea886c0510159442e39287b69acf039c06f80e51acd40d61d4903500e941ae0d380fb20d51eee02e84db10661eec09e51098e6e1c8a6c7c5e10c95360e6c786071b05441e02280aca20b04447fe5103835204440b4510181ea3c260258f08a1ff07f415a82c6a1fb038c01f841f013543ee02483fd00f5425e0d181bc8c5317a484b46238c4618a435050f98116064287bc57b0de143d617082ed21e70d641ab86a0a1e3062487550ef810e09d43b78735002243b63df83a69f5f021c13a8fae8edf021c13a830b0edd3e967d2820aa1d73c1c0dd50e988c20ef2873c3fb00fd43967d28208a1c70acc16250e188da0f0a86fc3e50779437603281af01b5436e0d88142a1b319e437850d79ebe0cf284ec273038e021c02f87b90eb6427283ac06520e9435606a81b68cfb19f437850d381b2124a868c5790de1433e185819702c5433614181b320d93c6e0d98f1aa19704c408682c4a193178432850c78a66127c7c650c5868e0e9a861c66701b543062688144a17f198c4118760a17b3f341cc42ef85ea0bbc3504f1b85223c6a85dc5db0ca142e60d985a0a16f107c04c50b58af21322859c6e1060942c623083baa15f118424950ad8cee1bc2855c0f1031e10ec05650a9805a0e5a852c8050e6a1c643df90a4a14f3c940fe50a580ea00141d350a389b604f2850c4e90291427e1a683c2a13b40f4104509b89ea212284cc71d00e94256237906f869a0ef223ec80508f941a61a383a8a0931eac3765041834a06da81dc34d07ca0e623c1c26b0f0608c281ccf270bed40a62ff83989fbf1bb47e8c7ab067d3f361a983510d413e760cc88049e5f011c7894ecf908e200c2d4485781f6124a429c2ff028921460c4909485ff1b2417c42f785ee1a6417f484f9fa20ea2426c08320d1212e02f8f9c8ebf017c3af484980d23cba382c0610e0921160739048908709e4820483b80c23f7a419c4551f9920c62be8f36905f15ec79c45178a2e3b3a414c06920dd209e2269038904b020c81d407580b601d22fac6a50be917de35285f682c702140b1420980be082204dc083013508c6043823082cb02140b243ab80c20eaa1d4c0610751025e0418096880b022420243a780c20e9a1d7c061075d0eb603083ac841b017c106421180be0842105c05f0415083e02f820e827b017409e44038112100a203c089080d0266041809889671a9c25944b78d4e12da25ac6a7096912c635384b08467021c119440981121022367c6a30d9d1b4e35186d2895f1a9c25745f98d4a17e22f8c6a50be117ce35285f2903f20ec41748179076205a3f5c83b0fd51f0e41d87c28f1f20ec3c7476790761d9a3a0c83b0e81202e41d880a9033212c41847cf90961f3a3bcc84b0ef11d36425874c8e1320cc3844805908640a2381c8430e051f1e421881e8f5b210c3e347ab8f5a1eaa3cec7ad0f391dfe3d6877e8ed71eb43b547538f5a1d4a3a2c7ad0e89200e40288028fef20143fb47ed900a1fb23f2c8050fc91f4e40287d28ea320143a84813905220623e8c8290fa11f1641487c4901b20a4406470d90ae1c323cfc8571025196e3cf865a90471e7c41347db8f3e1f6a3fdc7fb10490ac641182b08f6321143d84755908a1d52376c8530dd9211e42886ec90632124376482b908e1bb240ec84f0dd91e2642686ec8d2720c4349470d90561a4a32dc81d0cb50ac63c482b080271c3400947098e12004a381c70300253e6e02f8f9aa00b019c8024f6b8af63daa7c5c6c11f153d1e0478f46881f024420740b3811602ca057c08b015d08560338214843b019c10e421980ce086210bc067042d086e033821a8473023c11c4ef5811e3bd21dec0690779050e0328142829301940a4414b80ca052a03fc06300fd02b604580ac8157022c05540b1811602c20a3c065028d0516032814480f7018c03d4169811a05a21dfc069077d0f0603483c0877701a41dd4f2386aa3c8a785c0491e153c3607b8f0c9e23012c7884ed580ce3b523aec0650eb9425e2f3802e8efb20a43be509581da06da7fec0651ff93f9e03281a31fcd424e10f829e88fb1f5423e50918b8e06ea0f6c23d03d9423e2e1908d8b921bc2845c1a70b7606e2844c5bb03750f0e03483c2a10f069c2d0508595e20c9458150838b0e2b323e6c79f0f994206244843ea0ff020c0708247007a025a83ec02b073541ee04681ad20d941e603381a305d2050a83bc1cf051e417e033905ea0eb068c06d5073839e07f2838c3b50a051dbe3b782328e63018c024807a817b1cc405e4077808a018c03b4f3b80923cea837c3ef00f541b607e906b88c6036a834c70f0135419e4b5832712f93f9e7f38142a0cb01947f38144a0c703647d1506193ca0c944f1505f8c36085a82ec0871f8940d63da87188e5702f481a872aa0b7036419a505989a2168282bc6a306651d7e3af80bc9f3709cc7cd50558f6e1f2642287c8a0a7016c05e872b10861c6403a80031f39414615380daa09f03e40dc504d818e06f2825c0670502036a824c3d508f141060cb80852081411e06380d90551411642c86f4a08703e406d5041820a0b4c7e2503f85120cd281ec2cf067140ee019809aa06f112c02d834b206d40e602d9037879e0ea2397c72f0179)) (q (ReplayFast.packedGroup 6 0x87c92cc22119b11e163c2829ea4af495c48d852b11f1495e28a851911fd49560679253818206f2928c2110e7604f26ebc14d1bad20c606080d3092620c4856524f864e3da4926c33d24971eac42f524988721bc2923c2570551491611182211c29490e0fb9165058949061fe807ea47f09b442547058e0a082a91ecf5f067d48ee34d869f03c148e60d484ed028948de1a383c9074d48d60e0922184f6082a84cc47921321f62022c045244148ce79583bca46311bc1de46538bc2194a917c6212351413606b904ca45b0d3c20741658aa20592915c195020a04f2914c05d033a1cca913c4a506bb0d74350522584e60842911c19b02794886075807a8eeb08c43ba88230cc5487e89286d2a43b1f843d2521b828a0c0290cc067042e009406d5217906e485640485f08fdf1fbc0bc5203812a0c7c9015213893e484636486a0a41b1954906520f808e01e2906c3670be1482e34684b0a4130da48b044ad8d1a12b42fb442d863e196404a881d0fa210b2903c6ef0816110a902c2b7024e0b2a1c4c55f0b0a154a1bbc377071200ba901c17d1eae12d283ec01920f9480632b831b03d20a6412a51ff80a202ca864c091011e43228fec11d05993e967d28074a0031a8c294856b200147ee2b7812123a547e61238d56a3ef07a42fc51f5823a12c28f9c69f058d45fe8bf85aaa3e314e48de4def9a7209046f751ef82620b1a8f6cee30ded47ae34991e98fca12ba8f3c57d0885479632e86f6a3c71bb43ce8feea397022c04791caa3c314f426351df811602342bd812d032141c63629070a3bb15cc298914686671a8c1968332a3b7090411e8d629a8f351c11f8e16a3b31e248ebc8390da5475624c84b09eb31af47ac51d3892e143c25851d1858606428e7c6110d41473640e880d0be1472e0fb8264a3930b648e186ce90ab215437b51c58d6247128e3c7970f191c46388885aa38b0b6436691c38e2a21028e0c5850aa946fe38984b0a37b1b0437151bb903e216a8aed15d095d46e63519000a36f0a1c0eb8216a36b0a048d451b3949e28fc1b38a30a36311b442451af83ba077c35051ad9da6144c2c1890ca357021c1358732a353073c10b51a788a60d2c1d79055081146962dd859ea1bf0d3486f51a388ae0d2c30383aea343181c1d6519f81121154402519d835605a28cdc6b30ded466607c9197834a036a8cac0f9034e036a8c9c46f0781464613f8257231f074411c518d86360cfa8c1c0652305462e2bb85311ecb127c7b2518980ae42f28c3c4170826346a8c2cd2302a2342a7fbcff70aa9460e03484fe85b703ec0768d2085ab0b5434582daa22300cc3d6c41701311db63918096880f18b410e400788ae09dc071841701321c8c3b687ad080a101c00380112222058411951818f561fe28bfc803108d45f6047828901b5040608081051a1945ee08b8f8ea2f3015c01751778bc645d636386a0a2e709ac0e1823d046145c60d48111029545be273846d078121c62338870a2db06ac144832ea2d703bc0575169865a3b7477286f8a2cf3b8c37a515793060c745a751398ba217ca890c4970a1612c249cc79f100d24d62d5893190062172495c7e110b5247e37f89158ae61bc2477c573098d233635586d082f7048424b817b1eae12c23f5c8cd0fd644e431f8938919b24ac4779139127202140448935126214e429f891f122a1ad42c791150fee217437c8325119924d628480850112157c2c29137121b1fc43ff85aa92030c548ab47eba27224e437e87ea90e30d541de47eb8fd6047448080850112020c89089310de2157449a89150af215ec4868871125611dc89b87f50ff21f443a984290dd205ea890c901224215cc49a8914873b457425b4393872600741ce51518dfa1bc245ac051086a0d3c1ca47eb92021fac48a8085011222d48a851658d3a18028aec7e5108d448689c89391d931bfc37848b58fd624544959139127222d42b084990fe61f8429284ae926b157449a8931224215d42bb87f3121a24ac43887e106ca126409084b4926b0214044915112561fcc3f0851d0aba44e449c8499095e22d61b488b48fd744e449c80850112020c49587eb0aba15e42b9890d126211dc89b87f50fa210a432a88b58c7224d23f5c92b0112020c26784c9092a127c8ae891f0fe61fc435a858f0fd61ffc28c84e1116a24c42cb855f0b523b246c98477086a243245ac697227224e437f86e3227224e409d83031169458e2c2855f0b5544e689c9159906e3fe289cd13912621c043f89158a2c31f7c40485f10d1a12ba8afc56d06d610aa8aec0850112125424f892b123e456e2c7855aa2b344843785157864a0c428aac1f70595454e337864aa2731fc489c5151a22a24aa89cc085011244e42af892aa29f1b24283514d8d920bea8a5c49f0995452619382d8a28f127c264514585660b228a1c8370da545061c58600a27f1c04378513d8bb6192a89dc751108d44e649591378b0a155a88bd117100144d641f86cca26712643f987e1096144c63d887d6a25f20dc366512d8bbe1774017512b8ad6446a894c4730b51449e28f84af06c2111c23985aea0a30a9482851158ac24452892d009067d448e09682caa2430214044855d0ae624ac88a8914a23f3f743a5511d8aba1bc2800d0010d99446e0428083063a05e288cd0190fe6445e41c86cca22b) (ReplayFast.packedGroup 6 0xf441e583cf1bca37b42de8677092516f602c8015110204d41e88065079e3c1c6f6413580ca018c1e28cb3079a0f246588cad11c236c42de9183196a134c09a8ec9124504d603280630a5e32ca02cd2550b82220400a805900ca32841e583cf1bc5033e2bc84cc802b325c4318135002a423c37083c50a9604741e280cf01821b842a6849f099a15ec0dc4db58ac212642574d05892a141a672c1c11a09325e92a83c510c636c4846490f8b6e167a483c4a90d41218e09a814d10c523866da80d3019e01a4032927a90c704d40a78063110204d408e80cf0182218c67b83c71a0606f40db85cb0b8a16fc26791831a0e136c48783651dfa241a431c0cf018201640de48318d2e1a7c1804059878a36c489f4015826a018c00a8059029a053c6714059802a2204032806319520f446ec4015826a018c4408065002a32a41e788631bad005609a8881019e0304031814d00b2005426d8ce5087b16ec0de405980c622041e29265078e20c4670401580c604d40a6886319c247f40318135029a10f464b80831bd2019c6648509023a22041e280cf018201640108015089a038c2ff9029072e104492a81b70b76477429f817119ca23844918099033a1b4c3918841100a1eac1368279068110f61e280cf018210f26f4c063026a05341e280cf018200ec0208c9719ba10f621e86f1195f17240de443d8042005421e8e509103220409a8caf029a01a403281531bd139d634d864c9ca312fc1ca4e2589be1fb489a443b887642b2657c13524aa01a40318caf19fa17246f38e1d8aee1bc26f3c0cf018206da6d9c6c9060132be031806900ca053c6574db1804200542b98e2499f31a6c2664ca38a9a152c2bc849f099932860328063195a0f1c6584c9f8d8a141a48dc247013504d609a8881a11e495243ec577227d1c4e38986d290c7170492a48318b8e20c21d0c69f0d32141a0e5c1cb19be0f5c74641cb87a20f2466e4135826a0f14010801f002a072c2ba85770ae60e541d0813110c51c3635786cc8743007c00a813100d2018c1d08ca107ae36c21d0c3d10792327a0e5c3a1026a072c2c09183078a034c060849308721c3492b886380d2018c6528db7079636ca386c135078a0e8406980c109261bbc93c43a1826a328c1d080cf0182062c0dc43a1803e00542bb8573026104d60e585812306019c032806321b242b467c8ca3026a1c3422c83a119b2340c6598cd101d209b426d8863058648a46638fa10382087c10482cf05a63e5c67743a18e1a16048c183c509a6495c8c183a08e1b01a403185812306019467d8cfd195e169c26a891b0743173436e852f124504d667c8581230601a4032813511020e841ec8de71cea135443e43a180d222040328ec11cee37a4073844f04da0674161870d006e033c060806900b206dc0b881891b0e020c1239032826b33e42c0918300ce019422c83d1079e395c6f68e7b0586067426d80e5044638a4431806d038248fc1d0813490fb088c43e4db5878a495a651c069194638746db83d91b6938761e883cf1b79328e03480631946328267cc0691c3a33e41e88dbf879e3a6a67cce970b630f6474a41cb878a072c92a85b119f236fc1e783cb07a23b0c7288ebd0b663ae2761d13f24a93aee0e3884a9b7f072c92a85b119f21c0403480651b7e3aec1ec81511bcd3aee03483c51d820f5475d8eb48eaf09cc3ab4dbf99f249540e585b10b7a36fa75bc22f1db136fe1e280691d8a0f5c1ec8eb71d8636fc8564cf98b6249540e583c500d2018c67c925d19fa33ec1e991d519e5497603183c524ba340c1e391d519ed497603183c5079a0f2467a91d58e023aea8b3c7171ff13aee3788e51804200542628e258aea0e5270ec06900c6337c67183cd19c133e692a81cb0b6216f467c4da5848e3f5a682c21f247d33e61e2806900c6341c67f83cd0792341467c8da51b7f008400a8439098a0e526d2c06300d233fc68383cd215a34122d8d2550b82369492a81cb078a018c01080150b6236fc68283c719f2130c1ca870124e936fe2dd92548b633694031806924aa16c467f45b98ac247522d8c5b90b621bc26d2d2551b4a0f2c1ea8dbf0b8317048564dbf80d216ec7614da5839649541e28021003e00546d284c3072a04c42e48efc9b4b01a46d283cf0b763ada6d2c5c70b763aea6d0c2211c39329e36691671069220603480671ca64974728470d9c4e0f6471241cb8e1a072c0348063194249f4653470d839601a40318ca10e1a36d41ec8db70b7636e2386c069039636e42de927d0396018c0348ca100ce368433d88811b49072e0e5927d0e1a329a440c2231101329e03988808e1b072c1e883cf0e1a37042e38dbe8e1b16fc2dd8dbc8397018c653925500c649fa0e4c1cb03921c32940c6cd0e1a20d293fc5bb0b7e328e65283cd194549f62d19254a4f7167427f52798af249d293bc69b0d2a140a93ac01f002a3bf4098413584da01643998fa1026a0822939c5d10be149262bc91468cef19dc924527187963a42814c021002a40a2937c6ab0de949b60548446a4d70c947c044b98972150a812c57b2049100e1a58402a4d3497c66f52678ace16aa81ac011000640d28fbc65723ed49960318cdca4c7157c7ea526186d2337209ac137026a1c1a92fc3cf07aa3a32885d10b01314976034806700c60f341ec8ccea4b7))) (q (q (ReplayFast.packedGroup 6 0x81430553658fe64d929c5c7410f494e2687983c2a70f047428484b09ea7056c7a953858a5614545fa53838a4a143c6015381a43a12da9bfc52b17fd44663579118a55b158424c82cb0c020474956537d81ae124a9bdc2991d994de62528efe86bf12941d8835ea3db47b43ee537786364bd697a86eca6eb1294350537386063df29b8cf510aa94dbe09481fb05953d761b284770a3a3d746da47f38fe61f846da536da6c64dae0288190a6d31acc602535d8532493a822c81920891c0e38187af06e14be697c935ca6cf0d9497f536589323ba29b1c19126c303b4057535f803600b41ca535da6ba15a42af8c1ea6bb30842b18c4ea2eb17648ba51c189324702941c57d014a4a0a9adc5210a4a30529accb450a3a2c6a259c71309653c0e7ff8f02a6af159c2b08c78a6a74d4c5e2535585320cf29a9c52917494d46595852316294d3e2b3856117ad4d361e78a3ca533159c94c4f538ac23d4a9a5c55f18a94d262a584c6a68f146c2978c02a1f3023487c53458d9a1ac43578b00a687064407681bca6831abc3588b32a67f3cac064859ca49b493437b533d8b1e49ba99dc49f0a6a131a99cc5870a26329a99bc15b0ab14b1e24e92c6a66b20643d18342a667161c7c353318ad605da961c58525854cbe99785630abe30f2997cc790ad230da996cb3f064e2f72995c6c70bca1a82994c58f0b0a31ba993d32718f215944ec53278abe15ac4e9531d8d361a5c98e532588ee16a2991d3231772158c5eb53238abe15a45db53218abe252a98fc9990abe266a98ec2130c614c6e2c78c6aa63301541cb53178d46476298ac6c50d413dd63a88f74a6274c4c4dc856913b14c4e2b8856b18793dbe7b7833ea61f4c3c2b4856b136d4c462b8894ca61f30e42b889d4a61b015c02984cca6170a6478053098cba0a5433f4f459e8a1b4a983c657103147a68f4880ea60b19541b5915ca60714741b484aea603015c1cc52ff8932457297ec36b22c14bee244926ca5f315842b6856718614bc62ba92f0a5b34b6440752a58ada2072779c5d10d5a3bca3f6c8030fda1f9435a84970b0e4a9297bc6c705f94bd63d59012a2bb1a9c8ae52f3812605f23a2c7e70e8a0562978c48b0b994bbe35686cea5db013c059435d86b60d72975c6350c7e305a974ceed04a51f4e04a88470fa610aa973c6010c760e52972d2e525ce26c42b489bea5cf15ac2b88c20a5cb15b42b3856f13694b8e02780aca5c327142b88c26a5bf2ecc2b88994a5bb0c9c19f52db852a0982778cef10da54b663f284b6a5af45848a152d586420cf2969c45f08d619fa968c09304cd4b3e32a85bca59b3c9c2f952cb852219fa964c6c50c614b1e2c78552a58b1ad42c78fd4a22f445c2d552c38b0e3192481c01512054b061939288a57f03dc03d51278a3e449c36952bd80523e3a95dc4a5005d407680e86cca5731adc19386f6a56f1a1c36651278afa20dc41f87df1006449a95acf5522294ace25a92b18fca203a77ccef922294a1e943885aa55f1a6c34a84fca55b0d8425a51338a3a44cc95352ab843e182a954c5850b0e3112953c49907113d3e24c83890d563d3a952c4af09be0f1c2d452a3894e1a827a9c499222a3d4c25752a18b1e31b294fc4a7027e453a94ec0e90e554a6e09086d09e9f3d3c36752998a3e12da94bc0d503794a567a186d28e2f1c5c36652938b0e16aa948c325173d0346068802ea51f121c2a085cca51b015c223528b8706111a944d1251db94a1e41c8ff8a50b068406d5283871e111a93fc81922b123de00a88f6a4fb081480a5203a01e1bda8f0c56f240542660739098885b15c421651db8a5a487a8b4c6b722d13ebe0cb8fae8edf065c3b7509781e601fa6a3d1db1a8d0a8e07482a28f7706743dd4ded863237b248dc0f9212d00f601e891a82cb06640b251a188b6468285bc0e3216d46661419198a34b069c8d2515b893a456a89bc55f226d20ee13b883a9067018441945ad8abe16b289ac57323c107660ec91349cef015c73b527b835a32d20b4c1ad02d149b62be926ca4f3068c0a25239822248e2203c28f080d49d61938f68a243159c890482581be2092932c1ad1bad47c637f91f0a15701348554ef5850e3bd292ec55f0ad2242292bc6070e09490614580daa47f11b4273910ea44f021404484950ab2249a912c53d0b99488641c86cea42f073c10a52158a7e1b8a8fec533098d47560f486572271460e140821aa2af08a489c88090ec944d616f8218a06b073c10c4705a06a1c12898c47103661672883c1c7244940ce8ab831506322652814c3150632265a7cfc5610ade15b44d94f978ae613227c1c6c90d8e0efa773c36b06d228ba761cc6106d6310a746c4f11dcd03ae07591069cef095c2ff8e5183a207f26f6c5651f0537a62f2802e994f1aac6534de38c3248c26ebc1191f1d36c6079924090a3068c4284cb588d21672658c1111f3d32b62f3840d0c9532860c18168992f03e40db887d0379248e159922691c30a0410b488180a202aa3d8c3d3083e00fc071844d068e220491b87b71fa61ec43ec836f0a4211e2440c3d3083e00fc071850f0a2a0dbc8988478820b021408281950e0d218e28785150a36316a33bc6550be116f635685d1242e1b3a09ac5d1242a1ffa069c6551de501663039220802b034c0608065078a220400a8059026a) (ReplayFast.packedGroup 6 0x492c8c64e9f8aee03e481781bc917308145ed40218afa15dc2bd855d0dde176c85b946527fe07cca27946908020244207865d00424f9436988410f563a7c943945528a60acc9b39013117228529f2c6d3106e1fc49f253ff8bb6516ca2f8600a6ab012c03c532da2624be47ae9355265a0c94159936727fd4d5618d940f10b2217c3f887ab26aa294c9538a60a8d319fc3268493018a08e29f2c6a327ca3d3c18b927f0cb22ee45db92a717654df6061937c835306a40a254639cca35b41238e1aa16f518c85b54678ce244f285bc5db0c0219c489e864d069e09fc20780c70551376601f90b69b57338c6d5814d1bb1519633392d32279518e8c88e798bb63956338864c9a03395468082231cf151861a7802ea8bf0d3c969840e96bf2d7c5b2852316fd2d7e28f8b5ea8bb0d3c300545ba27a176ca1d9459803600b49735417949a081462c4f5d95862b6456594171eb94fee1ad840ea6f30bf417c81af02894be656f831b25f14d469a8852928954d9e9bc9210a5f34be461e8c1518b631e432c9366a65b44c497c932d064e2d142c293faa88b0c6ca225379a87a4de27aecf5d1571515e18d93549cd7338c73582231c81027e43e809ea78f030c9e354518cba19322a7c797105a153c18754358952043c1635361851a085a508c46d077922e62c390131421059e0b381a30235027e9b088b9286a176c300804f289e514404f81f31dfa19b4326929704713d3e54e8aa31e9e2a82a2ac315064a0cfaa29ca91151e3d3c5455451815e031c207544f8bb644f432881d128754846159921090a7214c17b544d8bba00b42068cd4a6c350d49b0857d081a42b421f5361917200749b04ee5960616145824e9f8d563fe477286f4917321f4a2680a301163a7c34e85df03ee0b2c09188b9005d3a7ea1a93de9d3b3a1c74e86f31d3d5136a1a85dd27bd4ffea1493fea8972c3c58a851f16355026a048daea8933bfca1b9448a83b1b1ca1586a0a807500ca0e544982460b1aa23c32515d150a65ce8587171d491632c825493ef0d3491949f5a85227d44fb4cd5a87644f2660ccd51982491470453478a5a4d1aa22c29904992d7e2948b5e9cc739c470f823d1cc5510e5e583251709510617e943f822a1a82a1ec6c9254550ee3288669047150e6091802e9d9720dc41e87970f8a24045438a9515222a347658a88a86b17fca1a5437856a0adc017543583125052a10c37d284150ae15c942aa86719b4378543185c21a82a17c0d7077950b627784e50d414f569ea935aa82f2b7c2c28ad899ab505c66a542b857600ba508ca5b14224f845115429864e0cb45045427851e085aa12c5270a5a2fe2a11cba1064a2fa2a10c12d2831502e2b4940aa83f069c9a1541d96b60cb4585540b88ee16ba9bfc58718d14aa6954940aa6b74d6c9bf8c5aa8370c9418a86f9201e0c42a0cd20505960ad40175417844a087c664541186460c5494448d5825a0b3245cc015120623fc46a88b927b70c9418a91daa7b34f6c9ec53ed8d92129c15d86a08deb1bdca0886f4824b15ec76d802f024a1322898d2f927da2f8a6d9d1310b3a165c0d88db2a82b0b3416582b30609504e0fb8266a8234ae41928af30b0a2bc2a07c6fb233631fc2c28c84a81b02a48f354018d3e0be2901c325062a480c1884aef864a2bba9acd35916614d4e9a98bb1179614745f15353a6a6148c28f8baa96934ae4a0086b31691500695c94010ded4fb69fe93eca81350246ef4ed7864a3b5aa05cc470b1e313aa04c14d19dd4e16290938494ab161c2c28a5499ab38c49228cd4a80f06343785405969e0cb457f5403864e50061928af8a7ff2e145cb8b79173a3d745b553fd97ba16145f153fb967e2c9c5988b1b1eba2d129fcc78f10b53b262bb8ec8a7ef043408786a0a7931aac9e453f58afa11129f9d397081d4fc615693ef840a3d029f6cbbf17ba2f2c7ae8bb0a7d7044c28153e9838e1dba9f3ca67040a32129f2cb5516a63d3c5a753e38ac64b129f0c32520ad4f7e0fb8600a50f4a1c93753dda7be14949ee53df978214645d253d9a7b22f2a9edc52727b54f762878ba6a7b7146c5e053d1a7a214942878c06a7b3143c5ea53d78dfe3dea9eac5270a5e2ab29e9c51b0a5e2aba9e8cc4d0a322ffa86dc50321b613f29e7cf9107fd4f0e1a683be9cff18fc1824e738b1e12747a44e2d86d64f0a711ce731c45365673f8d95048e38b29e6c63523514dc69b8882aa7970c1416253c98d6a1adc59c4ff78d6a163c24e8ff70de94f1e06385a0a78b4f142b08563184d4f1662a856d186d4f0e1b48bf2a78318dc79153bf8af61322635c51b18d537a636286a10bc7178c6f4508186fe42029dec527158d47d62b0849923ea0b2a9ddc37909994ee602b83971fe700b40fe44e19fe613829dbc6910aa91c5e35587169de33bc42f953b59fe2475c42d53b3899a0d842fc535d86364d7288cc51322314ec62999146a75f015c85353ad8ef21e8a9d5c4a50bc64c52958d2b11b694e763ef939ca37f46fc36953a981d209c47eb53a7860a0b1a824c31b209246325f6c36b06d22fb29d2c32706794e8e35a849d0b1e3fdc37c53a1853229329cfc535228d4e761b58db4926b24d437c539b80a641ca9cccf5b1b694e5e2be9150a72b0c6c1a15393829a374a841c58521054e46129877f10214e3e2909364a71b)) (q (ReplayFast.packedGroup 6 0xb12899d133005d4a0e2389282a9830cb435891c3a7ea470c7fc54bf86ca15b4a5ec65525ad4fd610293f4a4df161493744e18d6a138437c54bba3ba15cc29894b980aa131aa5bc32d055a0c32714c5e11c5152d62bd84cca3fb127c8fe54b38cca363aa00c69728012c265ac832d1611495e22d9256a963037c03a54af88c20f027b8ced906463dc2a56c579099d52ae07d85cca9531a9c2b78818836306c42d054a7803a01eaa52c027072d528e8d78238a94311a4916549f83ae417aa4ec353072d526e30a86a0a92f0064a4b5499855a0c3a6c2c1b1029134de04380851a6d1e06228845b1b090a8e13887810545525e0158396a92b114412393a8935726ac2c289a8a927075c1438214a923518410d811501aa050aa47c1a3268506a608881a8a91b03cc0de548b88ce0d541e15489801a004442554878212051aa42c28f04351e16072878500e9520e225847aa76b144c9da54818ae6123c3809224a8ff15bc09084b6a37f125c28691bea8fb04b47be51bba3761be23a2c745096d51ee234840ea8f30c7496e54778d3e1a6428054759596148456f53bd8a5a4ef2a39c579088d4b4e96986670c9551c619081ff05f151be2538502a8db0c6440c546b8d460c642b8927ea3b31a8c2b8831d23b151a602b84a8a8cb3d542aa47118d6e1c447b44fc98342023407d8fc8808703a423d40138692010c009472f80b61cbaa30cf89043121de047808b04be21daa2ec62121bd516e22684d7246d5166047828701b5514e229834b074d077e11c81df0c9505a60888168a1470674851544f8bb61932a26c0e500e9512635a87111fe150f67d08210a84315a440c540f9d16181c74153ff8802192a9fac2ad05ad4f963cb830c9e4f3c9c33b537f8ace147c88b53759992181c66f536f855a0c8c16b53598cea099a9a8c62d284d4cc618e9330a51f15d494751ad8abe46b2151c27105454d3605493f4a10315e4840403d81c200f2983c10924f143be0cb90eea5ff1a9498349318b5224c437c52e78ac61e2295ec1e324093cfe02a8f3f02614a8e02a8394a52f078c2fc5125a24a1b3a7abc565093204842588f571bd94a0e1429194a4b316147b452538c9a3bd43184445811602442225207827e47e62818a110a01474609f82fca26750aca1e51318d2e1a6408d4c638ac24bfa068c0cb01a118ae31586a0813f4d449ac4015813e005463181f704ce43662be90d898c7027c00a81f704ce318c86c4f5d87225082631c09f002a07dc47c82670af619c42fd913d18c650527a7c0c5252d3cb6994937f18f13c7e71b822119b5240e2ef945891ff08145de48f98bb61802469c6c926e91fce2c38ece85cf07eca2441258fe64a9a00ac633002900861599176802b0b9c284802111a604b48a3887d024a240c00a88ff0a2623e2469c2e710fa234a765c52d18413af633490b70cfd3a7603983dc85cf21f41738021013e04b40c881a124a618cc092c021025a43e474e8e5f013e04940c84e9d899a1a6c74e412583420e44a1081f328923bfc76d812502220c142a5904d0d920ef42ce85069d3b397c266860109463bfa72fc37d0942133272ecee30d021be2714c6650c99389e34586f89c271b149514d5d8dee2d2642f87ed8f565152173c2e71206008404f85db0de218cc5a48601215a19b40f9944f088e1fb43264b498042027c5a48e13289a44c41c786f108020244438842f286e15342ed86790cda17fc32682cb236e04749078d5d1c4e38a45298a3d14c24d5c8998a669c530a6492c8e349c4f331c70c8e0d1c4e38a4111934c9abb2f2c5d88be31aba2f72709ce13072a0d3ca27945a9c27436437881fb00aa4dbca2d82cd03220acc336927b1e3e0cc47094b498bb62a5c55489f315720c945a482b30a9a4dbc039807919de38460d28fb303792d265728a9715064fc43c687150f2e217c76c8b491c1f08bca284d959d7a3a8a6c9ce5b23f2383a6aed3572265351e95e823898c7180402a8d5c91ef064427ec1a11f1d13666a38e5d1ab2091c70844b3817e03240de42e78c660b9a254c09128c10b9e36988370fbe008437885db1eba027c856866d0c9a44f4047887109fa481c2239283195a0d842ff88f7286e153416582c502460c1479682cb023a1b4c41b87df227a10042ed8e5f09521a841738e9d1b26365495486f3255a12cc94c8ea709b2318a74ec6d310821eaca2994551e9d397e369883f0e8613fc099815489fb176c01086f10cda193489e86d31eba027c27e81f30fdb3d1c11c80d501b215342078f2d00563a747c791d089fb21c411786011aba0d8400d805526de3d1c16681910d3e1a640ad927b1e3e13f43f68e139b2636543798e1f1ce2091c6bd47ed907e3b2c3f64d5da8ba4b9a6a4cd491cbe35a41208e189a93352411e82471ab935266a4823f1c25364e7158d93048e39f2996c327064a29ba97cc325061d1fb654e8a9915462a7c3f68a9d0ace2a8a8c6c4630b3d44c689e866f088523ee2b385ae91ef23dc00a8db511f50aa605f80cb05513afe07c81bc9d7b3af43798ebea16f09fc142864c9ebb008486c4e9f84fe08e2010c57b0aee0084469d35326b63fe442087ab27aa149c8098a4d0a5228c2010c0210aee15f42bd855d0dde3a7c48185db28ca18cc89892f91eba215c33f865d216e4ffc192944f11a6100499650b7a81e) (q (ReplayFast.packedGroup 6 0x3c1084f358012002c928482181d209a414682891a22344ca9b953b1a1e1d5c79a8820aa5b0edca96551384d20a041418d111a32071c16994d184221cec915549f9a160bc468c429f84d608f414f543f822650faa2dc1431a1548d626884db038540de0ce8199206d467e1f58d20a2f30f3c1e88d210b6e348a8b9c44d0896114468e8d1f1a4e1864a4551719f9a45e28b6c19b1a2e0ba468550e784d209ac13682711a263444a4f8d26a0cb087c0e0826d01d211c42358d251a3e02242268061104655143de8fd31f421ee4104819d03320b3c81bcd0b220a34323dbc82300c234540748225006e01d438c87b51f6a1edc688826d038254cc1048d27059e11c42358d251a3e467ca29819d0332134468591711a191ede4118d1501d2089401b80750e421f6c38f87870e321ed422487b70c063c54693847108d6349468f808928a6134426d8d0b29a206a41788d0d1a32065ca894f159a2a08940748271236e0a7c11e8d128f6f112407490371a3e11ac69385898b1211fa3aac0f305b6323c4118225006e54ba0e1c14b1a1504160318d1104da03cc0308db11e12348c68d834720163c5403f8d0f00620fec0e0821f1a421134074945b020a1edc3de8d0d0eaa3e8410482cf05a634640e1916d1a25018e0248d27051e186c10b801b1e29012632e90e71a16018c0248d1480c7440468d845b20ca36c469192370f7a3e840798f3b00fe3c4c687801b00c60a0431b821680c7344413d8607038208441698fab1a3101260798f1301e63c2468d906508b6018c0248d0f246a34446d8807f1a460f141fd92371a421edc7e980e91f7e1f6423d847f1b76169c69281a708d251648b98d12a46b087c0f686070f7a3e8491a50e781e6551c8738d20aa8f068caa38c971a29551e693845b20ca03cc7848d1b068e208c1d38fd30fb211cc0d18db101d2010c691847f1b76168c2d38cb51a495516a29906589a236c469184d720c9550626895412a8a419668581a320c9551626884d709b6348caa1d1a51a49550626880d708e2349426984db1a46342c1fe81452a7f006403c552f81ce01d2849c0e908fd208e1e783cd078e323c6918f111a35208611e90928f8f54dc68881cf01d21f1c3ea88211fa61fec22d8061079e11fc2c48603236e46a4689828d235634640cd8d0b04321dd61748d168b130f3c22d8827206e0eb44118d1f0b1254bc692427784ee1dd2a9ec2e31a2d3aee0438ebaaa77087c1118d0f191e54e6a9b8f0d1a4154dea99900b191d54d6303845b1fa61d6c1d4801100b154ce074827b04460f3c92b5531885e346a7d2ccb11a2d0f9e000800b1f4906d61f3807a82d354c468c8197033634346858169036a49eaa98c193066954be226952f10421f1c7e987d50752010c1a384112942346aa97c271089a198a411c34b1a3e0d1c68d8005001a09c4074844d00c21cd439587db1046104433186030c0e3444a9794a11a4954be074847f04e2169c3798d231a323c441468c8f23521cbc1128d0ea9e344146868197109f0cc468c4781a9e20f148808d1b07de0fec68e87810c0e0d1c427883b059e3f9aa96c3bb2a5713dc8e7c6f31a4907b6303834708b60eba0e1c1c303d9185e30b91cea84b0f946f14eb9a84a33dc1e78eb8a84b0f1c1e58d02a6b74d6c2979424aa530b147be80530261549e293852d18ad18b6336862caa4b4a445f35523978e0c945c0552196122c1c1968b5696130c9c1928af495ef2c24193832515ed544627584e30d4134b69968a71065a2a12316c28f0c5a5444a45846f0c8634b410d551f960a0cb45aa4dc78ba21832696d21109c613c49fd8efd25e206ea694cd29048208f46964d299a5208fc6e35475a77a51d2a8ec4fb0d41546ea15914caa330504a8bc6c90a0154562be843e9b7754546dd841b1a41545620f84131a3d544e137872eaa234d440ed8650aa1f00741de550d88ba2012a85c0570735541ea83847aaa13104ca4195078fae1f2420254838826520aa82c72908f5540e8c194931c5154062e28856a9ff06b40b554fd8cb22062a7dc325064e2bcaa7cc6b31ab9511e193944684a719641294ff782be3fdaa7bc31d062a25fa9b4c6b526d153d632a8aaaa9e70c6c18e895a925724ac6da54f181ea01fa219c433294153be00d802d073153b624f93149e9b126409084b09dbb3b747a68ed8a9d71c0448a54e98af20e2c22254e78116023c13254e58a7a3e5a87cc7ed0dd93d567aa85588ca70244047865299a705346d44cbf819202fc0de857721f1325606580c90669324e045808f04c532466498cbf192208f464a4cbf847e090465f44d98116023c26c4cbd8122023c3284c93992632f41238cd299f315e41c58cf92281538ea7185650ac2260aa71c9870ade2df2a70d4e1172215ac4c354e18aca157c4c4531fa63e15ac2b28bd6a9bf11ac20754dd811e024485d54db84ca03bc0564d5d864a3572398c0f30e6108360e082210419536638a881a8143028413347af8f6a1eba885c0e328a6105c88554d78ba24732a6ac6b12249534e2968c58a9a3050c014821c854703a415154cf8d8e0c02a66c5e10c994e3635d938ca5b70c541918ed9067a08bc96d409d813a099aa65c4011b1d4fae9f590daa993139c79154c785f20bf40d79441242605128b0d161225d42a600d90a8a98b013405954c3856a) (ReplayFast.packedGroup 6 0x553a02cc84b0eb202f430b8d150502344402f81111a1a09fc68981c703620214315956f0e5a3c6c68e80590f0201bc6474f1b817a185c68a81110506346408980d900560f0c79e91ce9097044468680bd0c2e34541418d1904fe344c1858281105334440e3862b0e933efc11946178c2e344468b8113022a00a4174956d0431185e05e80c50032185c111953b191e20a468e4617aab2185c692845d0e92555a3e6d5590c0e3394a9c8d0e8e9306c402f81111a1a021431587b91fa61ccc7d081010e92347430380590ebe004416783af09a205223a4c1b102223434042862b017a036408a8113005618bc1e288488c5f414c3978603007255a230bc02b0c2e114422d8d211a3a13dc9954617aab2555c0d8805f02223434042862b0f7202f406c802b0202185c68e86072a6a1d7c1e882cf2142348a30bc4f707860eec30183c520a506c605e80d9018a04446868115022618ac015801f004602d40cc81971a4a346478d804923320a346938c8f1a2a344411186171a3a495c1e88d2309d206c230bc4f70c3a0f0a05ec0bd1a32040419c82e51a2d03960738d210092039464744fb889211bc238846b1a3a349427d8d1e817b18bc688805f02223434042862b032e212c6c280bd089211bc238846b0e6a34746928d1f0f9a13ee2a8834b081102f642581150226185c015884b017a36140888d0d0c5e344408981150046007c08080db21c2017c08084fb0d4219149f444fb89f2168205ec84b1b0a044468680850c56065c3178d1100be00ac08981150046007c08080db21c21cd43e680bd0e9203fc692951d1a3e15440b2830b1a26191435084090696347427d9236aa3b343402f864727d34fa468950e1a1c2349422c84551a3a347c321d2370c865472870c1010c4634742268d2121c2114c68f50e18922190c35084f90b3d188e27b9236817b212c6c281111a1a065c3178d1100be021408a81130c5600ac05e90e11a4a54ac226844b1a3a347c27b8623291554ae42581111a1a065c042862b0c5e344402f8d85017a008c00f81010892467e16d80daa1c3113c22c8d1d0c46467c9184d85803e008c08080dd01ce036c2328d209097007c01181011a4e212c06e80e701b6348423191ce9097349c0888d0d032e18bc688805f010a18ac82f956f0f723f4c6c284d12a56347430381ed23420ebc68d83c50022212c9aa8073191d36168e7956f0056438468e8d850c5e3444303805f02223434042862b032e1ccc7d082cf220e08443af8d13038254ec68791911a2955be089811108ba116c22b8d251a3a347c79e948aa0bf040482f86c50d8e052282fc11502261784350462f8eea417a313c6270c5e1a82ab6c1010292526e362949aaaab00a410b505f80520852315d56d04d200a410a956d0c56349c13e95548c5755b4134802920bd1896312862aaadb344413c8d1904d23e8a8c3c6450d4140ae81590929f4b06740cc819f1a1634347d28d189b7704040a2484580b6169c22780e7100a1f5442291871b7555ae0a28d0aaacf076c0eb864ca6570fac858531d85724c7499554d184f6136c30394d0aac7186c8d4556188a209f43dc555f88b6181c1d4544d84465132aaec4730202012407c843d07fd36ee07384731a3e36ec2258478aaa7040419b55518202325a11ec087047a3f5aa53c0f700fd4d467d0910682034d446478101078a55829a8c1012aba3484ab18d1d01ae0f5468d90df0c324d42080d55d1a42040422781a71a49461e20885048203557469080e7230e04046888193009206840d28c8f1a1a3464042827920a6088caa88d150ce2349a073c0e72aad461e30195631a3a461c64783ef2ac6347406b80c3294e0ef28c3c6032ac63474aae8d210202344402f819301ae557caa983bd10e20d3468f8089230e1caaaafc1011a2209e4aaf5553aace554aab4d0df1a35559eab183ed1a39558eab181a31a15559601c8d1aa18b0f1c8625563aaba348422681011a2201240d081a7034a323c6868d251a32039c26d8842aac3030c03f555f834a3462aaed5512ab719bc69340e581ca19ec68a4f71862a3dc2aacc0e52aaf01246475555aa7a3462aa4c621042d04060809351aaa2349a080d555039e075c6898101034206946868d19061619c46898d0f1a2a097c11e89e28203040468580c301aa4d446478f1300361dd410a53518202342c06a95511a4e345caa482e9242d040606a9557059e0124647955100e6349caa481a1034e073c8d481011a4a4d443018d1d2146136c22c873f0f7e0eb2aabc0c301aa085400d81cf1e26323caa895491a4d555606a905eaa93343c1129548aaa7068c8c254c988b6117422884571a3a34946908d1f07d25322aa8c1a51a32069c8e7554f8cf63482aa6d493010e344aaa5c2cf0429551e073872eaa833c4c647523788de0f0a83ac7db0e7d3f9e07c90749b63112c1a48404820b473c69340638de6349a024d54b1a3a012469395490092349c6d88d2300c611343378d2080c703cc7848d1b00c634440248d2721ce550491b81050f7a342c7d08fe7059e551aaa5c3ef212d551eaa381c10412087caa4c6711a29551e8058d0eaa8b0a3c69380d901aa1bcc2d08d24aa5b349c22880e90c0609a406c84d1076a54b4685805d0336494468882871a2646ac3fdc7fb0cc549460cd805d05a63cd43dc8fc50eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x343408c81170c5603fc01490a30e7e1efc0728fc5010e02240068d131a3e0ebc301821d0c920bcc35040e580520392031c1b11a2200a468c81c900c6556468a828101cb0394301821680c734641068d1d01fe016468581c9033a136c3158fc5045a018a0e4c1b11a220b3c02c820d0b0202f468681190052086410a8c9f2a8906c602c8d0b03620b4c1d18d188363072468a820d1a3a0a84693860703620164685819d09b618ac07f80e51e6a3f121d1c1c91a2a083468e82a11a4e181c0d88101207906c61068d1d00b2342c07f827f0506344c68c82d30362428a150c1c91a2a0164685819d041a347426d862b01fe04041428d85045a3f1416782a083930724aab41c18c0e54ec0e041c9aab20164685819d041a347426d862b044607043038d27039208b604380891a26191c68f41c980b2342c315819d1a2e083468e84db01fe3f148c282cf216507068899489075d02f605e81c11a4e007c0118101050a361482181c11a4e01646858195010a083468e805d0c561124235847108ca1cd468f8d251a421efc1a584db10460e9a05ec0591a1602f4688822d05a634641678d150392554a116cd150392083468e801f004604041168d1507463464aac81c11a4e01646858195010a083468e862b01fe3f1426884db1a4a11c485c43a3839255640e08d27017a344402c8d0b032a02141068d1d00ba18ac00f802302020e8c39688430f92134426d8d2509f64f1c06d43a3841a347400f8023020208b6224844d233d0726aac81c11a4e02f4688805902b644c4685820d1a3a040406c82910516346468982d30c4e11642268d251a4216847f584a71fc1070605e8d1100b2342c0ca8085041a3474315860708b607241168d152ab21f340e08c8f05a61d6468c422d839203641068d1d017a344430380591a16040413f82831a2634640e3951305a6534426884d70382349469180e7121e34820e4c20d1a3a02f4688860700b2342c08081c9045a0394150c2d3066e3462116c0591a1602f468881c105a634640e495528383083468e845b00b2342c0ca862b010a017439a87bf0e663e8405e8d110c0e1d7c108953b0022070468a83a91a1e0f140398f0b191d07261068d1d08b602f4688860700b2056c6858195010a017431580ff19120b3c15d811b092a039439987351f8a1d7c7d087bf09ba54ec1088011038207241d4876302c701cc11640e5841a347402c8d0b01fe007c011810101ba039c06d8d2108c6117c69287bb1a3d02f601480e5017a55644708d14817b056c072816300520a84143828d1a26346405e862685430394aaa4163841a347402c801f004600a4080844908b611646938d25051e087406d82bb0236129c9e340e580520394146953d042903960728d190c2a186c1d1820d1a3a349c22d805902b644c46858195010a18ac07f802b0032007c011802902023f1426884db09ae3494691954502c6345483690051a420aeca0e82fb1db61b842a483f32ab9058e02c8d0b1a32186c69386150746083468e845b032a18ac04280ff1f8a1344aa280290c4e344c0b182390476083468e845b00b2342c0ca808500ba18ac19282a082c7083468e80591a1602140ca80ff0c563f1426b8d2309b6349402e872d0e8e101c0b14627841a347402c8d0b010a065407f862b1f8a135c69184db1a4a01743968747219e101e0b8908887470b3ca49864c841b083402c8d0b026e0164685820d0c8634441698d190c4e323c20383a30c060b3c3158101066e1d6614182891a2a344caac82231d75190e31083a28c4f0fbca9f4407aaae083416780591a1600a408091852992349c2038d1105a63464148832e8c2f114430c8d26876734648be8d1281fb0164685801f0046040486680fd1a32412c1698d108747555c01583b307460ef21d9c20d059e0164685802901b2087468882d3109d083602c8d0b00ba18ac07f802b0c2e1124236846708c2349468f8d21033a022407387351f8a1f6c26884d51a4608341df83c507c6520c68d420d8c2e11b469280591a1611240ce84611a42039c07f862b08ce347c0448fc509aa348c268805d0e663e8406380190c060ecc03d8c8f1a2e18843708d110a961524883820f041a170c2518d130446343c2668e771a29185e00c86170c4e348432192bf191d190e3138d2102023f6c02c91848c4f00ac30b83bb0c4e34940248643191d189e073802b0c2e0ef430183bb094e134402c8d0b0c5603fc0ce844f1f8a021479a8d0d1a22045c31343a380b20e8a39dc73b00e91d26111944d0e77000c104464380b2188e27391848c2f01640248c8f07470fb48c241b18e76441a082c46d08de04120b2cfc5017b0b3c10c40598c5603fc0158111022604546868085017a06c402c8d27050a0a44145828f1a2a34646898d112ab20c2c02f905f074634743118d250c86347c0b284551f610e8e00c80bd018a0164693828f1a220a1468a87490516344c30b81c70c56082c7898c8f00be55640d881111a1a02143ac871b0e5a114c22683a31a3e3484a26859b2ac91d6605e80591a4e0a44088828b1a1a3464689830b051e20a23a4c2232a81185e05e80591a4e0a3c68881111a1a0a4468c828b1a260c2c0e3862b0e921d6202cc1b1017a04446868085022a044c31586171a2a0a0442580590f02187468e47819a22017c22d872d01ce) (ReplayFast.packedGroup 6 0x347c0cc834b1a4a408c0e487710f9608cc0b08408822f003408081951a1a19b465086f0816b00c468881c7010e11340248c8f079e137413682232ab2016c00681010f7242943ad84d1041204ecab54067806234440e38087089a012464783cf09ba09b4111955900b6003408080670f7242943ad84d103860822033c44d0092323c1e784dd006234441368223001a04040cd8d0b00ce08243b08fb50e325134002814509a243b2033c19b08d100c626e95590092323c11e8269051e0a1c6938d130c2e348422880311a3a0f3c14f8d0f0f8e019c301866280cf012464784dd2ab208f414782871a26185c69080311a3a0f3c14f8d0f052a040468b8117195e19fa018c0310c2e348411e828f1a4e036426e95590092323ca2e86211a3621c42248d1e806308f41478d2709ba185c69082871a26021c1468d1904d255640248c8f078a0a7c6878067006208b468e4031878a1144aac8049191e00c4301903505e640d40248c8f0072346c1f981191ef900c62c4803080cf012464784dd2ab208f413482871a260f1414f8d0f039e185c69080870196019c0068d17045a347405a83af0c3e0a12116c049191e1884203822d1a4902d668d8049191e137468b9559047a0a3c69382871a260f1414f8d0f0c2e348422880d900b60e7c1a383ff016a40d41748d0b05423f4c1d384d109b6550a05ac049191e016c00681010c06185441380b51fa60a8468546178092323c00681011a2e3f6c83c918489730fac68e429f806e089403a871f0f0e0a7a1d7c0670092323c00682251a1e345c0e7903505d60a12179d16d0e5d0a1615e9170847b019c26e95590092323c02d8101047a34847e58d1f01120a1468e82f308a60d2c112866f1a1e345c69391a91f76485c17482df05d609c430186151a32342c350819b0f723f4c1d483af10660f141e883cb09a234946918d1b22f21b8425c42f3847a3484033810108020bcc692846328b219bc32742f3847a34840248c8f05e60f4469181011fb50bce2298089047a348426e95590092323c3378d2704e20bcc385872f0c0600dc8d48d0e847b13740248c8f050a3474226823d0c06186c69382710b1200c41128d0f0f8e198a018d5590092323c22b8031000a00e401b88271a36343c3de85ff039e1e1c81381fc8b1311340248c8f079e556438c87210f6a1f6c2c4423d850a347426e82950092323c08091a91a1e00dc11284570e3e1e1c78a8217047a4862142c2850c42040423792188b33346427dc2d328b51376aa88d1488d30b3ca788d0a83870b3c16981c288cb09fc9234457879e54ba224c45707aa0d24a84440787ca346c1f68d23078a01246478fa510890e8e7c48216836300346dd40e7889a0f1c83440599a3a344402c8d0f0746349ca99955680b309b403080e70892031c00681012a6e349c23584711a3e3494044834b1046016439988050f723e8438c8fd3074e48d426982cf1a461cec87d8c8e80b30034080819d1a16012402c8c8f28a61ef43df8fa10e4206c439d43a3852a036408090650f6e323a11ecd2708e2349403080e70892073c0eb8d0f1a2609ac11e82f3a06e06740cf949e850b559caa4422d845a11b414283c309ee4612150c0e7051a0a1c1478d191a26349c0cd80872ac10a161168d2307b2039c1a2834d06aa346c68f844b2a1108b61f6916e841b00dc06e8075044a07b607c8d14839309b400681010e3a1d6c3a4918503630b3c0a14169aab211fa0b2c22304da556402d860307ce185c40241199a4609c4aac83d1022e3444a9d9256822f40d4174918481fb0fac43890e906b2192a05ec3d107ae34741f08d1a816b05140a184e509de50c2031c34d284901660068101218100361068d1d001a007e22c844d1a4a3c14690400d803e008c080800d1a4a02d405e8d2708e2036c16d80fd016a02f4693822d001a34940318119022e34441068d1d00b2342c02e862b003e008c02492831046323c68a90a502ca1ef43df8fa10e4204dc3a44165841a34744118023003e02f4693800d1a4a03f40248c8f00b2342c315805d023202d4031822d214a040423880db28a605a468f40fd817a349c08b8d11001a349400f802300924a0c64782231a2902f605a800d1a4a007c05e8d0d01fa345483d8d210232045c688862b041a3474303882323421fec3de40fd841a347408b8d11001a349405a801f004601248358c8f2a66348205ac119022e34441068d1d00b2342c31580b502ca349c30392511a320a0c1448d151a2654ec41087571a421d843df91a303da347c2cd8d1a816b036408c81171a220034692820d1a3a016468580ff016a039caac8d211a2a03f4142827f027a349c689873d0c0e4d420b2c119022e344402c8d0b0c5603fc148828b1a32344c0cd82d320b904661068d1d00b2342c26b8d2309a2045c688800d1a4a007c01180490b7606c46478d27023241ac69095331a2a41348ca411981b2469208bc16503920a3468c80bd1a1a046408b949b2a8905960068d2503920a1c68980870c560a0468a955900b2342c1468d190336036407f8029020241640b241c9817a343408c802b0032007c0118029042a085c30a941c836311c48d240e588d21662031c01f0046040406e80e701b6118c690400d805206c46888063051a552c0d88d1100c60a3402c8d0b033a083468e84db017a)) (q (ReplayFast.packedGroup 6 0xc68781d128d2346c03380090e323ed403492171a2101a6169820880cf00c40628049191e088c10a8d10801300c40248c8f017a0b6a001c001000a342c68c8049191e08940018d1105a621e2001d54d000334640008d110006019c68d800d010e344c0eb80891a3e00c406094691a1e002416780051a16031c0248c8f2aa234548c280650e321cdc91184d1221e34748518d250b760392032c031018e0192033c03103da000c0448d1f010e344c01882db00d21ed40eb8031018a46dcaa4806680d3012464783d50062031c3ea91b71a2e185436382df0d42010c20893fa80070014685819b006203740628049191e016c40287b90e323f4c00895510006345468d80bd044a343c91791a900cf347430180e680070014685819b0092323c02d803101ba201438c80c7018202fc00695511a2a345c16f82eb0006343c032c75528ba3472001c1cf22e1000616780051a1634640cd803101ba031c0248c8f230a0b6c07c8d15044601940338d1b221e34741e780030002002c872944c80cf00e405e83d50e5e1c640058fb50411019600281ff0d920acc1804005806203e40d880051a3a13b46918049191e01941ec801180223482032c1b1000a347427b8d2509da348c0248c8f1a2a019c688803101ba07243ec80111a42113c2d3847e802303ec01840059a2a019c688826d0092323c11181b109a2001438c87b51f6a019403480b5041600441d540698362134400287190f6a019468a80671a2209b40248c8f04463ed40068d21089a0e9c0088209059e3ff2032c0050e32019c68881b109a2012464783cf07a2348469180b509d201946924005801a04040a18049191e34540338d11044606c4268803101ba030405f800d059e1b240028d2509e613a469183d1041a01d4687803902c23c948b88d1a800b09b40248c8f044600c422c82db1046115c3a4800521da1d82033c00d02021dd40a1406588b21ed40188049191e0eb41e782da80b3144c28f8bc0806301a40248c8f020200c4685819d1a4a10f48c24031836201a402c8d1d0092323c0188d0b033a188c692403180ce348403280591a3a00c468884dd0092323c27684f71a4634941ec85a703921f640b4406980ce348403280591a3a01a426e80311a2209b40248c8f0446556400681010232344c0828d1b00720f5405e872f0e3202240058fb51a3e082423382cf22fa1662082c1191a26023c0338d2100ca016468e806909ba00c4688826d0092323c111955900b604041a681050f72022468f846722fa036c68c828b022e180ca9683e7078a3c8a08bc0591a3a022468f846721bd041608c8d13011e019c69080591a3a01a426e8101022e04141de917d01b60eec68c828b2a59041608c8d130202041481f8d18820b01640828d1c8233019c690806500b2347426e80311a2209b40248c8f0446556402d8101010e071c75d91ab0f72180c3b9871d017a346c1a6811724620ef469380d9054608cc192909d1a31045e0248c8f09ba00c4688822300ce348438e80bd1a36016468e83c507c6072205ec03907aa54ba033c66f00b2347423080690092323c26e80311a22088c08080bd02ca45f468980670f961d6c08c8f9a80cf045c02c8d1d08c2070430183bd068a019c68f8065080a104478390ae8383349c02c8d1d08c2040403480bd02ca45f468980311a22019426e826d0092323c11190bf0ead02f60338d1f0112016468e846100ca01a426e80311a2209b40248c8f0446556408080bd1d7607041d940bd89ba00c4688826d2ab2019c68f80890092323c03280591a3a1184111862f0202180c05e8fdb1a45070603284dd006234441368049191e088caac800d02021d7c16784fa82cb346423081010336067c6858d2509ee16fc2cf411780b212e2033c0591a3a019c02c8d1d0c060fac08b8d1900b23474791806509ba55640188d1104da13449288d0b09ea0d54230884902c30034080814305c2345a08bc0591a3a1184034810122fa0fac714887080cf0fac43840658092323c032918500b2347403481012992349c0338d25089e11546908d1f07d23f2c335887080cf532469380591a3a48fc2738d1b00ce34841f480bb8c32464a033c049191e00e405d80591a3a13740188d110446112c1ea952f1a3e1c640b2948a80cb016468e800d0202051427b8d25089e1174aad8d2080b3003408080590176019202cc00d0202045c167945b00ce012464784dd00623444111826d00b2348405a95590e0a04040ce8d2522f206f208cc2cf001a040409b945a822f01646908049191e13740188d1104da088c05a866f1a4e42fc1074067801a0404032c0652182019a05ac6072ab5019e05a845308b2347c0338d24816b016469084dd0062344413695590382556a033c0591a42118c0248c8f00ce0f141e591792a62124a033c0591a4213740188d1104da012464782232ab2495caad406580b23484aad8049191e13740188d111a160164690826d04465564080925708b607041e884d109b6348c69285b7231901661cf84dd006234441368049191e088caac81012a6601641e7844d1a4e019c689808f0516036c0328d0b022e2184001c05b0f721cbc852875b000604ec1044067806234440248c8f09ba088c136844d079e54cc693839f00b200340e380671a320a4405a81171a16437404680911a1a) (q (ReplayFast.packedGroup 6 0x344e03090ee9a230aeca204d0f88e236ca686c4512751342e18a92f88ee71dcc9e84d098ac24702604c34d06ae1332600cc010b0e302267ec64b0ca211bc9204cfb81da443266bc0531ee532be0708da487a706ac8be4117822e3ae41e883cd079233d208bc117195e0f5c1e98cfa995f3acc1ec8cf2822f045c75a4ca9a4d23a52650c6950d3a0eb264fc70125e1326e146821a991f401c2fc4c898ad20dac28f9160988f14b494a8f86900314a431187ff1002202441c92b7241911264238c630fee11242a94bfba012190a5fac5a90aa611cc20095149263161c4984b338f1e0b5a381c5870f991af635e83a50ba2081430645d78ba2175c3814aab8d764fd24d4c3ed1bc51d160908744921f161c1968fd48e1b3fec386490d8af647f2470c1330a0d2256357937e90c7005432048618a42499a427c21303c1212e34782d6908b0ab47ac48438a7e1322419c53f028a042408a8f96905315940af9370904f15b497e48238d4649fa410c5d127191d663ac88ee8fcb4874a2a47d38ade04848df47cda4ea492ca3c47c78a4652fa08bc1171d811eee40487df0be61b9c8e947b790a6050a3dac31f012a15c477682548f0f1a943538bfa8f0307dca0a47758c7600523b9c52f0a36149c5fa4761a70a4e0c5fc8519188d1d7e0438fe48b3316646948d2a8eb33c0c2e647558bb24c523a3c5030212436a349c7490d251ce617d82fd051a0e8a349c74714e61a4c90789e7155a1b8431a8ab7040a1ce455794870a1e04ec6e48cb31b9e08948c18dd28e7318e455a8635156e174453986bb0e8e279c10286930dc21b649078aad0e72225c44a8755003600a401684dd07321d6410d81db01aa03640a183bd075613fc5438d2d092a160415691ba8eb34e5c555836b199a393c0a88ffd1b991d5631a86930dc21b6415f8897112a08643aa8123025200bc08790f321b51d563a386930db20afc31c8a7313ce18d455b8205241e117c55a8a99155a06ec25c82db1e962aac3aa836b1c1608946664693858a279c3498aaf241e1b0431a869f0d3a0ad4a308cc11d3e3952349ca73150e0ab437e8747155a047439c84970d7a0b1434c86e30a1218e431a8ab5156e174434987e509621d5e2ae91508eab29cc19883271c66335c1108e168e930c0c8714747825a256c08e86fd0e7a14fc7bd8a7315622a64543873f82be0c641918ded223e526239ec12d03751cee16286990dc51ce63528ab50d4618e455c47378d3e12842518eff11f212f416546db8db61bc2399c5d1053d1cb62c28f868e3f0acc9b347199ebe0b5a385c2ad10591c1640b938c8ceb113423d466b8b9e1a1c8f2864c8cc71b4c3f688408c8714b4369462f864a3fc2315c6290ca1189e15986a08c4715a4992461f8cea1bc223ac52908ea162c7a246178c3652122dfcf8110b21e5c3f893b7061d16de2db8959062a255a2dbc31b062e25f2234c31f06322a5a1cec6a70739116e22d8469148916660498d291b8a091c6e84589812608fc6c944fba1e60eea26ec01b005204c225cc0c521a911a68d9845b06ca28e2231c1290246178a22fc0552179116e77391b2816303b4058445588be103a224c41308323b3a21ec053009e0642087c10f257510269fa94d92719101e37e8f8a880b44b49ef43e9863244ec6f643e781da0ece02680ac875f0adc0a343ada1e60efa080c10122ca0b2a1d5d4370d410e9e5778b00871b196432a8ad6868b157c2c2890d0aa90bce0168239051632b2170c029003207f216fc57922a10b6e3808eea85a70c8ca6a42a38cd2430a150d43705950a7e1b58676850f0e34067423d8dde111a119c1f5045b04a4165421585660b148a681f5027e00ba107c33f0f5615c4376420d8da605543a1883e84172d4c18c899884130c7418a898683db15bc4d441c390c6070c293852d188d072629394d28387218c63788630a4231320e0cc670b0e31da0d8cdab036236640a98ca8836305440a78c9a82d31a5c34f82fa82cb509c326416181aa085a08ccd071a121bcc67741179d720f5467e4105a27a5274325410186fa0e44262941881cf0c7c32c87d281830c7c32c80950ae24ba2036c37f2959019632e944e8063019436286bf0d2e00c4096857b0d2e13241f994b4806315ec096803080cb019406080b500ca0304362806d0a4e1b4c42087ab01cb51545e740c18d8a019403686c51712149c36980650182163c5c840c1892e20d43f486a91e9102d619682ad0276146c8e2406d988e313c28d86a90da620d43f48e7280d30c9ca2b406785960d8494b40658d8e1b145998b0529f6459c2c78b3a809315ec9a440318a96132200fc49706d615b4257401186364bfa007c1f5025e0b2a006c02f1db60de4a5a400ba6ae4d2c62d40098d3a1a5417c4005889e067c40240038522465a000c001006203e48738d1480030004008844f1a4a007c68e80050092323c3119172800300047d98030800300c40f680010092323c00182250446019c68781cf1a21000e01880dd0092323c02d80051a1634640cd80030f721d6c39c88050e32031c0048d1b00163444169875f0e9201a4008860300da003c22b92231a3a134484f400b800200146858d1903360124647805b0062037400188050e32002468d80c5242e01946874003800234640028d0b00620314060800d010e02240058d131a3e) (ReplayFast.packedGroup 6 0x45e46c751cd8d4a473290bd0f3109147fe0f48ef2a3e7015c76d470d8a261c3288cc15f223147ae3f78558a3d32c6c28d8b10a3cb127c6f451e19db613228b7c97f0aca2d8a74cc4cd213e128c25081f503de00ba748d4f722de2d2a308c61b0c22531a747c1a3029135be06380d7036d15462bd84c9094623da201c5510805106e20d8e8f082e104c6b74e8f9d1e107c6b8441b9ae63a6420d8e90a0bb15ec26484cf0946128427e905ca39f13348e7904aa3af07bc76d51cf893e152a422c323247a211282ed05d072d47160d29342a38706a4a4750eda1da2d2c18d8a86a3834414a474ecd825a3b328d9d0d506013c6e34d869f1e3546ae12389e69d9b1a7c9d34de789ba0b2a3b5c1e923aa0a64408876b1d99234e6f388d2a007379c80144d59bce1352760cde71d81335e6f38cd69ba7379c6e94cfd9bce33f239bcde70e6d0f4e6f383d28c57379c31542a19bce0a82202cde7080908566f38214821f379c08745e39bce178a6f4cde71bd1118e6f384628203379c08043ab9bce0eaa151cde705453f2e6f38fcaa2e3379c8b842859bce0a128d1cde728d1000e6f38002801b379c00651a19bce5072896cde72259467e6f392828953379c25442e79bce0b9a38fcde70e3d46666f394369ebb379c7ae51979bce50628cacde728550dde6f38376a327379c8ca518d9bce4662828cde720a140c66f390309dff379c77f40db9bce036a017cde7005d3b6e6f38edaa30b0c741a1420f863a083a386c5830e1945f6a798991063e2a628bccf230c6145ce9f28836a2df0c5418c8990a2db195ca7a51618ade15b44d14fc99bce02a4936934d1f920642644c56d06d63224343868923d219da897c827225d450e29390eea277081438c513396be2daa898c4012965447e054934d0322100499b51138bc2494a0f6c56103d9441e7bd938726e543ee0548264a1df209c8a150ed862e0c5454c40b3816647fc02788f89c5b2ffc7168c18a1cf0d3c1cb50e58d4218a66f386289edb0dac5d24ddb9eda376a870cf770b5d0de61bc8792a06f379c09494388907379c054906d054a0a9c2be8191206e120c205940ca1af04240a250d5a87e0512679cccd0c0e33ca78bc27b1e2d433e1a3836ea19b15cc2a450c58caa4b9a7fdcffb0c85427e84f82caa18704b4891869f2969430609691230d3e1322715ce2b1a0e088472c50bf8de60b5a852d0a5059542e635585711f35429634f8f96a1471bbc33f4c91a726369a2cccc911a9205442cc50a18cae412284fc69f09994276096904a9bc3089410f8cca886310c46f050898d3e448a83dc315104541e634685f4a0db02a41334c898caa3222793c6550ba23c9a835c12d23e652d2834c701091e19fa7facff50b71419e2b992248baf15cc2e645d58baa175a832c22519a1377e2188dde9bcf495443e8de6a0bf144c2c3870ca0bb01549b55059862e0c644b4505580ae43fa829c64b0ca20a2ca51504b8af6133a821cea70c0e392281ec323238540ee20b8824a06f0234942502798fa1614641502388ce4fea804c99102be2ea2803c7010cfd34fe04180891a7d40160af93a2a0071b2428192770d3e13527f2c6a50d4e317a394c44b082e11e4394809a9fc31b2c0e14eaf8a7a3aa62b984ce91a73b6c26644d591a644ca218c43109b6135475344319d52135c757435b88621bc2010c35b00413f16193831d1fbd1eb601d81730f593efe228847e9f77069c2e64fb78dfe14e42e64fb5891e4f3a7d8c56926213e96248867e8463071c13982309f4317a411b864c99a7334c66d4f9d80ea347401a80009f371a8c8014f89810a3e727c2cbf1184a0da461f4f1781be495a719ce331e2d3e062b8856d13493dd6970856f0ada26e27b9c36b23c13dbe228929c9edb13449a385151829356e04380831ab5100e201905528a53d362b6836b25b20a7a6edd347180e14ac63744d389a613546ed48818886220421f4f499e92310432c8ae29e93195c32a8ac29e8b11ac9164f3d8ba2483278dc4fb0c61078611b85e903c13c5635985850df11c6638c833e9e070c8c86b93f09ddb378c3254da59b4a471c9f8430f8f2e1fc418786911dd13b9e1918f849d9f2c1c32a8afc94230d345084ded9eea37b2765c52d1bda475c3a74ec1a85600bc2f492129d77005ca524d27864a3aca389c7131a4d3ae62c28d8c909b038c4264dab8ff21fdc3ce885d1b553ad62ca95189b3704748ee4c9d993a05446cd4283866a0a0c9654eb3867e3a568048ff89cef04fc08d4e73845e38a272ac97d0aca2d4a719ca1124ed389ea3294988b7f057c2b285be9ba7032ca158dd29c4b015c2ff903a9c2f0c9c7b74e0ba0ce37461928dd09ba71b247db951a9ba30cb44b6484d882e21326e6c49f11dd2136225884c9b9352ac0db4dc58ad63f7a6ddc68b1a1536ce1928dab9c4e342a6d2c32329310a3e34e873884f3149c765427584f209d4717421d9daa0874147944e85bb0b741984d8d864a1c5a20cc419083a10946c644df893a163c26f4d99865a3fc26c2c32d1ed134de357849d0b063892413c655104d34a62b08f4c9a4f159c981404388a2010a201c453080534962098db0908715cc4214d23889a4312690c25b1ed9347e2bc93ba9a3b00cca584d1b8dfe4a3a1f3c18907cd34660418d369a2f127ca5d49238d92248a68ac6a723d5)))) (q (q (ReplayFast.packedGroup 6 0x33e68a094e9259633e281ed41d1365101690284050c021a7400744c7877e0d5c26342878d3e0a1a422c315108916fe36585be9b4b0c546d24c898a3e32227d2c7011f491eb607187ac9f7f03a47df4d378d5a40f226fc6b509bd02e62898d36816f02e405b4f5d9eba45ae8ef916aa5fb477c9f24595a5fa165238bd1df0e2d51a624581bea18315ec8604d3f810a34fa7f2c6a31fc92fd62af8bf4a24f159c89344098d761022169c31505a5039e2b880e69edf0acca944f3584e23dba2c4c2950b1102de05b8f34802702240094737a9ba1cda202d1cb08090b9e17393b6a05301548654985a0522614a34548fa91e2a7418b8b4ea91f0c6c18a8a8aa91325b418f8a70a90b2b9c18c896ca907266c18c8b54a8d340a45a84f5da3be3d72a32d46513260c7c54d546586360c744ae545d8a4e146c5bd545ba8b62d3418c89929e371a5c78d545b863a0c544c052a380aa0e6a25ec6a11f9a12f49515459aa42195c696544ba86244d2a24c369163932be0418caea883477c86193d122454ece0f182c3276550fe2af856b139d50e6a1c856f0ac225d2a1ccb290aca25ca68fc69f1a3e0a1e15a9251050e4662a1bcb7d0abe2dfaa18c38706ea494476d94e4a857131c2679425894249424d2c36113495086a10898b063a2d5aa10c31506322672635c52d18d54d9e2bd9366a7070dfc74c516b825a430ca5a81fb2705097612e916a905312742c78828a6d71b3480e8837052a1d349798266a6af4dac2b89356a83b157c4da54198ac6252a9fac94f0ae229129f5c319223d4ec635786b116694e6e6ea815119b54e4e299914aa58709b43c25285a5864a1295bd2b706360c5454a532b8a020f8c28352bba6564aea947d39b251d4a863569392838307042c292a09d9b14f47665367825a4ec2947d28f13814afe95f936713394d1e9a38943063624f24b3d3eb12ce0c6c4cf53eb863a0c7c55353e98af60ed29f2c12d20d64f7e16393d1870e0dd48cc43b58d8a0ed4299849f0e8e4ec29e7c02b094a436a9ddc69f27d54ede16282cd025246629d4d03705954e9e81b9199058d29be9d3831b062a29ba9d3cae7062e29c296fd2df0ade15b44c94fb19f62290c2b58946a73715bc2b689b6a62b146c5c44de7856a379a988d3150ade4c424a8c9510ae2291a9c9c6af0d622cda9c3c5630ad231da970d2e104c14e160768262a70707cc76d47178af604b472f90c10992128c77f45958b2a1c5a9b8c0f125c537362b8856516410ede8ee8dcd076e1d1a9b5c9cf0ac626da9b3c31f15494d5e2b28c32a6a30c9c9a5c52925114d2614c93a4a68f0c7c18e89e4a66f27d437b532b862a0c6c5494281a36e0a02992d3f70261481e2539206a6373b6c2635315947e15c44a453118ada251a965c5dd25950a0610b828104c14c0e2b2857118694bf624f85311d694be62ed93eca5e3147c2868c2a82cb46dc0b2405980b22f3c2868bc4a40f1b2490349a392b619644d152e983563fb2970d2e304c54b6677f85dd0e3d4b2e2ef92509893146c2938c48a57f0c6c18e8964a5772a9418b8b56a56f2a9c18b8b58919b0474466529d8caa508294bc6570f1116de2db926706320c7c5425295805a00740fe528f8ae2308a942d31b18e9077e0ef864ea3af003c8eb4985863a2612941cedb234149fe163939b21c549de28d852f16c149460979250a4d326142c78986a4cf0c742db52638ac2159c5c84dcd9a2e373292bd4b9099137361cb8dcca4ab163c93552538abe1c3244ac5871129400e09f90028f6b19643da5251824e00ba925c2992021491e2b29004a48315bc2b089cea46b042417e522f9a224de2911d2b926124e928b7c9910ae22e8a8b4c31d295145862528de8a26716145584f81a2c23e045f5500981460e5a7e4c57d1f913e5e18d882298070c6419692590b0a057c1878858935716fc4d58c1517622dac58d8315228e303a5aec1f5005d26ae2df8c190e0226ac5d88b6b062a1a9458d887d135e447c60749ab8caa3bac5f94717893e15cc38b47598a62373238bd1dd0a621d622dfcc03244a3a4489985bf0e2e3acc2968baa8e2f3a4436987171f2e20dc42087970f5652644d5815f28aa2ea22dfd1331d22489435190090a122d747598bad132216fc64f8ba30caa447c5d44b5d9d222d2c5b3916f16b9402674886d3106e1e5c7cb9009293144ce58b8ae912de2bec91186630a12515435187a30f423b8c9358581193e2c3432a857128d916fe2c085bf17512d7670b8fdf0b02195464f8b5ca0bb19544115009a58240227cbce9125822d2a7b2c6d3107e200c8b14ddb862e4bfa601d05d226648bc7cb8c03175614b48b44c039bb6198a600cc010b0a163c6014ddb8a1215ec7b28dda9f2f417491791331f2e02d48c58ba69f2f198c2848ecd825a3b347cb522fa44a44cc91a8b650a5a48ba91ac57b227d44ce82e913310fa48d49ad8662a46b4d4c5d59169a2d216145d45133a44a21f48998b65245f1c5c2c28b62a0bb2ba457d905d24474f6c58a505d95d248bc82e918b244548be57d887d28962c5475c8b12a3d304eca2451e38b0a498a8a3c5851c2d447e0af856523c54176096857b223d154682e80a90aa1447e284914723d126962be911e83db07b44d2856f0aca2fda912d44715f6511c1968b4aa4472c6c57d8ae916262c442c78d8ca2f3) (ReplayFast.packedGroup 6 0x12d463055af8d36179c1cb84ccab5b0c5487055ab9596309c04a89c4ab5308dca6d55a7863a0c544c755a58c9a193c2f3840e88af00bc08781090a0100de01b8456ab470df492849079f9a241aad0c04d0261567e151864cab3b0c94a78495d8cae257298dc127025e00bc7e6931aab374f1cabc55998d0e4b32305c5d10c15257e4af856f0aca2b12a68d4d1087d565e1918b40ab2b2e647c3898aab272e045c9929b1315257e4af856112c14a06351852709324a0272ace55104556165cf8b790caa5612ac8c6550dd9547e76794b716ae19545a654fba9f6547aac7c6550cae2afa169c6550cae562c54482d314e9563609089b698670e34619558b8caa195c54d504997ce412457154d78d4a535a851d0a3087d5626244947386fe51ca75bd4551aba1e8c32e87971d6e513aac3c31510321bb43d1879d25b54ace1b592b3053d3ed67798fb4a60b15b49825585931e2d6c1078b78a2bb130cabe508590e242543254e559c1615948428327065a395285cd0b915d512b68ae84acaaff19644db4fcb9f96193a0efc87103be2cce0168b32aafb432c6e755799f7606daabac12f2af14c6e097931aaadb55f4aba956caafb3a8467483d11d4552c61c894b0aaeb0f5c1e48ceaa83b1524aba4aeb95d60cb41938b4c95d72bac1928afc815f02bc47b53e5829e3752057c0af01863e3a8aec31706362d6a256ca97062a2aa21cec81d073a457440684ac85e7179c1799566a2db1a1c42a4b338bce50ea577d41d27c92b2635b86f71666216a1d3c3a7065a2bbc5a84abb9592195432b8aba97df45b45f7865915691436819850d1309536ea6d8260aa6b55f4abf8c5e95932b2432c8c22a9a754d462a856513892656a698994ab07500c2919405a80a0c941938aecab03195c32a895d151229d455f8c03157955fe1b28369188155f61b38369184d55ee47c84a920a54e6e9cd8e86837f121c0df55799db6512aabbc6ff0dc555d63b98e86aae73aac67783cf1d4d55c62b58c30aadf300c5d4556ba3320bccab552cd8d4a4b320efc3bd246221c406c81dea87750ec325556d99de0f2c753556b8d3a559c8cc5569997a1352ab3c40d0ca1559663085211909558628083ed0a0d557690782caaab7139417e5559a76e07bc0fa93a699a7334c6ea55578cb24c5a82cd0c922c111a682c8469131d55564ee8c7d173e4fac5a35553858243ca9b6c2bf08bd13f627e936ca04b127c812555189863cfa922c0952489553e3099510aa9b294c0908952886b10d43248262a2c31784709ce1322c200baaa5c9e729db36fc32c8a2ea3e71784a764e5f80560e62080c1011cbd1326aa483931d7642a409690c123e61322aa4c57b0afa0e4aaa3c12d072555168688396aa7301cc11451138cca444aa9bd537140d36fe51789e7147a25142b8831f104516c62d88dbe8c2f524c30b944e8e6f1cdc8ba4ff79fee303a71ace35199151262ff93b8a4e3181c5f8525b8a5e49c28dcd1992a71092612491b8a48739040a88dca8397072c9214ccf999e0f246664d73aa8e1cbc06f8d72a0cb38a4a2786409d2f39447064dbf9d2e36fc6714e359c760f3c71f4e19a8922c92706c64d0c9e02443144cc79c1a496c66382231c31383671a90651c19550e02a93249b9f01541cc4c919b9e088c6484dcf9b4605346e7443988720e4a7f9c5ff1fe555067048d4f048238ba727ce4f19a13fce7f98398a19700ac00e81309ca7432c1664e4f9c9e0f2c7294035806a00cc000553f80aa015c16652718a32296a92fcc730b1e31f2654cca924be49c467045b18b6233841e68cde8b630f442d8553da41e1cc4166553b85961a7c2655539a4a20b1aa9bc13b14b5490e9218e92aa6b15bc2b089d2a4bf497c1e38cdc9fb303647ec5533811602442205481858a0b1c0298f0ea487338c1e58e96a053490c0fb902905994e1e896919524253ed69c38c350abe30ea746c5690ac615c44e644cf8ae6133c4778701091e52047da8fbb1d1954c628d8bb4aa5b54b42b8856312c154b64ae8565157954aea9585710ac6261aa95cb710aca2602a78d4f1176e15944c95529929615844a44995932a15945e15241a48231442b289c0aa3b26740af8bd8aa3715942b189b4aa3325342b28a5ca2ef45dc2f191a0aa272ee41b58bc4a91314b42938bc49e8714a4a058f431dbd41e60f185f49b9b0d840f1907892e337344b8856312e952164bb856516754b2e9659484a2834504a44550995da2bcc57a8c8915d553de0338e988be320243ef85f10d1a12d2a7ac51f11f553ce286912e934b16e46da811d1349534e2b794d29edb0d9c7b654f18ae2158c4cc54e9976636d45db409da9ce414404e80daa13f096c220437b8d3a0adc15a860106f60e3c0174e5f9cbe427c1c89196a9cb31d42b289d4983b30842898c1ca9b301148808266a9a715844cc54d1a9160ffaa64c1ef05413abe757943103de4292893c0a9224d52fe1829242a0ab07dc1c2840485cf0b9c82a54bb8e62483ca0a42e7a0d6477c1be82e6a97325048ec8a0ca9630df48cc54a5862a0c6c4f1521f863a487a961c2232585527e1118e64a93b49b4254940ca0ab2354096905520d5526e0398cdaa7771a649dd541d862a0c6c54453e595360c5c5a643b18d324eec1d89198876f1b1424f8531076d4b2e18e831512d5450618e831b12a9)) (q (ReplayFast.packedGroup 6 0x4e1a095c57b003204ac47b42b98572213a546cb911b6a2dfa07ac0f504cd0c460af831093e30e9c91283a515ed272e7418e85079e336a215c57108552546365877505a71b2c4a882b305a6472c34e8601296240a24a8c59b05a60b2c47c863b1e7e23e402a91cb19f256a4ad14737ab0648921c7c49524210b4e16986cb0ee90b4e31d88f905a60e3c2cdc2db03750e3e3658f3f28290b4e31982d305660e3c165812f024e1804896859b0eb212ca1c7c2d3071e0acc39b438f870a0b4c15985db242616dc67c8ff910821eac4e5838f27a625444119277249614bc8b749518cb2404ca98438f9ff221043d585b7071e4c5ca788a7f12a10e3e7fc88410f5620f43e286cb070a4d541b0838f151a0c948089057052a1974a2789f1236e1c042a58cc6871f2a5432c8a9f154e0e3c54c4a95977a2ed41c78ba2951b404c5468a95071e2a1a4e5c2d30566176c909838519f21b2c4e593d324b653b24e5ccf91396291638081ba939716dc52289cb262e2bb450f857112852bb619294b894ff5674a954a45a0ae19744f8d13d070219fc823922c9397418432c8a0d064a287a2cdc2b30d2a44b46a480c9192a486a1c7c3a51d390e06337859b22790b4e36594dd008e23e41c083610bb616dc67c8ff9106e20d442087970fbe3b8c3d582d3071e272c4f8852315f62ba49258a7293e33fe442087ab139620dc3ef8db513d32c0c53d924b15e1272e57f8a7724962bb21c7c6cb29ba011c67c85b70bb623e41b083811ff220dc3cb87df106a3b8c16982f3071e272c4f48523244a415c32e864d045e52dc9568b6293d316dc2ed89cb1ff221043d588370fbe1e5c6da89e920ae1974326822f296e2a3ca2b8b5293d336d4196832716a5272e7fc88410f5620dc3cb940520ae1974326822f296e2d3c9a48a8a85a71aac4fa93370cba193411789cb296e0c44169893e9397283c5058a131053148c6da42d382be27fa023c04710520b4a386c585188d0dde19689ca85a70ddc169870d26ad2546a2b952c8e1b1c3419883052b96386a169c2d30b6e208a169d4590b6e0b4c7fc88410f560edc4a889cb9ff220d43c588370f2e415c8b3845d0d56530415694b705ae08bc1008e2904ee196461f49519d9e515c53f43b796ea1964549437786ee1b9c2ae93111f624fd43ac83610b7a25441dac3b5076d0dde2db86ab1ff23e6c41b837725fe19544f4482990521c3482b865d11f2240c6ea48298c2e23e42ed80b30662011cadb91f3070a0c141659355210a554438690571ada3a1c66d8e3703623a0c1e88f168e1b16dc6968e0b15d6196485c46838a2a4cca023c70d008e500c1988f4908d20c1464686832b091f4e74f8e788e1b011c3868331060a500c31d941c8e1b54a49e5437793e2196452241b19e3e386a023c1b127960adc15a869d0d320ddca1d9415008e4f0488943778b6e06c435593cb0d3253ac3e9870d2b023ed47cd41b1a7960adc0a382b50d3a1a6434f830511f256dcabd83772b9a012c2a481b08d074c4c34189dd13a625ec4e589b90d4a0cb49f14683a7921a0c352882b0f16389c59c8829167d389e156832d223e56cc16c4683aaaa2d1c63e925f0d060cb40af8e269bab513c89e823901b248b23e9d11304831414a594047866253140a3813109ba0c1402382190482500c70d8e3719b6375411095368483086418283310b6e395470d8e371ada336c11087d328c6090474f8e609cab516472a536393962e3c6018b3889771bc425d90e4815f0b849b188f7009e02baae8c66f022d21de0458cc710ed35260ed912d0196085a43bcd4910ed573e6f38216ab9b17ecaa14fb59f624c3c7da95cb83d254b2ae4c959188e2a8aae3c629011e536aae2d4dd1dfe23e2ae1c48907fd143628695a693d701dc4f549ed891e19024f5cf3b04c51f4e4f5893d13da1f4c4f955c19f9a4a8a312c625284d56fe43892310c9d56f64a98a49012a27caaddcc47136d371618e8dc4a2f317848bc53ad8636093c9d69456ab73522c91b864eab2f2e745c2850b171d4d8e21e9362ab2b477c0968e99070e0dd4a8ed4c9005d0976027825caa1720643c693f0a9ab53545144ee7862a3b9aa6aca1f144e322451052a3a546542c16551c98d620ab48e454c3a40a0e7c86d5315862a0c744a05313a626274c2b189b8a62715c42b28c36a54314b498a52899cd60af466351b983d24b32814c3052051446610c903529853c9e1178edc94af0dac793494f801e0b140f791b88e1b4a84a10894f14ae1c3488c82ad29aa2d5a386d3130e1a2d0288cd42122324a242898bd1171634dc63852898d9a20d43c582d7040a4a245f2511997be320469b8b9894af4c4c9508a5722321c3659e870d1669446688c85132b29446636688350f164464a8e959597a20c8c5c5551d907e200c41b87f10b064064aca83232a39446663d8a6397264fc45ec4a57ab2e2f7a4a7ca5f129e285c52b911914c556dea6e9529a96223e2a72d5290aca15bc5254da582be369274bc2e11d2d50fe2e892b382424aca989d43f29c93ed69898fb5261d56d662d836b1879479609791e4ab4f569c4d0831916b5565eacb8b98ab6704ec6344907920e18021f4c56507d10e3e34e9199071e1802968c29525a1566e4ef8571188554d62b9959b0bad38b6a9a8e2ca0731a9481c53df8a66127c9ef84caab63) (q (ReplayFast.packedGroup 6 0x1d34705832b29f60c9489588ab15e20d0c79a85ac8e1b115416d872d0e1a2d644cf8bdb18062f82386ca0114fe1c3478a8a2529822d4a386c32d0e191cb64b68b051dca311a267c5b710521aac36788410f56289c96e872d1052289c35586cf107e200c22a893f099e29f453d9081218e10048d68a78944f1aac3678837263e4bfc513482985b61152396c455131a38a41178acf1716499c7fc8837107e210440187ab25ba20a497f872c971716dc98f8ff9104620dc41f86570f2e200c39694b715092b3e2f086650e02122c75e8f4b0cfd289e5508aa30b0a5722500cb55144e53ec555498d8bd61b2c320493f8d561b3c42087ab0cae404c500898d127d29fe705899924b225b24ceceb30de63e1a396ca7d12aa29cc53d85290e5926362b5882292fb257c1bf83b4871349bc5b18388905352142b5882892c30d8483c48edaa3215ac990486590ca157c2b2896290cb2b542b589609053157c4ba44cf94fa29dc53d851f22c50cce7fc88370f2e0ccc70794b688ab17ac0dd8377099e1c04378855d08aa516c41144558dd253ac38081e31ff220dc41a88410fbe3b8c3d58aeb20ae19744148455091e18dc911867f177a287c14a927c88ab21043d588351dc620dc3ef86e929d61c04365839310ca488c32085c1296611541aa83311e1a55b44d54865974626345d9836929d120a6374870115fa2c844148b0d091e3dfa414cb1d1c3220a226cc8230aba44fa267c7010de253ac2ae865506ee078c31186ab0d9e20dc40485f906d640ca1dac53d099d0dde4a8851b008e2eec4db831d1a4e2dd2023c04712a2146ca10404792a2146c9ab8823076a196402384d90a362544373886505661ba43558377059631ac08e866326d6262a432cbd120be2f7a26cc51b12a2136428d895129d623b226cd4eb10c90dde373851b12a22b6c82f8ace808f0ed41bb851b12a2011ca9084d891473c9c71444d9a7621b3c8b3883710821e5c3d584d925b62e2c2c78b9289b32cd42c78b3c86ef254428d8ecf133a1ba41bb8b56876f4614968817c876b0ed428d895112fa0edca75930e808f1b2c19889510a36548402388a3055213624bec9510a364a3c1db48cda57e208a1dbc9510a3623321dac3b50a3625f424f8a7f056648441db800f240a571a1dbc6e912a23acc19283b694ff0ed428d89512a4226163748eb292fb0ed428d895111db1ba46938e26919b508441143b592a2146c46683b517be14b47fc883f1006458c5ec43b592a228a424f88ed23ba345c093862924222c1c1da8be529822d5a466c9510a3621921bbca2906ee51aa432c6ab178e267494d8bd88a37233428d945a8be31a0ca758bb88a3723342f882b3059629fc28d8ecb130a3b8441b88350fe23b8c18a831d130a16dc09792050dd6571c1049269267a2d8c768451b919a17c415982cb14fe3b2c4c28ee1106e20fc3f888030a363a442db812f29b6023c11b957529061a0c4be8999276a0c1c80c451b919a3b2c4c28ee1107a1f1428d8a7f06ce219403983df29d611dca414ecb94fe17c446682b3059604bc90292132b8e16da53fc8cd228640ca357c6af29e526365d98523174512d61b584b4919b233441194f114fe3aca466d1090dce418446685f1056626343558ff910821eac85c800f240a0b2cae3811d24263b2ca2a92a126d53b2e5dc8b4d1d962eda884d4eb119942e6ac5865728aa2a22838d109245541864c68993136a26c69ed8980919b263446689b1104615942b78c1e936323344c689b11f3e208a466c98d0be223348308bb31a4e2db2830c6ab0cae1b9c1598dd120c20b2c08e86ab0a4e4daa830cd271511374694d8bb6919b0acc4d882cb119a26ca4c6c98d1d1a41724c6d4eb20ba157489f92e48f8f17848d047838ae2188a2f8c78328b61e0c96585f1063a0c547058ff9106a3b8c3e39033131a53ac4c4498da4b208223e3c6e906d61f1c2de8e910c6e26322f8c78310ca4b2c35886cf106a1e2c2f88319055a374419994c1133e459c16b865d0bc207fc6c789990a0a163c96489848be31e0c96585f1206653ac4b8cb5512fa1c363868b528be31ac436788370dd61ba41b587c729e644bc2de85f11d222614284811d05961a7c4b883191ba247244cf813320e125c631b8b5890cb250c18c8a088f0721943c18ff910822bac7e84783a9e2219457e878312a23fe441188370f2e2d34a8f8333298208bc32e94cd1779219682e85710ad241843c189710d621b3c41b88410f2e1eac2ae832728ae219437892db0e022622432c6cb10ca011a830d4f120b93b5e1178ed68f071e0c4fd86b1143e1b3c42087ab128f51e44a34783a0ba15c4a0c4207840e1e0a61ccc390cb22b6a81ec36717f90ed62b983b4a05304742f84fb59d1a40f278fc01b29913c5e15993ba8bcb00ac90342b98bca0ae274fc55f2a3510160fb84049d3b179cab3437989420de2308c6c70c2137b618c8dec921f1ad44874e798aca47aa389c51f0e2524c635a89309cc3161455e42a18056048c1504e55824205f2713c6ab2b25188eacc8f9a87b7195479e85690a52188c23b83670b0a161c21391a707b5361e1b585f89a930e7c27f4d2d8a52188a646c527157530fe09f87388e53038c3944b638cba4ffa59cc3a51b0d2bb6a6e88f925f2213a54ac5db0ca23d14a27428f8d360a3a427c39106fa) (ReplayFast.packedGroup 6 0x12ec74792250662053a06dc3050dfa051c87b81bb01b6051c2b990ac81b70c1437e81470ae614fc7dd9579018a031c06d4147828e0c14873833b272e425c1c984bf0a8a143c2cfd04d10ad143e08b904d078112fe4f3833ba12e06ec18286e10676051c87382db072612ee6db84859ade0f0219dc1bb060a1b84182814721ce55f416d920f057e44240ecc4852a0242b20a3c1d906760b2c07a82b7028e0cc491283050dc2053e0a79408867712ec18286fd03b21bc48739487241e0cec9cb954910fa063c3b085450b2e300412f8e2b0a1d0cee25d81d9290e0c1487386e10376379c10c957d241e047437e86f10aba44bc287922506620f9c2da826704ca12fc14a822f1d22489419d8b4b174a26449ee8f5717510cee19d87a30fbe167c2c791d317ed167e5888f7116c112fe7108cf10442392a25dc3050dfa1bc42bd84bb098a12fc3c344bb860a12ec370953a89770c1437e812f057e481436c84ba83b3439c18281d90b3e4e5c37084c88b3f0764873859f1937166c1c9459f8b3e0c143708786829f32740a9814f19551e1e85281ba8b3f076487383050b3e4e5caa3459f83b20afc873830522ba55f426282df21521b6498d41d9860a1b8487383050f0e4e5c84b90c319360b2c15b81d9028e143c76487610b3d326e3c390c3212e0c149cb90e7290e1a4c2878f4b0ec2167ca49918319364894731459f998e40bc823859f180238aa287ca3113f228cc22d813b0a1e37927a5c78713cf3b241824787860a1b648738fc52a760b2c0ec81bb05960adc0a3869f0f0e0b6c5f790971f0212e47a580b122de528c2cc89e6a2df45f425c8f4b234e331c556850f155d3f16182869321ce45bc0dd8de704321e1c90782db1f022fbc8d6894513f23f1450e51ad97de3e043c3917d234f12e47a58cc725ea4f728b7c6fd037615cc85695349eb73d6c0c851658af63a6212fd4932306097a897c6ff1dd5397e00c8e5ea2430d742074e9f9d3e28a288fc6a50d4e293a07ac07701ea01fa869c0c521a536de1988db6a213045c36c83ac9b6f55b47058af7280a0e9c1d281210a4a36da873c639060943268aa81f722c921164fc8a1d1416211451950b98d8655da6f7c6ef03220684a464d93a8c6364c1858dee9c671a5c71950b59c761164721427380be09ca2efcf7d00a607cc2ef871e9f5340fc7d48262a10317fc8714b39947a29b452d95bd24b62ce283cc9af1572401614c87b49da307dc8714c3faa4a40145cf416185661b0c0b08f7d024e3b44871475f8d2a0a3a139c1c704e61d7a2efc69b0bba1b248ca8c3f005d07c62ef81f10c01419e9c292e099473c9465148819102458a7adc1a11d7d22067ad85b88b431b244404481890e15d429e90671f7612042d0412b857604aa164c6c305913356322864719a92fd61b08bf4a0eb1acc49a4cfd88ce33f27bac1cf02c9302e2c28c0a9e533dd479492cd0ba23b0a582c1cf16094186516831d12a540f609391e497171b1c5c5501985664844a1684f507fd3ed6352929c9b570c942c2833302be36aa7bfd26d281a0d84200812485931bfc90a416185660b247be816103de438a772d1211eb61a0a770c8270ffe502a1cec6a507393a7e510836914390b261598ecb1d3e0b241708ed1a6f23e548d482fb1d9f03540a24ecb8566438c7be8129024641cc9bc4ec18b9e193274fc4dd02c305849b08e8da46a4de20b0c2fb05f2058486b42ef89ca0bba440c2bb23a105a60a081a702d2453a240c0c7081612044404e77990a15a46214e338d361a7c9174e278d4a15b452b4e19827e3b02265d0b5072e132a707c5e71c65345e2f58f8506d640f206dc5a12956036a651d1af29b50d1624e8344977b3a345de4c1da5e230725decfb51d3e55c20dfd2f3037d2e2e97b810926f122ae9a788aa96b352cc791911280073834328846b00051ebe3d790ce8257129c73b40f781ee111a051c0a3025500860108d8e960b509c8da867e95cf0084a5942158d920acc16281ef1efa432ca40821514ff3e5417e4853a352214a53dc123293929e683a847a944f0da41b38bb2940356bc378866d1f42192c87388d292db1a7c26a4673862225b42be86cb14023bf433e8673192632b44c64a01862225b4365940d081a02444c6496d92da0c442be90ac92db0c4443e896c933b10341b9951492db1b2c18885eb060a3bf4259896d12ee19b474b498d860a55624bbc57d014a4a324b8c57d014a4a2a4b6d3cb059a04a4ab5496b846e43ea49fcca3295922ae5e1855f17891cb62be8445269a1034aac435f881a0dcc2f3835e8e1b15f48ef812d27051bd6296852716fd133e32b91b88667057c684431188aa17ac26782db0e1a432433285e1296638a46568fa1080208bc31b83110b7d0a1e14391f2862311547fc8837106a202477183110dd21bac45594830a5248248198579050e4944a7b43119ff221043d5833325ba1aac7fc88351dc61bd441f8803106e1e5c1888529133a25ac75c8974862353ec59d897706222bca199cff9106e1fc4396833312e11cb6581896d160a2b9c0af91368e1b1cb435586cf106a1e2c771845505b61c34455d2cb063a0c54104832724b22622414c305129d1cb635586cf10821eac41a878b1dc611544c6870d25ba0f1435582db08221b3c42087ab106a3b8c37a833f10821eac41f8803106e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48dc3649517060212541909049049209b47ef8aa884db07a45248a531ee6254a124c4691939038605e80350e0217342bb85d701c20b1416380531e1e41dc1248fe905ed092616282c700a63c3c31f940306624e6a070c637017a0adc15980e1003a54fc1ff846f07863ff4a3b40e18e02173433886990d3e18ec05e80350aee175c07090a71ca50386159863f28060cc4649919921963a1c6d4815319b502f680590971f2218fca0a405f8e02175c64f83c5017a425c1e283931bbe017a05ec3c5006a1c042e685770bae327c05e90970c720f140708063029e3cfc165414f85660cc4a019573198e0cea070c3c50c0257442ee8de2817b0f1438085cd0bae327c39881f703f63c2c7868ff30bfa574405d8de30a0a0d5c38f80bd0d32414a05ec3c52ba2378c01583050aee47ba01acc9f0e0217342bb86710bae00d405e824920ce15742db82b30cce0384364814f2176323441140e18d9603849ec4249856600d436587010b9a15dc64f83770bae023c14581d1231e07d432284d527b21434070cd2728b902f62bb83110cba02f431d952120ad02f6365865d0e6e415a01ac6710e0217342bb8c9f06ee1b2c2eb8035078a1cc402f8a3303e617f42ff95d10a0a50ea02fc3c50726190430c95d0806b1c042e68577193e0ddc83b87b90aba175c32e85a301c218ec01a86ab194e09b402f8d911cae39ec68180332586092c124405f889e017c6b3847f0fb21c7468e8f9d017a35fc029907d026100d638085cd0aee327c1bb907704da00d46ba426d8e0217342bb8c9f20160dda01ac7010b9a15dc64f837720ee1ee436585a31cd64a24161803500be359c3d68c9f0e0217342bb83770f72168c02f8d671cd60b0c3658d0080bf336464c8d0700be3342070c7010b9a15dc64f837720ee1ee40f185d70b461cc43698837107a1f7c3b4842105860af401a841d1aea324466c82291932341c02fc0e104da017c041844f08fe1f547c48805197206748818cb299231c042e68577193e0ddc3988d750f72108416186cb0b46359c6a987ad844635a473e844f08fe1f5c3928c911ade0c1488182ed0f5a37fa6a9cc9f0e0217342bb83770f72359c3988d7508420b0c36585a31a0339646a9844f08fe1f5c3928c911ade0c1488182ed1bea1eb60a787ad1a0135d672b8e7b0446340a20eca2f1462251451a8a1d23b236d420e84251b21108674d8d751cd628bc4a28a1d0842476201ac0011b8236f46528da7089e038c01a847f0fb21c74a268da30972558a786c017004e0e546f195d09e17377c76bc5ff0725377e76b95d0875b0eb46ef4ed78176378c8de86c10056129428081a321ea050a758c0d710fa124a754c69b0d3a046a731c56b0b5d331e1ec83d11d492ce66638b389c57161449a4e21a47a3d62603c6b705ae4fe47b44c058a4222025d3c15105aa3d7c1a04b61969218ba3f2c7e523f52c4618182c8946707dc4a849a79c4238ac5198331155e269c0b04a33946638ac55789a702c21902519c9a7174e28cc7158c051622081419391191c6d2abe4d38ba7146638ac6028aaf1da244645888205064e0cc471b4aaf955e2d845d38a331c563014a2b87a50c7220e473149a7974e38ac9b48a33013a0c0c60386cf10821eac754895103ee2abc14c9185002a269a754ce2b013a0c0c3204e7186060272731d2ef180d392e1968aaa96c32e9c1928b609c5718d4710cc071ff221043d58b6128aa2e9a6f2cbb113470c945b547859346208a01cce811c6e3a0c66d8e65007209b41e582230f09375650e87cd128936de0fb918e9af728b41928a1a87e318ec6bd860107e2440433f4d7b9e1a3c2c33f47b981da4b8a229c0610112114c3dc4cd586364c2a500c303228913f62bd93bf2096128c27e444381160244221462794022b9c31b8cd50bc21b1c3134cd58d8e178465e8665093e2d642f08fa101464a0a500c5eb0d9619cc2f08637197a0c14096857b05ce23540fa8a00997f33546ea4cab891e1c048c8867f0516463a64ec5eb1e923ca264dc87d03a23d3c11c4c399dc63c524bbcc7f167e0814530446588ca21f44bb80150c824a54a59904d081d25de2be8c391ca242b44bb4c3988ca0052600d58f18712fde82590250a9511966008bf70dfa074423282390cd219fa600cbf7180215dc8564c018dfa074411c80d91dfa124a5fbc0c5231d2116347884493cf1a942b48fb520721bb442bc8590d1e1e74422ced70cd502c60588c8a8f0f078ca0a47618d4e4a921c2c38522d5108e352865910121de440c91f70846095233ac3151039143e0f48a0689a714f403642859d76525c8548284871320dc41a87f11dc60e2225fc7ab28aa282a25dc3c70ce910c631f809c875b134c218433b99d60f3467640db85324eb204ec3050c6a0c1437080db067632fc16191df0192032c00b8079004a0864066808f013a0aa443b89e70ec10cee06d8147819202fc0db40db860a1bf40a390f701b509762bd80ae81b70c1437080db060a051c9cb90e707260af4398825d22123b242cf425da1ce0cc491280db060a051c9cb8393057a1cc481a86d9075a3b243b088451d4633bc7248ea7044639c412e867b0ce235ec7558eb1083e49c20a7c2db2241051e18286e101b60af418290e7028e326c16f949721521b648b8414781b60b0c0a38ea90375051e06d82c30e62) (ReplayFast.packedGroup 6 0x38fc20b82ff01ba541a02ece4300ba38ec0768d4f01e603e400283eb1c7900160798cc901f238c400280fb1c7e113c17f80dd01de11e43eb8725104a08fc1c540ef81f638fc0638411083e48b471c40059c8a12e4041806101f638fc22782ff01ba031c061829504e23efc3ec87d70faa1c743928805000a3e240798037033a38dc6f98cc907d6372c0198e3d02220c3c208841f028638e417a93fb1e4a468a01bccc9198200dc704405d9c8601740778e3d097209c4135838b1c8903be07d8e3f089e03bc3eb87c9097209c472280fb1c7e018c6928e3881df0bfc07d8e3f01ba11e420b8d4f01de424c718405d80ba01d60768d4e80bb03ec71f8e43089e0bfc06e808300ea372c02e819d067101d607d8e3f1c86113c17f80dd018e031405f80f31fce3324718805b00660fac71e835508423e246f9847f205601d223fccc9017e3304088910503521b2427684f51c82335c0a98d9c88430bfc07d8e3f01ba1f5423c8fbf083e39140318e3887d733240198e3101f638fc22782ff018a105c3949099047608fc660918f1c5d0ce640287d5067211e217fc0fb1c7e0bfc72083d908fd0ce620884170a0a38f217fc3eb01f6031c19c861901e60bfa19cc3eb018e10842418e3921be0d3488786032a9e13b46e58339097303e471843399c86391406180c5017e12e46a78051232a0ce43798e36897303ec71f8e4504e2390c22880dd01061fec914448381f638fc1ea847f81e63322210c0fb1c7e0fac1e280c7247e139c71c83bb07aa007403c8cc887d70f1407d8e3f1c6a38ec1e393551c710ede0318e3a8717191c717433b87d62122187c09902e2467217fccc91c7e38d41ea90df1c710a2e18a865506d6279a005c75700161bac4558d27051507c60f8863d26bd0b4e0d38ebe8517498ca1b42559dfe0b4a122d19505fd090e18e87ab0ea60eda0e6c57911a503ae2bd812d1d3101960328ba08127078cac3406594da024c03289df01d62b940f481cc81d72fa407587a328a903ae04981e300ca277c1218c87048a1a945f48315103203ac6428e770ace11fc63042458caa310c2be90fb20da120c11b867d025229ea121c0650eea277a032c24504aa1e8477187a30ef205c4121959b1886024c5368be9064a0c540f482990cb20254643946d04a21a0411780650ded0956a2a8be88487090c122c42115c9090e04981e314da2fa418a924b03d21e8c643879719f23184a54824305162402049ca6d17d20c9418a833b13be12e4572924b05321e8c3d087790f2e3b8c422830f190a095432b8c8701260934117944f0cba31fc926815f1b75024e25c8ae517d20cec4ef8a6d0532492c3d187a11dc61e5c1928779108a0c3c64282550cae321c3738315248a310c3ef8093048a51a4480830d06c20e2c0b986912b6109565f483150ef24914621880922d20954630809328d20d841c585f7190d0c3e5f483150676277c25c8ae514da492c3d18325061d12e619d89df08432fa40758c85062a0c94a2a87a3061f31fc2c2815f061d0cee21080eb0eea32142108c8709721954621847f18c2143408e833a8a1b02a42be8c8517d20c9418a819102b60cfc3d187f11a1231fa25ccc870d4a32145f48325062a12e463085671fbd12e66438c8508422fa41928315127604b48b2836113ce310c23fc70d0c8110865368be9064a2b9492587a30f4220243cb8ee3108a1dd464386570be507363ba8c8681d7508c43e8ba101d611fc380823b17d2277c7758fb318fe07340af829525c208bc3ca890081d71c04075891518c103ae2c18c1b0972277c21082db18fe143464381f70ce219bc1d99413018603ac0b588f9174242540af8e031c0e0f3c65b450d8972277c2b7850c8b0712e44ef94eb18c215bc31d8c870a1b12ac3528be90972277c18e84210cba0b6c6218ec30caa45b48e644b98aee50cc210c701084219fc7d2848f09160ece320801528260ecc88690c8884310845d08be9052a31fc11d81cda0221e8477187a30fe21e5c192831502be240468586910d160734926859104ed11fe5f4831d084321f44ef441d8d6e0cb48f143c38b0a4a9c5b19044868b24ac92c433b98fe559444042ed8b06157c8bf428b82be31fa136cc9b1c51092624f8e192a2d038628a8344817b500c339952080bf0c9c4fc40358cba1c042e6805f017a00d431a8f7b244a15dc74880e1175228744c88baf16962bec0af8e4b238e5262070c57701c226b4a7c897e81c30c740709225067d03863d08ee325722c64912919a806b017c01a80bd0e02173460785d717fe2ec42bb89af02422dac4d18dec817b19c401a87010b9a18fc2eb863b1fca18dc07080bd0aee157464f865d1ade0c14159824905da57041ff95a705164e2419d901904da173c34486b318864acc630424981c21c042e6863f060a0acc01a85d70c763f9431b80bd0aee157464f865d04920694ad3828b067609b435495c106020ffc8db862c867726e44e28a5713bd09b61368bbf17ba2f2c5f48499287d09b66ae8b79170a389c5d042498e02173431b85771ade18fc25c80e1060a18ec05e80350aba175c64f865d20620924136828b97ce321c3598d5d173d09b6380907703c60acc31b863f0cba0a0c18086a904da19545df8d5d16f109b6ad38f2884930acc7f282cb04ce379c08e90cb08d23d24a1392a307fe)) (q (ReplayFast.packedGroup 6 0xd3c02e8fab1c6e09140cf827500ae2014aa0876c80bb05c46a78d9d00761b2413f91af1f4638dc0cf80368087068c00281b6800f13440d18003006a38e46a780051e120174021808d011e02446f98e2f1c7a407c664803301c611cc88880070e4e39147e980631c7638d4a29405d86a20d4c908404380aa3eac1224003806a38e46a780051e12332401980bb02e2010c720924307b2054c6ce93071ffe000c2688923069a38f48858e3a800702ec00280351c723c2466480431c82054c6ce9243260e3ffc36484d100aa04241ec81711a9e00cc02e83e51c76442c71e8091048a465406e869b210255649db8e5100050376048805521c9017606e812d1b9d010e00280351c723c2423980ed1b96068c02183c51c6a0d3402e84ed077e0524719861c808702ec0b88d4f000a00d471c8f09199200cc71880431c12330483f901b2a5d010e07780bb006a38e40218e3d01220d3c02b85ff2ab243fa021c0bb02e2353c00280351c723c246648033082e112c02140ef81da372c05d81711a9e001401a8e391e1233240198473260e04247ff805509a213bc27684e521c63c9471d8e350952442c71e40ed817605c400280351c723c24664814d1b3a05fc6f981950986353c664803308e60fcc0768e3b1c6a113406e83930822010a076ccc900b638c404180631c4a39147048cc1292903767188d4f0bfe38246608267235502ee00280351c723c2466480bb07e6037205dc005006a38e47848cc90176037678e92428177001401a8e391e12332405d8cc10bfe45746ce814d1e3a372a05dc0052116390c22780351c723c24664805b1c62353c071808308e602ec71a80631c8a09c40dd85a301ba3434657847d04763824208944881bb06640ce8df32472372a05dc0332a5e1c843ed90930133168c0dd404381c6541404c4035800a00d41e283d500fe332201acd4f083e0d8423980dd008600d47d580ba806b026c20f80e3006a05c4a828dd8806b3eac71b809b1992016c20f80e308f61f543ed80ed0136038c0418473006a391413e88050336065c6e591031be500d68cf861f0b8600d2076cfab1c6e332402d8083209e064c39a827d0ce2391205dce37011a023c0488df31c5e110418588be808703746648d4f1c62010c3d980dd199238c46a780430e3a34741128fd300b6107c01f8361010611cc05d808f002e008c0488e2f1c7a1104077823f069223d408a872906de38ec29083ed1c81010e20f87270f961f644128043047e391471786471b6238f205dce311992016c20f803f01063f4c38e8d1d198208940778d9d00a6043408a8e3b01763ffc98386c901da13d42768f252aa6115a05dc05b1b96490c1f681391e6a39144d480bb06b20b04a884139833a04e472184e7134d04566ce8347089a0ea48678d2306e21ae425584d10ba204c498387bb02fe372c40a8df3032a3cd4305410d9b3a016c01580ff0212042c6e592431be6065479a8e45135238ec1a3844d0752433c69183710d72175430587bb102903be08e8153029a39046e580ef1c760fb402e84ed24f200ac08a861d077d03be0d18d2309a23df40a440dd9a9e001403f83fd07de39043d88e3a813711442278e45233e390a03ac0051e2500f6002807e806f020c11c86470476391404b827d0e1d001601b80c70186031481880f91a9e38c4002823b047e38bc0ee8238800b001439380c3018a031c8188d4f01e6332401980fb1c7e037487e903b013638e471e84112459001603a8d9d0186031406390311a9e03cc664803d1c8600dc17f8fd3029a054c6e58e41022649e402e84d11c7603bca29800480eb00f4721803702da37cc0cc82c10186031406390311a9e020c0798cc9006603e471880fb1c7e00f4721844f05fe33047048d1d1ae6091c38d827104d61c947228e2f2076191c71e405d822613b493c4005800a38f201ed3c701e6017471c80fb1c7e33240768e3b007a13a472087b100e900f602e8e3901f638fc66480ed1c7600dc34c869f018e030c06285032062353c20f803c81db139c27b924280bb03ec71f805d08a211341db8e4480bb017401b80c3018a0acc197405d818e031405f8e3701da353c0799193199238c4137805d1c8204340cb8df302a605b46ce410d999200cc041803705fe03743978cc102a60b046ce405d9c6e02fc06380c5232638c413780ed1a9e03cc664803300b6020c268803705fe037427384e91c76372c0cd87350e5e05343df8cc11b3a514c0e9810d234638f201bc07501e6332419c8e4100ba03ec71f80c3006e38e492181530f62367471d84f721ad00de18780bf018e0174062919301e6332419c8e4101f638fc061924302a6367486b810909f213dc2798fcd19ae00dc71d430f80ba03ec71f8411061d0ce602e80c7018616ec2ce403d818e03ec71f80dd09761f647e991a509a2348a01bce311c1200dc80d803c861f105c71e841f294238e217ac5ff1981017607d8e3f018e390c02e85a71c8203bc71d83ed022202ec1e08f1b0c3904461f684eb09c6485a077c0c3018a031c72190311a9e044471e80ef022238f406180c5018e03ec71f90311a9e020c0798cc900b603e471882ff05ea08fc71786471c8a163479a42f58186031406380fb1c7e40c46a780f31992113c17f80dd2a0a2092088c0fb1c7e030c06280c72062353c227834b01f6) (ReplayFast.packedGroup 6 0x1a8c11781ad0cb2030412782991321066e0328bf3157226bc5d88095053235946b586071a9906660a5863b0c72053c0ca887d0e02552c01c8aaf0d6a45f4059867f0cba066c4a8819917e62ae44d78bb1064215c404a86590532322c42a419b83c61c040a5867f0cba18e431d8039029e2abc43e819522fa02cc0cd8ff9106a3b8c0ce81b5223a1e120dacff910821eac41c86a3034606b68098ba2834715c432c8788833b4cf4558419b97e62ae44d78bb1012a0a6464590788333254451e8bf3157226bc5d880950532268c6b14195829e18e40a586330c76065424883b2832b07dc380814b0cfe197443e863b00722abc31c8951135e2dac5f985711fed053e31c863b0072053c866913e829f1c04378814b0c761c0431980390bb64b4c1e08573029e513c89e867f28be16cc0ca82890bb636dc30041958e02517c31c863b0ee603fa0a7c5730aee052c31d87010c6600e42ed92d3078257447a28cfb072a504c599414ba8ce00e42ed94dd0e0221f431c863b0cf619c479183f1032a006c00c801d04aa571402a87d30de24554219922d0566035c7ec814b2806423c0a783ad155d0656338944f0c76519c2ed8701232218041a789150729063682392d2807318ec0c681f70c66176c7ba94dd0e3e21f497681f303f618e40ef85ff0fa606541988079060a000c0e58039244a064a0cac33125da01e485980030072064c9128af7195201cc33780ec8327527c66d4039866227d401c8cdb1d023a0c6b68e650796092c6df418d90fa18e42ed89510c0218ec0c983312806185c0c685311e220c1479f81b12a9a36a20c6c1930bb618041c0818c8327176c31d86010c720acc3649213097a2a544818781197d06362ed86330c0218ec842863912a2019443e94eb03262a544818cbf29b2053c0c641938c724f2a0c6cc0f17622dac4d78b1b1b4a28f20c4ca97064a2aa20bfc50f168d05ce36286c10c8105b647d80e906850526102800282734d34206872d058625ac81b411589322692086d55f0c0e50f43de40ffaada04646ca83cb1d8a1bcc76340f5aa8a4c02077d0e303ea07bc76882b30c6a05840778c93042a13542f393a681df438c0fa82570ce246d42d08e0c81bf02b403d82b306060b140f180de81db4dd467340dda232000a04bc73101e901ee056863518b203b462b80dd158e025c0f1807a81db18e405640df81be18d405640df81be1bf405640df815a18fc06f807b178a29340568bf90e6201cc0768303000503b60568f9516fe0c941818cda81bf01ec05681ff060602b431f80ad0d861b8c03e8c59149a2fe42a280730c72037c9ba8ce70cde32a402b82b32179037e27684e3051e484203dcb2b206a505c06e8ac703ee07d406f8a4d18ae000c0568bf900f201cc370807b19a1037e31f80ad98b602b45e240dd978a037462d831b1ff221043d593a106850376526831b001618e431a8c5718b202ee2e884ce812f29345e28603012e316c056cb7f01370c5469340978e921bf462c8bc516561a9400580972b0e2dfa04bcb2b178a19543788c210afa313c4df8da516fd024618d8299064e493203dc509149a4d6c5fc86350dfa31647bd85d11656081435d82290eca1d8c404879f0bea0f246e340758aea15dc1bb405d9f660c02021c0230052400a01fc0c9035a3aa4017403da15e21f4056403b8b821bc437e8542806b118419d40338dfa46f2003c6410cf60bd2002cd23007e107c3d74003800a00d466480072486068c0de80031e0e38fa003c0031c7e171c0dd803b02e2001c6a78035199200cc06f805b0106000c71f866f0cf639147188271007a025c3918fdb1e0a064ca868e42807b08ec11f82471c5e1194704403b80060fe471f403797ee153201ac0031c7e0fec01e4007800e063400190ad1c7d001e0018e3f000a01dc66480070372171c720924302a621446ce400780ee33240018e3f0346372c0a690f11b39000e0038005006a06dc00180770346372c0018cc9248605342e48d9d1dd60f9a01ac1bb000f000c00281891b3a001c664814d1b96068c0de8003031236740038cc902a639040c6908c800f01dc001c0351c72001c6e580370192035c02e8cc9248605346ce80550986000c1a683e3221e373c79883bd09c617641d540039a9e00dc0d08df3034e390c71d805d08e638d40038dcb09b6010c71e81a51c6e000c064809b01c600ec71b8df30c8e344c717405d806a38e40028f088087105c2014037800e00d471c8005006e490c7848cc880771bcc7224037806a38e400180071b9600147888cc9029a36740db8ebf03164232003c003006a38e400281a3000e4c1c0d48d9d007633240a980371c82010c2a4854b0ae64082021c1a3028a00ac00c81490dae344448d85fb10660e6201dc1a3028a006403a4037800e4c1c6ce80351c72054c1f98e40800f068c01a8e39000a001c0a1875d0032367401b84ed1c82054c0da8cc8806f353c0d180070eba367401d91051be605cc00181430046026c00c84d101c611cc0028e3b00c200dc71e910b078a01ec71a403783461d746ce803b220a37cc0b9814301fe00a40218e37032e3ebc717827f006d010e0d1814300463f648c640079a9e00d471c8003000e010c0b88d9d00761344071808308e600147848cc900b6054c72084ed09ca13a471d8e351c8642d48858e3d0122))) (q (q (ReplayFast.packedGroup 6 0x24d202fca1d00be0c94505405f83f207745058247143a0c5411481cd048a28bc32a805f03c608fc518845b0ada1bb440c88572071091e37e90f6848b07749cb81f880bf07e40ee939704520734517865503ba07e43a489f90d6e287402f823f1d9228dc51a91e3062a282a11fc1f90d4a1a9c0e68a3122d617fc7ae41f9847e27e40fc874903b908fe11f8a371baa161451a423f943a251418e8245134e08fc4fc805f1c420ab4505423f847e28c458881dc848b08fc518857303ba14fc4a28a1d0dfe0c742ca8dc90b02385c7bd89f8847f251450e8121146a08fc4fc873f141508fe0ee93d7128a28740ee8539134e47ec25f87e683f307740fc8229039a195451786fd21a228c450e894503ba073432a8a2f225e28dc51a8dab141508a631c81dc83f3078c0dd81dd03f218d451d41f98072073450e9139097e20420eec1dd145e28f40fc81e312a2073432a8a1d0d463fe441c8a0b062a4b9c51a41f983f2073451e86ab143a07745178ff901a620dc41a87971dc6282c112c325108907e651e8a3303ba0054aa541dd83ba0b6c51b41dd8b4628f451b852d0c8620fc40191631469074e60a8b6b16c22ec20e6cb67175a0c9418a81cd1d6630620e6c635175a0c940e681d306622c5c37e83151472305c9f88f030f1a1c543c782950f2e217c3d28ed923364b6c117865d206a098c33f829301e210ec9b88eb11f95074e37e83031ef618d40b092eb0a1247c420386b31822002c6058934839b2eb41928a39156a492c3d187a50f421e5c3c78ee3039a2c5c181863502c24bac8f886b31822302c37c41cd855a3b649f7822f1c52305a0dcc6c305660c0c7bd93730e923b2c09490732ab6429a0d1d3e7168906760af8f55120104563ef87f102290596331801e82c70dfc863848709023ef411e4037806e06ea07bd06d2b42099a022c04500fe4d5407b401f803e2d520a4c31f034500c688c8148803f007c0b28b9c803f058c5cc801f142a1b2c188867300622dcc5cd8655259e3bcc1b0836b03c6430c06f401f803e2e640b1c63b02c5007e50a8165173a3fe441b87df10121aac0b1801f0372078c0dd92fd1efa06740e980df00161bd408e920a8373438c00fca1502ca2e747fc88410f5620fc3a188370fbe0acc0b1801f03c607a454882cb023a06e44c4851b230a08940ac86f5218e4a820dcc1632882037c00586f5228606e425b401f82ca2e747fc88370fbe0acc0b188c9003e06ec11694410596037c00586f5023a048c8df84b10c520e3c5c4401f942a05945ce8ff9106e202442087ab0fe21f7c35588c90586007c4c49013152207d40f781dd173617442fa80d306c22dcc5c8929b039a037a0eec63702c5007e1598a15033a007c0e985cf0ba21a843638b9a83a7058c2fa80d303730d8497d8b72833b2a4413691d51735007e34d82b3119207d40f78b911db6135406f800b0dea2e2400f811516e5059631f8163942a06745ce816316be05945cd86ad0d9a21043d5807b12a207dc5aa901315210596319807a82c706745ce8b65142a05940dc8b9b0d5a1b3441e876900f628cc4a88b551522078c14c8162837306e40ce8b9d00f623244a882b303f607cc76d9174837306e45cd8a15033a00c20dcc19d173a28540b28af30d621b3441e876900f628cc4a88b551522078c9bd416582ca2e740cec63900f505962978b6480f72d945cc8a1500e6074c0dc8af300f6037c1b485250dfa06745b98655104e1d943e083df0c6a11cc5cd820502ca4c24115407b8c6a01ea0e9cb65142a01cc5cc8b9d0a5e1b4c41b883f03a61d0c0ee836106ce2dcc49f811d02b107765aa8b9d16ca285429786d3106e202403988c923ee2a440ee8b73033a0acc007807903f2484c5c885971712152c2c78d0683f3173c31492bd0be9077632a92cf23b22e6c313898883a714bc3ef8b9901be0da454641b9860606e4a3e81ba83730c0c5b28a151732037c1b480730a4a06e40da8cdd00fa483c50041b586061b0c15981b483730c0c36182b31d2606d6a9f90bc80f72e6c31c8b99033a2dcc579863f142a2d9479e88070f3e1af403d8b88833b2bcc0da8989033a1e8ca3c8b54833b06d41888b9d0c6a17ac31f819c836b4e5c3398b9c80632d545798b9d0d6200c45cc8a33152201a491087a480632e742f094fb16aa2bcc35888c90ce6115436790570062210432e87ab28ae2a44326864b292618c41aa898c80f72bcc50a86c1093e14d431a8b9b0d76081431c8b990c7e2d940ce807b102a078ca618dc6835b481486d419d97322d945cd88091e7a2dcc3398b9d10123cf45b987df05be037c1b48525151901ee5798b9b0ba206744048f3d0bea2dcc1b4867300f60b7c5ce419d840a1d94a9c417f82fe2a0a023c411008d066e18292fc83330dfc2bc853d0a665104096907305c2033c8e188311f4e47120cac1e328810596410893924e5052e31c877481673a1c74183d119b50146359924c8097177430040398e023bac05981fb032a02cc31c801b029618ec38086330072176c96983c112a218040b2804b00a20e443ba87730a922ce20cac14b016607e42ed8601029f014413340b38c7601e431c814b0c761c0431980390bb64b4c1e0814f155e065443e80b322fa552c0cc866f289e46dc0cd895103c63fe441b88410ef21f7c3d5819d12b647ec48a8aac833b) (ReplayFast.packedGroup 6 0x2c02c86730d964d4c0cd832317662bfc5d286551eda1ac423b85bd0d9a2f2441b87cf2262109a191c67319122e8c3898499176d066e02c86cb26a6002c3398bb92a2652f406f405986460cec1a9805903364d1441a8ee3072e19cc2198afd1b322d32219c6af15fe36645a7439786a6066c19d867317721abc06f419b86460cec33983110d962ed40cd8bcf19122f021a9c35306210cee188833b06a71b2c0cd433b86461aac367883700160cec41a8ee3014a41743398353183a21043d5883f10061e2c6c692a90c6e0d3c0e0862f040e2c7a1a9c67315d6007c7f88b6e867719cc18a86ab0d9e20d441f8ee310060cec22580df280a3fc45bd433b862a007c18a8b6d066f0cec5b7432386460d4c1cb84330c6e0cda225cc89003d10ce32a92cf06d61b2c97788350f163bcc0f1800b0ce617ac41183152a120c549e582ab27de283a19bc39706a60c8c0058655066e1954644907b17050e5e9b3831086a70c8c32a8311014a0d4c065890d27d20d842de8aa686a70e5c1a980de872f0c8c32a836b0b7a322431b8be0864719cc052832317722a6c57e82451766147c36988351dc62bac92c8bb686470c449b38433072d081e3cb831506464dbc9f88ed902da081c19e44338ce610cc58e832722ce161460f44338ce6147c369883f100610cc8b18b208867147c36988351dc619cc193925908660c545b844338a3e4b021cbc673014a2afc122800b069f19cc5918327130a0cde4118199862a007a052c34f0cae08ec3658337072e3fe441b8809086615ec2f5812d282a078c17088f70bf202941b0909d0332473a219c34f066e15ec11d85eb08471b2c09680af28290e5e19b834f04761b2c1c4c30505cd0cde32b86ab047616dc7cd931f1ff220d47718337071225344a086630b4a49aa1c4cff910821eac92594e0869f0d3c18d9489069e0c5c18d8a0907120d3c3698837101208ec8ea8637256d0e2600586570d960e247cb93528713002c32b86d3106e376c1a7831b072e07a477885cf0d1a2d2c41b800b0cae482406f838917850e5e02f920914410d3e355800b0cae3e6a19bc657066e07a418f882302e223b219bc171063e195c3118ff910821eac4769013263d011e02381e3066e19541cb834f063e1e0a1a7c397008e078c19b834f129a266c18d82991ff2108c41b434f808e078c32a8569069d0e5e19b8655072e258c35585690b6e3e6a1cbc655008e078c2b8834f8b6e188a19bc33715b62a947a181cd069e5154549434f8f4a20e4977863715c10cde32c8411261e23320d0d42521963c62082d4eb0376032e24f812d020a15ec0c880a9048a47747b5803f060a4704a0f81a1019630241d082c6820b04b408241a18af64e7c1228014820b15ec9cf849f296a0914378877503420cdc00e834f0cda041219bc49f296a09140518396834315ec9cf91dd0de21dd401f8305093e4efc12280a91bde3d3c0d08fdb066e45ec8f380bd135647cc43889ca848b4d9c0a38245007e07bc219837524a239fc9ef424588660e1c1ba94e7232e539c122803f240a10cc299849f07ca436c3608304886720bc8fe42458a6604bc12282c4883f00b42f4841e8843023c05f441f846e02fa124c4430cfa324a065d009296902fe32694df0ca100fe364849f0566003c90891f30bd2179c05f91dd0492107c09f812b007e49ec06583011fd640fc32740cba36e189432740bf893e48442f385e9056647cc007812724a23cac05f80c90196539c64a921905861edc8a64249893e48442f382b323e6003c3648421004604fc94f82490a660ef4adf80d7236e40fc1804421893e0acc00786c921ca023c64986711c19107e99f90e4857704fc25382bb02561b24a7f932a85770aec09f86c9083e0f94a37441f87e60aee01582bb024e373a15dc019094e04fc15d802b0d92107c6e985a10eaa0e8a20fc4a70576107c8ba85e4883f0c0c01c902c87fb50b48a6439998aa148463c429f9a62135c6c44143a926460c13041138226107ca4b90a902850a2614f868d0511044e24f90db0226140a0a7c14f0731044e08983fc8287050c4fb43fd894e00ac00c83fd2295107e24f914b0a06284428044178bfe46220a1c019003a50bc0a1440380fe01e4063950e87fb1a842fd84ca87f70d44609852117f90fe6811947b09fd0fde2f090230c8e18c21f8d0ad022d0fbe7278ccf07ae0f4472643ed98e630fc63e43eb8d8e45e213dc6410cca4192086c27b02190f9e6d08ce0876f07dc162407d80fa483c8a243b3873e371a1d8c49f0e8d0eb60af8ee687530c0c31f853501390e5628887f281d7477c07543918d820afc7e6845f05be4c621c7c573286250aa1c5c655101215b41b59029191d0e060f7826686e30c54a85436f83ee1d22077c30301dd0d4e1a983558b0a2f0a1a9c5a3001652247fd43518a56149406f43498d2e127c73886e280cf510497e909d025a0af4033433b8dd6161c28585aa8673148c96b432f9ade421a187c63505ff0c0c0b042f5858a177c2ec871e854314f475740918d6e0242002c3c70009010e00c804285270484602425fa06a097a0b4c1a502d10a3e2f08e0e851315b425a427f80460a8213ec57b2b2909d665e959e84d7009478f4255811e21da127c3f729b1092e35b8eb6848b0acc1d8423f864e459a0fcc521053e0dac95841dd8d6e)) (q (ReplayFast.packedGroup 6 0x22488a85570ab2245c2c0849d0ae6249429885951b9102060408089010a06143bb8f51125a061c040892d030a1ddc7a88089010a445448b918b030106160408185114e06044788083007224dc9008886830b020446881850f361fdc4968081010a022488a8917020a061e8ad8924830b23c40c1c085010e24020c0c081125a02044998181114e021404491370b0a03843f889250ffe032c43089168303020449988f1010a02244968887053244dc8c0939481033b24040416fa09a4482040c16f060605bc04080850112020c6b881851c0105be040816f010a022404183310306060445683271c0a061c6bc418182de02040c18331010a022404183251c0a06046bc4183810a022444988b711d222bc18b8fef0f361fdc05bd13711cd02060b780850306160404080b7112622dc45783171fde403c6c240b78102060c2c0816f010a022404380b7040e2404a0d879b0d121adc3fb855b116102de0428087047e2242040c0b7030649ec3618081010a020c9b9812306060acc3a48d3906ba3bfc69040b7830649ec0428087016e06341818df8831b22dc0428087066222bc1968dfa816f060c93d816f016e2244042808710f60a641698df6816f1604042808728360c9435986b70d6a37ec19881b3066a0a346fc8df105ca02dc6e14183810e06340c1829f010606046af4183834e060a0c2c18526e5069e14f8181053e06340d386c10c06020c04381a91ab20cc40d58dd71aae32c4280914f0a7621c20d4c2ef03520b72177c3271f590b764578325115906a604180870606355a0d3c1a9034e021404385870d66230c90188e28353180ca45818d053e060404180871ab6181c6a581a9201a35620d4c083010e0e8426d81a91a55063614f818d02de18fc16e939721a6351a16ec63f0dfa3bf49be418d8c9205bc37e8ebd047200b40c693f2853f0a7c323829f02de3bd404280830dfa18d431f94070fd621c469a8d430c0e34f214fc6fd280e34620d3c085010e23a400f92030d66060e31a87ea82df0d4c0b78d3f030645420b7c1a706a6020c14f80d901ae11ac233833505ba0e5c0b7917b1bae102c32486a106461b0c35f84270fd63b5422882ee853f069c1a9829f05ba3464041808725d235649cb8087010634640b78d2b1abe14141918d5b09b60e8216ec3531a320b7480b826285bb0d4c0d38432853f069c1a980830c8e0a7c36086c30d7e0cc43f5948b1daa0e5c177816f05b90e5e0d38353010a020c6a0844b1a850a7e3239397053d0b762288426853f069c1a980830a0a48b4207912100560b740b78fa70646109c1d084511b12360414f8397080e23a21cbd25d06761ff42d483c724ba0cec3fe87dd0dfa43dc31f839711f911461d080830de6362c26d8d32884f020c6be8d771a5e136c48e858512310b760d38353010a020c6a08d430de634ec16e8d38834f069c1a98cb51e4234fc7c7917b24ca00a4350859d0106022406c847108da178421387ea88971bcc69d44338106021c6b08d5f0de63562213cd83042e3542203c325003d0e86471832511850d4e37e90f7001602a41a9833b0fba1ff41cb890911ce231c48883150d4e20ac32a863912510e5e37e8085011244dc2c287f710ba0e5c45b88df1b0a126488388ae872f021404491370ff21e742c28087120221844604353810a022404388e9124e007c06f92b51201061e37e8186867702140438fdd06760d3e4738901118d0cee7a88339810a022489b432382de141436083a10a0e448406b8dd6830f061c37842ef9aaa365c3038d88847f223435b941a840f22dc456935d10f5066e011802b129e0b820c7c283160a0be203ec1610dfa3dec36184070566438c0c7875f00fa4e5ca40407d8d861bf47bd90e3031e173c7be811d080e142403e819a831f0acc1fe82ef14fd01f68718f7d00a61bf47bd86c30c7e01f420381b523e20acc34d875f214e04240a084ed29024544654818f21a63ea4429419b8c7e4bac5fe8f4d17e105b643e8c80809317ac3658059033626ac7a180590d96081c0b683110ce604148ef80a30092066c32a83610b7a4d0400f86cf106e210440487970f5617e40f1823f17c24b6c5a1423f82da189c188420783361954052831102da01641038ab306ce16f43138adc840f066c0528059047e29cc40086ab040d08fe3588207100208fc54c4207a26614a419186ce83370294339819b157e39840528673033629d435886cf106a3b8c93a8a9a833701642f586cb13560c44339816d23be028c2bd86cb020a01640cd854b24ad066e18886cb00b205b433985eb020a477c0518049033614a48549497095218a432586510cba08bc99c8bb516de3b7458f40a38946128420f80a3005d066e0b68673020a4d04367883d102630ac591819b0d7a290a0cdc31102da19cc3138c3a82db002c0cd816d069e19cc0b680df00b22fb400585eb0caa0ce42df416d8676322402c85eb0b7e0cec1b487130d1a147c3698837101217d40cd88410f5620fc401800b25ae1ba40b688350f1612643488673014a2c84103867308ea08fc2c693a51e82242467242078e26147c369883710821eac41f8803106a1e2c34886890ce6081c9f78a0c8677066c02c867306762fac58e835316da34dc51f43538a5219cc58e8c251c523c9c5b6433b9e8601642f585be864720fc401940a8337) (q (ReplayFast.packedGroup 6 0x438a07ac0390c81015e08586330032042c00e82b30d8e3f3402b82b30032042c00e9123148a0b2c26286f080af373c165401d83360c0c16180570d8e0acc7e68417050a03d400e857905b619b498e81fd02c247820cdc0570d8e0acc7e684170c22066c98e801d005d058601f854a8217058431c810a834b4ebc16540f580ae03d20b0c64106061bf40da8f8b02c10446320810b807200540dd40d181a2085a00ec057004a3aec0fe85790491006600c802b06b200741598027005a13541ab91770782035c06390f30d86190401c81bc803300640859063056604441dd40198216069400c40f996ba505200cc25302160b947c182b3057200648d8850080330ae427880191bc60b2438081b701f219fa164ce1102150ae6085905b077506de38081b70aee1732085cf830566042c1dd83bf01ae188430991b28217094c181810b0772190400a8d6e821700a41de4019a16243a400c80298566187427a8621299d00661648c9504a643a485882b305a6006416e81ab02163ea417780291f4d042e23082c905ba0f4c64a801904a643a418182b9005e042ca0a42dd84a60b241698c9521d20b7417a82c3206e3ee415c42f58322171470842dd8592410200cc2c90566118400c9041045a10f42be9500803300647d342d3a1620b7415982d31f4d0bbe70985d903f90b7664a90e921620acc16e82ef009a4582177c30321620b7464a812b005e013ca0a42dd803610ec01e42d3894e00d2164c2c921d242c41598fb3299e13d401a42c98c4243a2129cf830566094c14f82b30c820efc1de80cd05e90a7e7c182b30dfa18d47bd83bf09da138c39c42538c3a184c3108d1128024bdc0d784f50289094681a8142849b1bfc29f834911dd08fe99a8bdc840f4344920400f801e3b6a0d9c1ef042608dc91d41a9940a2964532813b23d2161c34884e0831b1b8418286410bf600e49f6884f0a99061e0b894eb0375061618d80ba830704547bf87ff225105ee31b806482eb02a42be903705964c042238fc90b963d3a05bc58b0cbe4a1a044c56b0b1a16aa043c6ab0b1a4dfa042c30500050206040883702f5020e43e8048810305d404081830fe2021404481051186456c463408181021e5c0438779016e020c0c18891240221ea043c0b7010a021c0d940818ef202dc0408083010e25440f181831122511443d41838f2e060c05b417581021b2c0c28175120a1fc40428089122244dc16d80ac830b022404287f1222a1e5c0c64175810202dc3518175030e15b40d4818512a2228418d94fc830b022404287f1222a1de40f18185113906ce48088ca8353022404287f1030e44540408a331251061e3bc8081122625440f18185146622620c2c0b70106021c18d825282eb1f3c0ba8797016e02140438901118106061b080ea82f73fe404041758112020c32a915e816f02dc38081751c3a21a205bc8e90102021404480b71ff105d60408085011205d4475803911d218ec46b8edf016f20dc3f880b682eb05ec0b88081010a020c18882b31ff220dc3a681850302078c16582db023a23a42b58174830b02047fc88370e9a021404186e90dce05e20c0c0811ff220dc3cb8809010a021c2f9868f116e0c64189417b8102236c0bd88e9007223ac32a946b116d05ee46d80810302224c0bd88df0a3e020451990ef11d505ee0bd88da830302040b8837703c6236c3518087018105ee0408571010a020c296817b106e20fc3a6880302f2502c18f88d71126091494988e282f7190c040c0850112020c0c3808102f6224c18f818511d215ac11f417b8352061c040831d010a020c0bd888d28f21e8c3a681790aca22720bdc081030e06a418e8181010a020c18181b3113e0b2485c91f11132142444d856f02f506ce0c381a901020214044912b0e963d4489b889c835306cc040831d010a020c0d481790aca21fa0d4c7510f5206cc0d4887928f202020d9c081063a02140418087053206cc12886e702f21d443d4901283671df43d39012835306a40f18749030106a60c086c301020c74041808706060acc31c86350fd606a432b85d1272217ca0d4c083010e221414c824d0ef61df43b387a7044e51c419e4187840e060404280890102061447489270aca061c06f81a90e9e1d2c3c78f5122b6155c2ac9227123a160434486910d8214d401f8501116604cc8a441a9840e061404089270aca446c4744187924e23a418e80850112020c14f4185807202040c2892911ce0c740c086ff0de244bc2b98909036624420c2c1810dfe020410380850112020c0c381a9063a0614378857312260a7e24c8e78830b0c742b28085010606140d341a9810a022404188eb053e195488a836b03521fd20c3c1870aca0214041831d0fde0214044911503021bfc378912f0ae6241214fc1810dfe245446f418d810e0d3a040c081040e21bc0c681810dfe020443680850112445448a886a840f02040428089040e21b489b818d8ff21e740c64207840e0c6418e88b6840f15ac04280890106081c11fc8e70fde44da103d12b06761d2a0d9c089010619541b5876103531f4421541a78d4a56420c6c081010a021c433890110d1061e0c088db225e23a20c0c8f1010221cc0c0893322561d2c7a8833912590606496870111e20204439831d010a020c2b287ef030106163a98178830302044398565010a) (ReplayFast.packedGroup 6 0x18fc01c80c517920bfc04e803115fd03be01c8a9d178e03145e48a2123aa201c3c580ef003a2bfc7258b4e81df00e4077863f179503be5e38a9d0cae03145e491ff144103b600e887d0621031631a8bcb018a00e45e380d18e0218dc00e8e1d0621031631a80c50c662f1a062cbcb011b0124045c6370039012e1be804a810318ec00e407f856606cc007407d840a180c34c869f28c2000c15586bb056e39c491282d70f221b8440983b321b501e60f481e30c0617ac3528a7315f601e403e869f05561a74a30944715d20c548a8855d00fe08bc186879d0f2e217c37681a70f46466c2f78b0d202219742bc8cad052a087c0a78e4680ff1acc130829528a2493203ecafb03d229cc0f18603288e2ba418a86fd22a2050c0f182cb241e37842ae8afb0d4a3c0432a8b0d1dfa3cda03cc6990d8239c41624057a44a0cc403c8cd280ab0204383404381021caa01dc0810e6900a60408708804f02047eb4021a9ca257ca2b8994803b009c18181110042007401d402180420074013830305661b24021864104f61784332808f03a2135431881f51e8e00a2021c2b303f607cc2fe94dd09a9008600e802706060acc01082cb00861b2401f80550c8223e42ed80152a85015636482b305960784a7393ab0bc2416481b921100aa013413294b307ee51a40dd4043803a009c1818019134e010c01dc66507d500860138303003200844d3803b0087190407a895103a500ee01086c716b1008601086c9222638a47dc80288043009c1818110803b0064013830305660ba400e802100763bd413d90bb20ca254447c94dd15da186c55c9355031a22d4338859880770acc0138303003a008401f82cb0076186ca138641002a137201dc02705660c0c00e80210596539c01f80191f424194140822f0c2a45846c79211009a08b4200849504ce07b433c86f1037601d45d88b6b135e06746074021a0ee073c832808f1dea46dc0fa9160803b009c181804320ee007477a9064803b009c02181cf20ee0bac18182b303ee190413d86210ca6363c0109191003a015c43e803b02dd015e0dd90eb200d010e00c89a7004e0bac18182b30086539c16580570c82186c30a821300421a8481b81a080af0b2c47c85db097a4fdc67c89068087017c8768ef504f62544a278bb11572379432e86b505324932013c2b3058a009c0298f7c804f01f483b8043004e19048db85fd0c99009e03e9077039e009c02b82b30d8e18543508edb15ce50d2013c08f002e008c013405780fa0acc02b82c51efa04a40919077039e01fc0478027804e5334068407f80fa0acc02b82c5039e3df409181290086135496c86150c81015e364807d00863df402b8ed1007e438c32081f50c2a4c9202bcf7d00fa0064159805700fe438c02981cf05de3e5203fc01900ae3df403e82b3229a04fc162805325b241ca02bc05f011a023c64a88bb11b2225c154829900ad01f615982c700fa0acc03f86c905f232542d080431ede531c81e812f225a190203ec2b300fe1b2417c8c9505fa05042d0807d00860b147be812925b21904853846309ea3fb4964407f8566010c03f80f525ee1b1c17c81af20c640fc19a82911e3645d413d407f9efa06ec02182b31716218a03ec04305660b1c76890e300a619040f786c725ee0be40848c95035e00bc2f193ab21a9010e021807d007e03ba03ec2b30d860b1c74686fd21c601f406a93cc80fb1b0c159807d1f820bea03ec6c30dc6010c87182b3058e014c178810921ae47c401f83fd09ca04c430a83a31dfa031406c84931609010e36182b300861bf431a82c50cf640bc159818e8087006431c8043039a1b0c02f82b30116418c7d9807f01fe07a408586fd0c6a01f40dc81df01da3e5477a828d243245142c48f991a89042e04586c30566042c7e382fc821718e400c81cd00be03fc0f48e15252a0b840458fb320c6010c36182b305e206bc86e8003207e0a4472d8e6d038e042c086909b09f5043673682cf1cd24c740869171068e399a085c3bd00fa181c73440ff81163ecc83180190c72010c361805f05660b3c54c8a870216078c94a80ff20221e943b3822703fe0bf40d790dd207e09a41488e5b1cda08c40e387710eb6084441d8603077a39a2085c0190d26451207fc0190c7218d403e807f00861b0c02f82b3252a3e5414f80ed85fa000c0d78223054603b2045c6390d860acc93f82f880af37f472d830b1cc9010e0468025011e005c0458c951176225c15481fd1b2500ee07581751df9006600c908f0085006601d83032976015c00c81170086122c02b8019022e0764021c1bb0216015c00c80430e62045c0b4859e8087042c01d830300ae00640b0935b0376425ca0a8117008603fc0b4c57d07e103fe33d8015215a38b48558e2319ee099c7c940438216015c00c803b0376425c1819415023a045c159822d01fe010c0b0935b00162544320867b215a05a4855857d092a099c0c540ff8216015c00c82b301fe557408b40ff80760c0c0dd80150b2e006402b803b0606042c0b0935b294e06eca0a8123056608b432086c72ba219ec0b4869b0c620b8c07f418b8da620dc3ef84b11576523c98b41698d8e0acc35091770c2a09520b0c057218606ea085c03b0606015c2a5854d204a06ea01dc0570032042c65481cb1efa3f6c8488169025a062c01d410b8e62))))) (q (q (q (ReplayFast.packedGroup 6 0x82410541b7a4962f620dac1b5062a2f620dacd2717b106cea2a8bd88003149c090947f084a00020d8c12118bd068e4ae89b68343011ca32419d98660e3432b8abc83370b3c188819b28422d5c15682cf0d6228a4a9094c117ca38a411791730d9d02d65e880b516ad066e0cd82cf06221ac4367883710821eac3cb947913b638a41178ed91315066e19382cf0d96180c0cd819d052a1c0482b865d13da19fa0cec2cf064e0c4435886cf10821eaca10833c83370c4419386b10d9e459c42087ab033651e42c289ce83371ac436788410f5651e44ea418f93aa4a6c63a418dab1a308a0c5c3ed13b9061e00e80b71459060e1c88e7082eb0dac1ce403b8f7e00ea0b4d527014a4ef20b3c235216e098a0a1c5210219043e18a90f881df048477240e19ce60192036c0ef11e604b4036853d0542134c27e406da6ce2f5497e9441057a04b42bd88f317c601b40f7827d001e059c9a1815b01c22f72036c06d288204b42bd863b015d01b65f1936717aa04b431d8be70d4a1c3403684ad155214245ee865705d903be0c389a08167015c00e953d00e6500c1988cda80bf3a1c0598cdb07b20f5c74283e11d01015e077863500ae03bc37f81690de215cc8f889a70286007402f8baf135a2c640878bfc82d303bc02b8e710d8214e448f912f02d205d40c185e104823c5c35041838286007402f8baf17fa2da44d68b1902421cfa0bac0ef1ce2015c29c912f0dfe1bc434d84a503060fe47768174830703bc73884a7003a3ff20bac5b509fd05be0f4900482d303bc02f86351819053e0908dec8287015c76480ee821f47ec90e947880af007402b410d8b0a060a03ec6a70b0a043a02bc10d00be03bc0a781cd0286015c32a82df17e1015e02f8b191826053c0e68baf028601f419386a501de37144d6857b019604b40758e71238254fc02b407d864e1a9435b805f156e0c6c32b807c8287002c02f8b19175e0c9c60986b7181a0fec715407da3c6303203cc6a50cae335202fc05f00f201f407786fd1dfa0074897899115f62d2cab78baa80fb03bc31c81cd00f2050c00e816915f62d2c555807d0f1a2e8c0778639039a1a9437e865510320e2c74890f71749010e2c5804282c3195442a410f893246ea03cc05f02c2050c30180ef003a053c0e685d102d21bf4198807903c6043c1028ae9062a4b3432a8b0d1dfa3bac868896f162a2c4c6d58b0e821f007481a80dd012e0b0c8598ccb1b3e054c7244079803a03bc0b083310dfa1bc40b4805f0c06539c03c820500fa037416580971ce21b0408782952a06332c5d386e11c91043e1338261009a42ac11b810f230e19fa03cc01d0662017c2e88161028603bc5748079062a386c96686e10caa387c04b8b0d19863bf40a9896f1bda2c4a0b4c01d24490586077863900be050c0e68161030a007453982050d661a940b48bef06e22a1a0b4c0ef0dfa007453983271dfa45f438c82ad150d05860a781cd1532050c02f90ed0175053e31c80ee828715748a880ee821b18d4077c0ef021904a613780e90085044624c858517ea36d2077c01d01de2bec11486330c2e2ebc042c205010903be08882291466007400a8ff910821eac80980ee822304a40888ab88253303c00e805f17622c6c4d5935d0072161460a4111800e043600e89aa82173d1c77a88308213159440c40ffa602053a06dc20726ad02de01c8a0702962984830914714cd022636688410f5620fc40180ff228229f45408955011202dc10180da81ff0c9c10289671d6503be539947912b5036e294856b2002502c2d79013203a196c074888b007503162c2801e81430d6c33f400783ee18ec31c800729ce0dec00e8305076d024615380a0800f18ec00e8639060a18cc0a18091049e18ec31c80150c7600e44a886390c66024400181a3018a000c0328205000e2c6c593847707cd03164a880390c7218cc0d18a07145a418470b858512ed024631c94be809702440628c71124207dc519806501b6101482a804b296239c44a740db8122031463881f71466019406d81f105022f4c1b78b37064e29640778e712a7a0cc40d840ef818a31c40488a330c7a019206dc0c518e2024449081f714660dec03283b706de10c2062cbd3018a195461682db18da036c59b80ef10be1fb45c640ef97a60c9c92c8c6681b7036c5e940c597a6031406dc07500ca026c5c640c5966e2f4c35280c524ea070443e89c918ce4fac5c640c5966e2f4c3528859018a31b45c68c67062a1072062cbd310fa53ac4e49169189502460628ad101de31c432b8bd300ea296459b81e900d20c9c04887a301b61974117880915a203bc63881e90cae3b042f940c580ca2b4474a80c481df2b4431c8065007203145fd8c6c818b29645e9924b171900c601880df06aa03bc5e58031291203145e480ef179600c406f800b0d66445a077c03101be0d540628bc9144201d457f8205169e50141568c0680eb18fc00e403180622f2c38080ef03c601d437840ef80622f2c7fc8837101200e45e380c51792174438085f30caa3bac5d94031944203bc01c8bc70e0203145e4863f174a01cc01885390d82025c00e8aff040a04248ab81e3021603fc016834d225e08645138ccc821700749e78f170596373c1f781170de242ac12f41098caa44bc5d940ff8e020ef4874923101ae325c33f40319442) (ReplayFast.packedGroup 6 0x17c0b3817b0152562400e417b82ce017c2bd913f02f6017c0b380cb00c63fe441b880923be0654051819c832b018c02f8627186231dc32a8f3d1de6065402b419d9ff220d4771819d16e218bc614419d80be15ec7fc883f100620f43e288370f9e202432a83db00ae4bf49d9944082f7059c031805f0c4e2f6c5db8181259d059e02f816710fa04ec0bd8b9300be018c7fc88370fbe202400e8489003e2df4936912706c21a3494c85f5023a1e1a0bdc16702762e4c031816705663fe441b8b7107162df20b3c13b00c6026c02f80631ff220dc4048bd9006221f45eb8c89176e15f405490d9224e42b42238dcd20d904ee519806281c30d841b383b500ad018e09d805f00c6038499793c5025a0b9c8c584fd0a7a05da070c06315b22984070829917b903860318ad9172e0c5c0b38c7d14c207a409d8c370caa1a9405d80e11ddd05de00e809c80c70674530806302ee05ea0cec1770307022c0324177972e298409d8c3702ce31f432a892f00be05dc0f181ef2272201c771878b1c962cfc159801d0306032c007944b18d22f743178c7883072e5c09d8c3702ce31f432a817703c644e440686a5030505de530813b186e059c63e86550d4a017c0bb8807101a1e2c7258b3f0566448c0c1cbdd278a19d20bbc16718fa174409d8c3700be48343998057288231520b3c77500bd04ee02f813b0eea31f209dcb9702762cfc35b82ad065a2f7418a816714c205dc30194551c2e357438c87a308ba08043cb82771db105de09d8b3f172e2f7418a832d055a1adc4bb871882cf2e5c5ee813b167e059c76c822f1c5201943b58a6082cf1e5c3d1806914c104ee09d870102af3bf402f414790fa017a09dcb9717ba017c2be892f18f204ec56c80a90566007411984890e1a0e64936940d18aa002c1b0837328aa2d843d18c690fbe1b2425784b7092a04741d58f5b086904ee63c8bdd172e017c09d800b003a4d9c5b08c688277195c5cb8bdd064a1a9466a8a60827302a42f985f90b9e0d840b381391f91038e1b48056810b4fb426a8237070210dc315405f810a18fc02f4085810a2f740428a6101c631f435289d300be051c56c81e9200a30dc0ab816329a604ec03c4157810a29840a38ad90532038c63e86570d4a06e4993823e828f02140a387a528aa2e5a0a3c14729d6021402f8147048a31a463c8b61172d051e04287e11016274c0718c7d18aa0484144859b186d04ee1928b9680bf021400e805f14c2018e18280b280bf017c00e805701c6018c09d89cf167a2f6462880730a4a04840ac938b28f104ee02f806300ae01cc09d8999132a051c018413b80ae017c0318073003a04ec4ba94391652051e1b485250e8904ee193805700be018c03981b91c2e0cfc2c087a30f4a1f7c3a087c3028e26f41b48525104e0f740ab89b3073e04cc09d912f138e002c3608d05095d051e0dc8327067e1eac70b858100be015c0a385090a4a0d440bb81a7193e307a0bbcc9f02ed051e0dc8327067e1e943a08e170b02015c02f806300e605640ab8121027631140a3855d001605dc7db85391fc612348208cee828f015c02f806300e606e4193833f0f4a1d040ac81210f56069c2cd8c1e80c7007402b80e31296297c5128a4b29ca27fc1b4852502424e04a3c405f81c6017c0dd801d013a1d640c191dc80bf18d437e8063003a015c0718f8b2a7a06ec126853f090a16c4245867b21524ee4198821900be33044fa4063828e06740da806303de067416081b30dde1b5498d41b39e721bc20cec06303ea07bc76d88430375018e03182cd033a06cc0dac4c10db506ce16282b50e761bbca15419d898a4542031d205003a0ea404e86d90dba0d2486d90d10a0a0674165953b0d3a018c325419d825e0afc6f48ca321e648ca071c00701c505de7cf8c1f0ae226f2071c0850c722b64530863b00ae007459f8bdd00d20a643d287670c6625dc039822a810b021400e863b010a3fe442087ab106e00740bb80e3037205540d980a525fe058c0ce94e483672a3ca2a8aa082ab297c5c981b715ad021618881550c76185c042419d82ee038c1888ff9003a21040de87ab014a058ca71924b132905de0bb837703c606745de803926ae3bcc0768637036506760bb81b9104505de1bb80e3033a07cc0bb801d010a18cc10e417781c618ec0ce40e39ff221043d58177036a19540718b7128aa2eda071c2db01c506d60dc88230aba44fc07141b3a606274203fc01d090e110c29e807f1f1905de51981b51725038e51980e3062205560cd8b3c81c728cc7fc88410f56038c0d98b9281c73fe442087ab107e200c0aa80e3007e05dca2a801f0d062e1a071c1551ff221043d581b90016208c32a817728aa007c5be812101c505de4c393db1399038e7fc88410f5620fc40188370e9a00741e286ab28aa4cc40be88c514262df41a18eb326fe53d40cb80e3052e010a0aacff9107e200c3a188370fbe1d34167823b0372071c005899917ae00c428f8bd71cc61a0c090947f02ee05f40aa907121f9071e7fc883f100600fc4cc8bd70d062f320dec86512fa54b20b1c16309a5021600e8057037200e43198085144a29749a889fe810b28cc7fc88410f5627a44a881e3146606e40de808505320c9c9a58ad4810b1b2c0428bda8383183c30686f3109506f67fc88410f5640549d288b88373)) (q (ReplayFast.packedGroup 6 0x16148f1882b0d123d4477440e5825a427486093bf09fa13249e891d681a303445cf40dd8932159c22440d38032168c0058c5f0526050c4ee40d197ce0c9453594570f423b8c00c92591e2a060c5a340cf9a120062061c40d213e3a7205ac1ef1bcd023608b83ff00ad012e04680b5011a030c31a804a8187288c1028603059e023421880dc816b01d4580408d97aa01fe365807f1ff220dc05a8bd1011a00c49ec8827176a2d4400c85611bb6045454f408d816a02345e840b5829601fa046c07f0bd602d4a20800d03c62ed432a808d1de6012a05ec5f906c2239409c80eb176a0dac01840b5803a0112046c63517aa034431a808d17a901fe4cb807f006202ae355929b003101fe03f8015803a005203fc997001a0ddc5da807f062218ec5e8407f9ff220e40f186a311ca0acc3558149153e28cc0f7800f03ea2f4432a8ef301a6012c2e78ae7234101761978c9f037501662cb8059193e007a02cc059001a017464f80ad13b231bc3f28be280bb01640068c9f1ff221043d588351dc620dc3ef80ad01ca47ec0aa899a80b301642f5830e80b317ac02c805d1a3606ea02ec331060a02f47438da91d1e4f9202cc331290e06ec68d8305017a01367c8939a801b18fc006804d037500362bc837f088a44d434f853d06f20134006882902c501360068ecd070a00348638597009a0cc402c404d809a3cb202cc305017a3a22026c05925090036244800d28e601dc1bf90c70af20134a68853d24da06ea026c00d0af20dfc936807f03750036006837f28e602ac067804d00ba049c70640ab801a1a6c326805d8af250ca006c37f0af211140a284cd094601744b8800d03a2510202ec57906fe1334251843f088a51cc20680ed218e017411c8ecf0215017634b801b03ae02ac06180b500b905167de947281db1a7c8ca804d019d02d686b814509461332044c69b12d900560228951002a17fc8b58039037500560ca817b016a011451985eb0d96015c00a86330072185c3558ff90a5e000c42087ab02ae03b4034808882af1b2c0228015146645040bd86331ff221043d580b50c2e000c01c800b00ae14bc35581950bd6208c07680890cb2055a0cac17b016a011436580570d561b3c41b8835107e1f7c7718803002a00e40ca852f01be00642c28f8724ea25ca0bdc0b500ae1aac01885230d9a20dc3ef817b032b0114a6e8a3312a207ecab580570a463fd400c417b8d56015c0228a330062148c05a86cb002a18cc01c92df0c2e05ec001819511fe287a0cac5231ff220fc40188350f1620f440988370fbe20e43518365095e1a34348819b0292279455381951545066e7fc883f100620d43c5883d1026250c4cf899b032b08149c690bf1a5905ee57e8a712282555a0abd01314e903b60228a330d96015c00a80391f624d1c297931701da19644f09479127903b64a389fa816b1b2c1824045808a03b40244093a61a429a03dd163003101160228093016a017c09685510d56142436788351dc6055ca08807a82af011405a809300be032c35586cf106a3b8c57a8b3502ab495400c41478d3e003a05ac05f0d960e2402240938d960114583819b07120114583819b019602d203dd27510fa01ec031c5850031017e0cd86ab12f22c1c18e95212249011602280570a5e1b2c02f8b07062a0c74031897880bf011436580570a5e0c140cd80932a7a28a4039805e81270c54031c30500ae54f402f8073142d017e671887d0a99011602b852f008a2c1ca90921f23b625e443e8b40808b015c3658305008a5484a9e8a290662526a022c0570a5e4b0200cc0630c720554031801917b2051c581804500ae017c01883690a4a055c5db839308ee2f5c5a98331065a3a8c29c809282af018c37e815680bf018c123805e82ab00645ec8019144a018c37e815521ee017a0aac04500ae01cc00c805f00620da429283df0f821f7c4138efd29d1024e00c804500ae018c02f8e71144a54f4835807324c200c200cc19500c618e400c809328aa2e4a049c01918f6051c59e8a5f0f4a1e3c53140198032024c578814780ea018a022c63f00c50066031817b01260f1400c81471676018c19889ff062a0c9402f80730a5651543d18fb5164215f40228efd19b61b7c677409380be018c37e8efd0126290487b8a4b10fa2974290819c8127017c43e8155059e017c049860304a20814031832706621bf487b80030c7e1b8402b83511c91024e02f8063064e05543ab86fd0d4a3b2431a90f71dfa31dc6298c350caa2e54049828a833b18fc7708056832b18d4031417b8c7e015a0aac1550aba45440314155864e059c02f815510fa2b520aac063064e017c0aa863f00ae05ec03c8f6b0a562b147709397157905ee4f781678d4a42820aac3270d6e1a940aa831b0cae01e452a8fd482ab2b348418515126904ee295805680c7018c0ca813b0476017c3ba8154827704ec0bd819500c628cc5c9413b80c6059c02f817b10fa06540ce832502762cf463a93b518ca297c0658d3718a231ec28f88a2833b0654031816717b22c0c512863329822f6a0cac06302ce020c02f415582aa3fe20bdca8f1542026c031416780c6059c0bd8aa101362a3a0bdc0631ff2059c02f877502aa21f4052415590821eac0aa416780c63fe441a8ee300be04ec0b3857b019605ec5ec8c65227e31d43178b9282f7) (q (ReplayFast.packedGroup 6 0x1a8c00c903325cd010e012803100463fe442087ab28aa2db2012c041002a0f140128ff9106e20240f1802302ae010c02c89b110821eac02a945511790166021851f0ace168c01180251ff220dc40481e30082055c00a83c5107e200c3a187df059e17aca6a8993010e04848fd8e63188e12c40ac820d089e126c0378a790279010e01180251ff220dc40481e30082055c35580431ba2264a021cff9106e20240f18157002a008c05589b50e02123c021898080ab0c7442087ab107e200c28f8f8711f60cfc1a1844f033e04a2020c02503c600440fa81ef00b201dc3558ff9106e20240ab87df1072008c351887d001609e43c4807f00f6242c52180190da236d4020811f06c617b4940801f1ff221043d588351dc640449f0926b055e0a7414b845d0b26015203dc83f100601ea03fc2b31ff220dc3f88bb911ba225403f86c901124394091812b02b6033a03bcff9106e20240ab82b30022008c37485f30b9e32f443e84d500ee2ee444a80bc80ef20fc4018315066e007a02ccff9107e200c365887d015a14b403d402580460acc1658025023a006402c8ff9107e200c41b87df0d9609e42dc916301590166365801100460ddc15982cb004a08b408e801904fe539c7fc88370fbe202441c86a30caa0a249738031015a0c54929841f0c5255a45bd402590fa0dda011c02500460054244801105b60034365854700b2030c03b4059802a003400882db0d96151c0e18489003249b4005867305663fe441b87df10820b2c048811d1e5e16e402c95c30062090c1cf80b9137501de31b80770912029412d823d0882191c05040a5ab7227ac1ff40779e76095cae18e292b71009600a8489004654cc00c801124da0b6c006867305663fe442087ab106e1f7c36586c906be18dc012840b016a0214152905100ee085c0a0803129120c042dc81ab023a04ac07c4085801a0d7c05a8637042a1b2416d82b3010a07d41618089005e04fc095927b2ac1021616580f704c219249fb40778d920acc14a82a520a205041a08321060246a4ae74025802200543398489004654cc31b86c9003249b400682b31ff221043d588370fbe10fc22080a700ee00940428295054a3f0c12c82cb1bce18ac08e8217027e16e4180803120664b52042c6ef0c6e1b2424482db010a19fc34d85e90c52509c09f8d0f2ac1010e7fc88410f56404498493e0804b005424482db001a3fe442087ab107a204c28481c92912570c35585d1073e1bd430490110cba0a548514023802a122400882db0ce60e0c0218067004a008c0648c93293a413a033c373070612240068067281a15f405482db0de2020ca8e8f5b086a4fb2041d559058640dc9ac8fa080cf0aec098951c8087005416d800d1fc20d847fc88370fbe00646da86cb05b6005400680ad00433d9400c401180ce17ac04180111ff2168c41f8841014a200c3d58015008e0f14010888f150a278c54486ab001a0d0c19f8a8b04de0a74195851f11f6010c9bf4021810600442d180a500ce008469389588043020c00885a3002a3fe442087ab106e1fc4a2a8021001a00c419980188107042443e80a522b2019c041801f1f6a2a22041c87d021200842f5808322b20acc05780a50d964f6c0b240af8af6448c09680ae82130bcc2be85eb10fa02940418ff9107e200c8ac87f10fbe1b2c0848489001a25c422191950272058c55180ad27c2197429380191d2e47d20b1cff9107e200c2f5813902d2044600c8eb9022200c209cc0a5003e2a2c28f81110031042600e80828043019c0528aa31ff22a6c7da883680373b8c1124017a3be04e2008c18b00ce17ac00a8011002e003400d83771ca2075401081090caa058a084cff9106e1a8c084801882c7195cac5864d151219749f04021802a004400685eb004219540d140218d46019c7fc883900220054006802102e2058c19289808043562c0b889928023004400a8ff910821eac41b80670336008497f819512ad0086a7183250041066e4ca92ff12b1004600c80670aca004441182db2b15004600c85651ff220dc03380111046195400a819b05b62a220cdcff910821eac0cad3e12022197414a90688317019c0528aa31a4e007a0c1cabb191a34a20bdc00d002905c69738018829318dc00a406782920acc03386e9291e1aac0b892b71de6078c0bd417180ce523c0a482b30d5605c40bdc2cb023a1b4400c417184da16da0b2c2b3015a0e2c55f4149829229ba033c5eb002a003403381a1288204b412e40678d56005429e8066802f005429e800d071e005c8ef81fd06ed019e00a86e90d9e20dc40480670b6d058e5778eb32b162a6c26c80a482af19546c34149859e05160418310827314f4072411582ca2f7a069c36500ad03465f38139022a27740698ae3027203446414139822a21f44ee4117805a09aa08ac019022a2e7ca928139036237b208ac115003215940b88c83204e1f341498b4718be00740068f49020a062a08ac0190aca0c7408a90272a4a045a08ac115027300642b28b9f2a4a0fb46cd8dec822b00642b28fe5021e2e7a069c11501a63104065800b1fca317c5cf8c8328aa043c3d187a90fe2200c00c90270932154c20a85ac81a7032c0698c82822f0cfc7ef8e5d0f4104569488c8318e6161c7f8885f10ba1eac40185151ec5042e3d187a10fe23b8c7bc40ed8abe) (ReplayFast.packedGroup 6 0x17442ae80190afa15dc2bd81d302ae007c0fc806e82af074c32a81e101b2055c18a94d683c317440f081f90255078635986550d4a478c78a831510b200c4404873283a7033c05e807f017e161419281d31e29074642387f703a107662b08ef883af1dd400041d5a73221820e9c85d100621820e8c5cf0d0e0f0a0e7c0d91da6012a066c0d7018e033467e41cd80f6025403f417582ea03da0e5c55f0ac602f205bc639016d07264158f5107864a9c35981c7880252cc03241bf8b0e06747c3405787ba015a0dec3cd00ad06e61e58056836f0f3c02b41b587a2015a0d9c3d500ad01c6038805683630f5c02b407380e6015a0d7c52500ad06ae1e4805683470f6402b41a18a32015a0cfc3a500ad0676288805681e3147402b40e58e2e039200bc63b002d00f6078803c83370c5478141958d4a43120aac56b02a9063e2b281be82ab0c740be4141a262156208fc5550ff21fdc3ce885d1b65045600e813081eb404c024409d82aa010c07a8141001a02e400e809d016503d60a0811f02aa00642b281150a620de414381550282047c00680f4831b015406d87cd00ed062e1b38056816f02dc012418988ee015a0c3c0070001060e33f846f011906061ca805682ff14248bf40d190b21be2000c00101a102ce00080b282f700040c3417580024d8a036c00100d902de00080b682e30004a14416d800256aa0b5c00102fd05a6000818880cb00040324165800235ea0b1c0012b790566000959682af0004ada415580024c4a0a4c0012b4d05160008f2c82830004a69413f800212b209ec00108d104e60008f4882630004a01412b8002510a094c00127f9048e0009328823f00049934115800221d2088c001114904260008c4c81f300045c740f7800231ba06dc00116b503660008be2819f000461340cb80022c9a064c0011585030e0008c2e817f00045df40bd800230f205cc00112a502d600089b8815b00044ec40ab800225a2053c001161502960008b308147000453340a18002222204dc001159502460008ade811f00045544089800222a2043c001168901fe0008b7880f7000454b407780022be2037c0011709017e00088ce80b300044d040558002263a029c001143501260008a48808f000456940418002296a015c00113e500960008a2c804700045034021800225ea00ac00114a5004600089c4801f15a42908174801310bc8a94001801228cc00885a3001e0004a9380190da620fc40191630021000600a8001001251040fa81ef00810046010800f00222f7c43e8000804300040a4800f25de05b2008c00110fa21043d59455003d0026000814b1ff221043d58011001e0024549901316ad0026004800f000221f4a9380211ff221043d5883f100620dc3f887df0022044456d924b17bd008600792bb00123fe442087ab106e0004351887d0016206460080210cb22a949ed8a92804300440078b75004a2eea004c17b00021b2c3ba857b084500060008047002a00841bb81ef00460acc0248009058600ac29b95691ade1a6c2f38eb502d604aca8e808f192619c4ad2402b804600040238a33001e1c0406d9421104600640a48015091e00841bb94eb227e0acc7fc88370fbe3124029802b0d2a179cae085c3014900ae000802106ee00547fc88370fbe28cc02394eb0032003c38080db2842208c624805313d6123c89f81ef017e194401585052346170c0464053891e0ddc007825704b641a432e864700a616e46da84190319014e007952320ad002600080470032052400a848f00420ddc3808b0529d607bc01182b3009228cc7fc88370fbe003c7be8009023a55a4865948118920e6c05f82f70b72096c8318c23081e106a023c0210002008c519800f261e003c7fc883f1006011c01f8c6b250a16ac08a4047801e0064a938054800300040108bbd00320ddc7fc883f100600542db882300a6011c8c780d90cd2103c89e8c010a5a458a029c63b2529011e00c800f017e176c60080470b0a56ea000c02106ee3fe441b87df002a003c01c9295227e53ac2ae8019195602fc95f869b0d2a429c02988231576060cabf8000801300243af81af0505008616d80151ff221043d58011001e016431d802115b6404c5ef4021801e0054006863b2a4e008202cc00f002a003451995270d961aac010818f0159008e011800f00bd00061bb92ed001e2b04000896480ab458c08a4049846607d41bb40438aca0062020d1df01d615ec09683f323c1009600793db24962b6a008c011004718ec00a4011801e28a404d8a16801f0044011802500861a6c34f84a100820ddc0f7800f017d010602081e3009101060208ff9004a004441b88090caa06042fc404980864224012404589421a6c21080a2808700942f586cb008601140248ecd0621010e01280410caa3fe441b8809002a010c011837703c617e41b091350375010e2bd9441276651f2007c08f001d010602080250046004402180cb176a53ac5dc932320bd010e1888023004a00440208ff9107e200c01f89930be22ed2020c023004a00440828ff9106a210477187ab00820c9482b865d1f42010c9ed81551855010e8088295002a14f4649838e80830094a758023004a00440828b6f1ff220fc40188371012007c2c385131f0e26043138b770ba200540758961288100960a28041004a010c32a8ff91072)))) (q (q (ReplayFast.packedGroup 6 0x1e2024c021021600fe89f800a801f008401788190f46003c03d901301b5003e01088190f46003c087808e801f0084085802f249602fc0eb81e9001e44fc06c402f802a1a9c0108025009215b408780528043008401f81390072017432c814b011e00bc00c405d804200fc09c863b003a032c05f824b00fd00fe00c8021007e016c03f403f8042017424c803f0d6e0cb415686e50dd2019c6c286f70b1e197403e822f296e1e643c7881f05ae173c0ff86050c96019428286332592000432a80c280fb0cb435b86f70cba36142c78581055a1934327866b289e1a6c34a85050a9e207c000878d032a0b6447080c280cf1adc42c87970e1652dc1178e2900ca17440c3405d8042016c067403f804200fc02d80cb017a007401c870100021bc431b80ec807f1ba402d80bf064a00fa02dc655030d00fe2c280bf1eee218201ac0f106890086010803500ba00fc3208efd0afa199465690ad0cf203fc936403f80ce0b6c02d803f01be00440528c03003100fe02d806702620b6c01a802100021b9c071807d01e2027c9a980ad0d6e1fb43fc80190932057c0a0803e80fb1b9c03e80d9014e04a40ee407d8fda1f9c6da801880cf00d400e405d85b6016c01a80210002195c04d93d50122038c02e94b300ca174400c86b30dce12642c28db51a2a4d943ee83091871017620081250031016e16d8035003a01bc01a801f01e201dc010800101c604c41a28018806b0b6c02d80210002195c03d8035008e02445b0808e80b700d402d805d00aa0b6c07c806f01de007a02ec06f091221f400f81591efe006202dc03505b6017408480f700b61b9c00c81c30219017616d805d01be2d84018405d85b600d424481c300b615f477e80a909662674a06926d0106100400c83611ea6064202dc54700b900d616d8035026218dc03286b300321ba401f801f01b6451c03b403f80ca00fc156808703da029a01fc0210002174402d803f010e01f4052405b814601f400a403f855a1b9437482051556301c01bc78d0a9e006201ac0210002195c01a808f02d2006401080010cae18dc03286e7006e21f404894750b0a41d201bc0210002195c04d849900f61b9c055802f02be14dc64f8581023d00d601080010c6e122407686f10886019c936843f0cf20212010c039029618ec00e80070c66006403280b70042036406d80591806029a010c131005e515c3d180350fe2021c0528021066601da01ac29926ba066c062402f813601ec0488dab0155008e24c81d11ded00160828023005e00dc002849f02e6190404994b31c5219942f085790a0a3bd4964402380460014017803f02620cc418288d52a7a336c0d18e870a6206ea011c02f006e0004002803f006a0cc40988305294e235466d809d029219ec337805b00e601c47328e8b0172008c012805304e2385c773815d02ce11740134035805e00fc1828034806f020401b85ff29ba040201bc005005e02048ee80372295020601c873c806b0cc40988e84800b18ec31b802f048a14cc7b3813d005e14cc7b3809d000201942e886a5001a091409c803f010205ac3768789108e1d4c40b8803239a00bc2998f67013a1acc122800d095613441b087592296006408e803503d2081404880ab1b8e16b4002817c806b027401a80b8810300bc2998f67013a000403285d1001a091409c92cc806b058c0be402f8c7e18d429a803f0d8202241d8849f005e0d34040906e805f14d401f86c101120ec49078127025e3dac24f933b0f261bbc7c582c3057e43cc4248035005e411c0c14089814218d404440a18a6a452c31c86c1007e127c12283e5275e06b2044c5352492452c31c86c1007e044a040c0d70eba47e2017d4e7194600ba01fc0810d9200fc24f8185025e0664000803f003a4d9c24f86c9030a04bc0cc813d003a4d9c24f803f0d9206140978199013a049c159921123e618a403280a1017602220ccd0a70e910616364803f093e0acc00e81a52725034634480d082af1a9c0ec410b803215f42bb857b02ae042c0ea8185006202fc0cc80d883ab042c0ab8577003215ec2be807f003e01bc0ccc6a701bb148406e4185864a15740ab857b02963f947ef410b82ae15dc00c857b0afa161405e801f01be052c000810b01d9055e2bb8019030a16142bb81850af615f400c819900fe01bc0a5800106d6055a0ccc1d70afa0c5405f857b006215dc0c2801901da0dac2909131024906160cc80d8829f053c00f81578a4207520a7c315060e4e3c06c410b8032126432a85770d4a157441593051dc6053c08583250a4203620a7c585021e0362085c55d1df61bec32e94ca81db01940ab80650aba05240c2801902161954076836b29ad042e00c8185021615cc2ba80cf017e053c05a410b830a006437781e121a202f405f80b50b0a5154192815f021507860328019030a078402c80ad064a07b65a48f1483c300640c2815f03c200c406f812b0b0a042ca2a41e1852603640a7c325029d03b60a486a50caa07840b280b9002a057c2b980ed0145078632a86a503c215cc00880310256083a0f0c655082205242ae857f29ae062c03680bb0caa1a94359832523c63f5404881050245061600c806500aa06142bc857500de0a4c00f418580a6157406d818500f601540a486a500fe1954713884700de200c082857301f2074e341801e82af) (ReplayFast.packedGroup 6 0x1c00b800723be001400c81230b2e15ec00a800d001e04b407580e507c60fd46dc91c319fe05346f5401b802600340008007000a1954061807f29d62d8405e4015804a00840038005003a00540b8818c802b00740a4809d0042004c0068001000e001400a8655018602d405e8703019500560108013001a000435280150316006a012c0070042003400291df0a96039200dc3150d4a1bb441591cd0f3a006a008c655002100863808915000d004e00380010d4a0014025800d017e1954012809d0292008400994eb01b100960038029001a005c003800502ee02cc0124029801a02fc0038005009603642b480210a2e062408a8930804301b4003400d804200340dd40218e024344003400d800e003400291df025a347c0bb82c6802706240c0400f8026001c0028021001e0b9a010c0290042001c009812d23be045c07581470076004c003812d23be045c0a393bf000a152c43e801280774bf41c383750f8e0c12010c007002604b48ef8001000a019401d80f900f6067c07582a1001a0d8400f81710a2a008403f8655026a16aa01dc065000e004c096857b000a00ec0cf800d002e01b419291c316c2024400392fd28820af4006812d04fa011408d815b0032072c9d1403b800201942e88007025a477c002804b008e0c54320800d28820a8406181e301ee19542b492cc8053001c009823b05ce0014007c00f02ed008e173800502ed003e003944105c2003a009c09d00021a94003801300460524014807f00b620643ff8035a9d6001c00280f903a60152014c013000e001401480bf018602d41929247003100a601480010d4a008c02d800700da0274087402980460004352809d0292016c4158ee3103a20340d3879d0476001c002818b022a00749e492731faa1bdc8e685f908b21a3c0e282770619008e0118169004600a402c832500a900a60098139027a027400086a5005202fc37687ab01e900a60118013027204f404e806100021a940038005012a00a4070881d0dda20ac3e887ab0ea63d4401a8429089a05e40cb8019258e073c691832906860a6c01d403580021a9409e809d002604e4003802901c220643ff86ed0ea602542098179003216b40af801e8053008c0098139027a0274000809500c21a94376805d085a039c3d58753089a0d2c0bc817d032e040c01a81eb03ce00a401f8343004900fe13780e908a500d6352842d01821ed481c80e90ba61dba011c013004604e409e809d00021a9400380050056012c9628018805702740b38000804704e400086a5011e032410780aa8027008c009813d000e003404e8001000a00d4015803f00ca067c8ea8040807f000432b86a5000e0014a598acf0802006409192ff01a23bea015c007001a0014023802b033e1ad43fe80651dc62b3c0a286f8806b203c401880b027a027400086a5252e00ae003800d000a011c055819f037e019456780908027008c003800d0af2001400e833129d642b401580190026163c2cb8cf1036e3ab2015c00d012d008e003800d0229008600f856900fd00560038005018602f4065890f00fd004e003800502e900460c594d6801f001c31d800d288209f497e82bd015d001e010800f000e00047f2801100de036c02f8013013a052402a88191056211c3ff8f510ea200541b080e306d60db403f812104760064011818f003d008e6e28155254e0ca4195884d0b590056010881d101a20643d1927300ca51e404580768027003c008806f000e3f94010887d0016006443e801f0026050c03f401390fa007c003800106d60054009801d006a01da00ac585029e0372009c36b0c6e01949398fcf1e290046008887d0022006400780071fca00040058021021e00c406c85210286458c05f939d0ffd004600780071fca008404e814910321e8c008945500b1004600780071fca00640a48021013a20643d1801128aa00c2008c12107d1003e00882db001d00460058011027e004c04d801500461a043428fe50c76007431980a500ca0c9c89d4023802a00849bb40138016004409f80210d4e20643d180130bc200640e480910146492c00f40138016008409f86a710563d4400880650d660124088802b0122004c01f800080271acc353881d101a20ac7a885d124e64b340f2801900464a9c8f18d09020e004c19383250561012603286b30016008409f86a710321e8c0088049000202ec051801902ca478a024c63b202605ea008c13f004200c43538011000200e400580d9108e1fdc31980650d6600fe2ed83c3003100be2b08018802300c43538025011e04fc010801110fa002c06c80bb00ca17840e480188023036c0478025027e027402c801101760192008d4b3080200640af8156801f00bc007809d027a00fc0008fe50022012405f808f00b20dac02ec0bb038e039a024c03f1fca003c09e809d005e008440c87a3009202ac925805480930084007813d013a00fc7f288190f4600bc000804900a71bb43bf88190f46492c0e692008023033c04d803102de004201fc00f027a00bc010803900a6026c018816d053200fc058902f209d014e007802f0042014c05f808f00b2025402c809d027a1a9c42387511ca9014e04e813d0d4e20643d1803f0093515403d403f813a4bd2007c00f02963f92007c021021604fc017814b000200fc024800e807f026c018812b007e)) (q (ReplayFast.packedGroup 6 0x8e0118007002a180c81a804d0076425c0158331000a4f3c006930119e6015400e4023802a001c84b803b0c06008c76a82190436076c01980d504e900a6024804d01fa43cc33f90470779009e1e08ca10199003e0078982804732ec3038cc48007009c003803b001a012401580050062000c84b82cf066200a44fa8e9f035e00940118efd00b6250c0908dae8053001401882cf0c06081401e805500e606bc67b802919a100f60028021006100de03981af007633ba014d4ef0431009e003802700520c6c01580050096195c01b8a0f035e038c6318018806f0ab402585d1001a197401380290056001488f832700060c6c11d86b30c06077c01e813305b200dc388404b864e0b3c198802b000a000c32e80270052003418d823b0c06285c52781df035e00f4a48803b208500f6024803d052a19fc01d8f0509fd00f69278f710b0208bc73a8506805301a410282990f4a1d9c115800700e5009e1938027007a0b3c014800d000e20bc18a8331212e4aeca529267151601ccaa480e319d100f60138315064e0b3c3018013000a0124006800704a20cc484b803d142e4c545078e1d0ba2000400c801f03f2283201ec20500e6332a013c00d004d00860398020804f1974330865f00961acc013820500760b3c30180070056425c002803d15262e040d7807304a2334201ec0070056081401d83270c06066c1568aab052a301c3c6878f0b021e5c3d294b7045e00f40ef92af0c9900f616780070662425c0158005009200ec37882630cfe4b6c21c804f087600f400e40278076001c19382cf00560cc484b8005001a285c5278883055a06bc91e82d719de0b64038813704e6009c7b8404b80760c9c35986a50ba2012c02e800700c204cc70b923d067e017c2c087a3105a0b440e08d49005501860038049064e1acc91e82d9055a0cfc3d187df0056001450786f101c606bc2ae84ae80bf0c9c030405d840a0c9c02e82d50026174410283270d66017c30680619fa2206a02fc13300760e7c27f85811c2d0176193923c80971a4419386b31ec2001c24a804d007604cc70b85810a0200aa001c04b0005016e9b68002809b0134001405980b601640d181bd19d5016e6768ea5036a3aaa02cccef036e3a9a019c0c7005a00cc00b83bc806703ec079808d00660034a774057801e270a01cc03900ae01cc67a404b809605da02bc0150662015475581b119d90156a0280e32a41014e01880e301a62eea000d3970001013636c800080971b0400040498dfa0002021c00100821bf431c8b2d0caa010a023c00f13810116007894880873bf458e4041801e25ca01fc015066100ee00086e1000500e684b8015066227d46768eab02a2054c6ee8fff1b5900d60d7813b01bd00ce002802b82ee000a014d1510001008e1988022804b0cc40d78393004727d47514021835e33ba00dc82f000a4f0c26340138006001c0bb400f8086003c009800d002a0004596863518ba081459686b700620c9c18e8719055a2e0200ac0750001004e0078011800218e4527400f80620c7404c80df001e0b6c009400f8132037c00c80010062003c181863f0c6a004459783ad17050046018831d0022005416d8da516d90056000800f06061bfc7758b1c8027000451f863f0c6a00445284003800201d4000863f000218d41988013212e336c010801b001e086c00180231d060054002800b004a3a040d881b31d0a19ec0c98a2b143256b4532402580260cc40118e83001e413483740238036086c00183310026425c66d8021001e06d40db8e850cf6064c5158a1914ca0c540d4800500164382010c01b0026180c10d8003000e425c1988cdb00420054011940e802b4f0ca5780151d01008600980070662180c00d821b00060084a07909719b6003c0128e8503663a0482690de804b0004009801b0c06086c001800706620084a0780330dfa18e4002909707c219ec740819308b63bf484840218026425c66d86030046425474081b30041008e009909719b63a0c0db80218cde3a1200dc00f1e9d00560d98e848027000403a80010c7200040098001000e425ca9089f5001e1bf400a8005280a038c0398cdd07263bf40dd40158c06001ca9089f5001e006c00a93c3078241ac799401b874e1ae4a7d819d0c0627c42e8800b280a038c24b84af0fc620343e288130bea015c1108dc6802718d457b400f800218fc00080130036003c8f886ff212e0e9c4fa81a100e6338c29f9405001a54840718cdd1dd63b5a00ec01d004233ac0d88ea6804306ac0dc8cee803b3a8c67481b51d41004e00d83310026006e00086ff1ef6150400e40138002003c8f88013058e0ebc00d4013800247c4a4380130099006e8058cd2802f18d40004015a12e00744fa89f100e6337a007c001001e004e2e19150801f000437f873a801b18e400040078c7e00060038005000200348e5863b080a52c40bb83b6801b000401c81bb000e000431d802280030084009813f0036006400a800d001e00043528007000a005c09681cb024613f4415850902fe1fa426f80f68027008400d8013001a0004352809d027a0094192816502d2014c02a4025804204f404e801b0032004c00086a5000e0014962802b008d008600d801300021a94010809d02923f7c01080010d4a004c0a4801b013a20643ff8007064a00d2010c015001a) (q (ReplayFast.packedGroup 5 0x1457b800d0022281450c80090d6e3572002c005002a003c4fa86b300064cdc000885f262a3f42008c03f0025003e0069097002a006c007803b0065003e00a80e3001e01cc0d7802f0e8a0004705400f8ba2006c00186b3002a1bdc000885910b64b2c404881700a24aac2fa4005802a00dc006800100820014022800f00060062005c0150016007400680230022007c01e802b0ba21aec00186771f9e4cda011c015006e1acc00186f7003621640118029008620240c59272803b002c84b8015001a00d400e89f500aa01cc0d78021807633da00ec00d006a00fc84b8015004200940718ce90076007475181a3007219ec8748e6f005a088c10c8e46804b006c01a803f212e0054592807301a633a2010c00d002a00f401d80248017005457b800b0042281450c8a47001a1a9c00486b7062a15b40b08a688017005457b803f212e011c0068073001600d40268ce8808f005457b803f212e003401a804700e633a2023c0d30091001600280468073001401c4055800a0152029c00500a5010e0028042808300140204011800a0042012c005004901160028044809f001474f404d800a345a025c0052af901260028f84807b001422d4037800a501201ac005072500c600280308057001451f4029800a2c72013c00500ad003e002800e804700145964021800a294200fc00513f9006e0018205064e4ae4564885b0d1e1c1200cc5d10811002e0028c5c8013000c00480170015004e84b8036801700140098a6917ca3174193800b211e001c19890970041002e5f28327000a317435b800b1902148400d40138032004c57b8007000a002c35b813b0037018c49a4019800a012484780070662425c57b8eeb10fa345c02b80210049004e00f8be100320016002801280331a94005810f01be012432a8c3b000e3bf400c80351eae275a004c003002e0cc45028af70076001c0159097000a00845974003800e003400180150036008c035807300560014198804d007627f450189f501c6016400e80250012397c34d90da8047180c003865d002a21c4024803b01fa009c325864f0cfe1a6c34e85e7051e00a4424825701ae1d74165401b800e19743018003002a008c006803b0036100c198803d280a0104677887d006900f601d8403007a00cc19880e3035e33dc50881188047005401d8003000e008c84b803d80560cc44fa800519de06bc4fe4023800e425c0068007002a00ec001802300672c1c0158331000a2c240108b2c8047001c01181e3002a013401d800303d200cc0158331000a29dc010932d14e100ce301865d1f42086401580051e2e4f3ca7393a9059601046e780e319e5) (ReplayFast.packedGroup 2 0xe001401f8031001200340d78003000200d4029803b1d45000e01881af002e00240068011128628ac027947f0d66000c8f64009801a425c00a89f500aa06bc0398021006a0004705804b024200ec6524005802e002c00280090002009a004c0150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33811 : (runProg 6 (evenMask 217) (s33811,get4 s33811 0) p33811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h93 h94 h96 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R Z5095 u84 84),Z919,Z919⟩,⟨Z1871,(R Z5672 u109 109),Z1871,Z1871⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7356 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z194,(R Z4162 u84 84),Z194,Z194⟩,⟨(R u71 Z1161 71),Z5217,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨(R u57 Z2933 57),(R Z7733 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4495,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5434 u96 96),Z1393,Z1393⟩,⟨Z2238,Z6870,Z2238,Z2238⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u80 Z680 80),(R Z4968 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1750,(R Z5545 u93 93),Z1750,Z1750⟩,⟨Z2401,Z7013,Z2401,Z2401⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5117 u84 84) u96 96),Z973,Z973⟩,⟨Z1940,Z5710,Z1940,Z1940⟩,⟨(R u116 Z2649 116),Z7536,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z289,Z4231,Z289,Z289⟩,⟨(R Z1206 u56 56),(R (R Z5239 u96 96) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7769,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z453 12),Z4604,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1553,(R Z5456 u109 109),Z1553,Z1553⟩,⟨(R u12 Z2255 12),Z6896,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4989 u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1768,(R Z5579 u93 93),Z1768,Z1768⟩,⟨(R (R Z2453 u109 109) u127 127),Z7100,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5140 u84 84) u109 109),Z1082,Z1082⟩,⟨(R Z1973 u118 118),Z5741,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7593 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4383 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),Z5262,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2175,(R Z6796 u28 28),Z2175,Z2175⟩,⟨(R u121 Z3047 121),Z7823,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z538,(R (R Z4907 u84 84) u93 93),Z538,Z538⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5488,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2285,Z6929,Z2285,Z2285⟩,Z3434⟩,⟨⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R Z5608 u96 96),Z1816,Z1816⟩,⟨Z2491,Z7167,Z2491,Z2491⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5170 u84 84) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5781,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2843 63),(R Z7643 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4434 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨Z2212,(R Z6843 u28 28),Z2212,Z2212⟩,(R u116 Z3117 116)⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨Z1712,(R Z5523 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2354 62),Z6981,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨Z1845,(R Z5633 u96 96),Z1845,Z1845⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R (R Z5102 u84 84) u93 93) u96 96),Z938,Z938⟩,⟨(R Z1897 u53 53),(R Z5680 u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2634 u52 52),(R Z7491 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5224 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2068 120),Z6029,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2940 57),(R Z7738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4523 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R Z5438 u96 96),Z1459,Z1459⟩,⟨Z2242,Z6880,Z2242,Z2242⟩,Z3321⟩,⟨⟨(R u80 Z689 80),(R Z4972 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1754,(R Z5552 u93 93),Z1754,Z1754⟩,⟨Z2408,Z7019,Z2408,Z2408⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5121 u84 84) u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,(R Z5717 u109 109),Z1948,Z1948⟩,⟨Z2656,Z7557,Z2656,Z2656⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5245 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2131 u109 109),(R Z6754 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3018,Z7779,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z483 90),(R Z4627 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1562 63),(R Z5465 u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2259,Z6903,Z2259,Z2259⟩,Z3380⟩,⟨⟨(R u71 Z742 71),(R Z4994 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5590 u96 96) u109 109),Z1788,Z1788⟩,⟨(R Z2475 u64 64),(R Z7128 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1090,(R Z5146 u84 84),Z1090,Z1090⟩,⟨Z1977,Z5755,Z1977,Z1977⟩,⟨(R u117 Z2764 117),Z7601,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4396 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5271,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2185 u122 122),(R Z6808 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3060 121),Z7837,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4911 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2292 u76 76),Z6955,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3446⟩,⟨⟨(R u1 Z825 1),Z5024,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R Z5612 u96 96),Z1820,Z1820⟩,⟨(R u80 Z2499 80),Z7211,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4071 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5178 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5794 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7690 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4443 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R Z5419 u93 93),Z1375,Z1375⟩,⟨Z2222,Z6848,Z2222,Z2222⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z646 u93 93),Z4935,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R Z5527 u93 93),Z1726,Z1726⟩,⟨(R u62 Z2362 62),Z6988,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3512⟩,⟨⟨Z877,(R Z5062 u84 84),Z877,Z877⟩,⟨Z1849,(R Z5645 u96 96),Z1849,Z1849⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5106 u84 84) u93 93),Z943,Z943⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u116 Z2640 116),Z7503,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5228 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2076 120),Z6717,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2947 57),(R Z7743 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4559 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),Z5445,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2247,Z6888,Z2247,Z2247⟩,Z3333⟩,⟨⟨(R Z703 u94 94),(R Z4979 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R (R Z5559 u93 93) u109 109),Z1758,Z1758⟩,⟨(R u63 Z2415 63),Z7027,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3577⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨(R Z1046 u53 53),(R Z5128 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,(R Z5725 u109 109),Z1952,Z1952⟩,⟨Z2665,(R Z7578 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z297,(R Z4339 u109 109),Z297,Z297⟩,⟨(R Z1256 u26 26),(R Z5250 u109 109),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2159,Z6759,Z2159,Z2159⟩,⟨(R u57 Z3022 57),Z7793,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4655,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5471,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2269,Z6914,Z2269,Z2269⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z5002,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1793,(R Z5596 u96 96),Z1793,Z1793⟩,⟨Z2481,Z7145,Z2481,Z2481⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,(R Z5152 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1987 7),(R Z5762 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7613,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4415 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨Z2189,Z6814,Z2189,Z2189⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u12 Z555 12),(R Z4916 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R (R Z5512 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u65 Z843 65),(R Z5031 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5619 u96 96),Z1827,Z1827⟩,⟨(R u57 Z2509 57),Z7227,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4103,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),(R Z5209 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5802,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7701,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4463 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R (R Z5423 u93 93) u109 109),Z1384,Z1384⟩,⟨Z2226,Z6853,Z2226,Z2226⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z652,Z4955,Z652,Z652⟩,⟨Z1735,(R (R Z5534 u93 93) u109 109),Z1735,Z1735⟩,⟨(R u62 Z2368 62),(R Z6995 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨Z897,(R Z5067 u84 84),Z897,Z897⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨(R Z2581 u52 52),Z7320,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z5110 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u116 Z2645 116),Z7518,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z269,Z4215,Z269,Z269⟩,⟨Z1193,(R Z5235 u96 96),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4591 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5449,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2251 12),Z6892,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3351⟩,⟨⟨(R u7 Z720 7),(R (R Z4983 u96 96) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5566 u93 93),Z1762,Z1762⟩,⟨(R Z2449 u109 109),(R Z7043 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z5132 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4374 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z6775,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z7808,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4703,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5479,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2274,(R Z6922 u28 28),Z2274,Z2274⟩,Z3425⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5010,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1808,(R Z5601 u96 96),Z1808,Z1808⟩,⟨Z2486,Z7155,Z2486,Z2486⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1105,(R Z5160 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z7627,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4424 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5290 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,Z6835,Z2200,Z2200⟩,(R u116 Z3106 116)⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4924 u96 96),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u65 Z1701 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2320 u61 61),Z6973,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3500⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R (R Z5626 u96 96) u109 109),Z1836,Z1836⟩,⟨(R u121 Z2535 121),(R Z7253 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4131 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z5213,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z5821 u109 109),Z2052,Z2052⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7719,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4478,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1389,(R Z5429 u93 93),Z1389,Z1389⟩,⟨Z2234,Z6860,Z2234,Z2234⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z676 u16 16),Z4960,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1743,(R Z5540 u93 93),Z1743,Z1743⟩,⟨(R u126 Z2391 126),Z7003,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨Z909,(R Z5090 u84 84),Z909,Z909⟩,⟨(R u116 Z1861 116),Z5665,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2586 u52 52),(R Z7333 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R Z5096 u84 84),Z924,Z924⟩,⟨Z1893,Z5673,Z1893,Z1893⟩,⟨Z2613,Z7363,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5220,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),Z5841,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2936 57),(R Z7734 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R (R Z5435 u96 96) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,Z6874,Z2239,Z2239⟩,Z3317⟩,⟨⟨(R u80 Z682 80),(R Z4969 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1751,(R Z5546 u93 93),Z1751,Z1751⟩,⟨Z2402,Z7016,Z2402,Z2402⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R Z5118 u84 84) u96 96),Z976,Z976⟩,⟨Z1942,Z5711,Z1942,Z1942⟩,⟨Z2651,Z7542,Z2651,Z2651⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R Z1207 u56 56),(R Z5240 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),Z6743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7772,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4614,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1554,Z5457,Z1554,Z1554⟩,⟨Z2256,Z6897,Z2256,Z2256⟩,Z3372⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4991,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1771,(R Z5587 u96 96),Z1771,Z1771⟩,⟨Z2454,Z7103,Z2454,Z2454⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R Z5141 u84 84),Z1083,Z1083⟩,⟨(R Z1974 u118 118),Z5745,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2757 117),(R Z7594 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4387 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5266,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2177,Z6797,Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z7824,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4908 u84 84) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5489,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2289,Z6931,Z2289,Z2289⟩,Z3437⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,(R (R Z5609 u96 96) u109 109),Z1817,Z1817⟩,⟨(R u80 Z2493 80),Z7176,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5172 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z5789 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7656,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4435 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨Z2217,(R Z6844 u28 28),Z2217,Z2217⟩,(R Z3120 u122 122)⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1720,(R (R Z5524 u93 93) u109 109),Z1720,Z1720⟩,⟨(R u62 Z2356 62),Z6983,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3508⟩,⟨⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1846,(R Z5636 u96 96),Z1846,Z1846⟩,⟨(R u121 Z2547 121),Z7267,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5103 u84 84) u93 93),Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z5681 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2635 u52 52),Z7493,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4193,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5225 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2070 120),Z6057,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2941 57),(R Z7740 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4525,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5441 u96 96),Z1461,Z1461⟩,⟨Z2243,Z6884,Z2243,Z2243⟩,Z3322⟩,⟨⟨(R u80 Z691 80),(R Z4973 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1755,(R Z5553 u93 93),Z1755,Z1755⟩,⟨(R u63 Z2409 63),Z7021,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5122 u84 84) u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1949,Z5718,Z1949,Z1949⟩,⟨Z2657,Z7561,Z2657,Z2657⟩⟩,⟨⟨Z294,(R Z4313 u93 93),Z294,Z294⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7787,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z484,(R Z4631 u109 109),Z484,Z484⟩,⟨(R u63 Z1563 63),Z5466,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u12 Z2260 12),Z6905,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1789,(R Z5591 u96 96),Z1789,Z1789⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7133 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,(R (R Z5149 u84 84) u109 109),Z1092,Z1092⟩,⟨(R u7 Z1981 7),Z5756,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7602,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4399 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5275,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z6809,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3071⟩,⟨⟨Z545,(R (R Z4913 u84 84) u109 109),Z545,Z545⟩,⟨(R u1 Z1672 1),(R (R Z5509 u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2293 u76 76),Z6959,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3451⟩,⟨⟨(R u1 Z827 1),Z5027,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R Z5615 u96 96),Z1822,Z1822⟩,⟨(R u80 Z2500 80),(R Z7217 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5181 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),(R Z7693 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4447 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R Z5420 u93 93),Z1376,Z1376⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,(R u62 Z3193 62)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4952 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,(R Z5530 u93 93),Z1729,Z1729⟩,⟨(R u62 Z2364 62),Z6991,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3515⟩,⟨⟨Z883,(R Z5063 u84 84),Z883,Z883⟩,⟨(R u116 Z1850 116),Z5653,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2560,Z7275,Z2560,Z2560⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R (R Z5107 u84 84) u93 93) u109 109),Z958,Z958⟩,⟨Z1925,Z5688,Z1925,Z1925⟩,⟨(R u116 Z2642 116),Z7508,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z247,(R Z4203 u96 96),Z247,Z247⟩,⟨Z1177,(R Z5229 u93 93),Z1177,Z1177⟩,⟨Z2078,Z6719,Z2078,Z2078⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7744 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R Z5446 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,Z3337⟩,⟨⟨Z705,(R Z4980 u96 96),Z705,Z705⟩,⟨Z1759,(R (R Z5560 u93 93) u109 109),Z1759,Z1759⟩,⟨(R u63 Z2417 63),Z7031,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),(R Z5129 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,(R Z5726 u109 109),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7579,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z298,Z4343,Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5251,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2160,Z6760,Z2160,Z2160⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7798,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z4667,Z493,Z493⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5474,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2270,Z6916,Z2270,Z2270⟩,Z3388⟩,⟨⟨(R u71 Z751 71),(R Z5004 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z5598 u96 96),Z1797,Z1797⟩,⟨Z2482,Z7148,Z2482,Z2482⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5155 u84 84),Z1101,Z1101⟩,⟨(R u7 Z1990 7),(R Z5763 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7614,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨Z2194,Z6818,Z2194,Z2194⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z561 12),(R Z4919 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2316 u61 61),Z6967,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3458⟩,⟨⟨(R u65 Z845 65),(R Z5034 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5620 u96 96),Z1829,Z1829⟩,⟨(R u57 Z2516 57),Z7244,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4115,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),Z5210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨(R u120 Z2912 120),Z7708,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4464 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1385,(R Z5424 u93 93),Z1385,Z1385⟩,⟨Z2228,Z6856,Z2228,Z2228⟩,(R u63 Z3231 63)⟩,⟨⟨Z657,Z4956,Z657,Z657⟩,⟨Z1739,(R Z5535 u93 93),Z1739,Z1739⟩,⟨(R u126 Z2386 126),(R Z6996 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R u90 Z899 90),(R Z5071 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 Z1858 116),Z5661,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2582 u52 52),(R Z7322 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z5113 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u116 Z2646 116),(R Z7522 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,Z4219,Z270,Z270⟩,⟨Z1196,(R Z5236 u96 96),Z1196,Z1196⟩,⟨(R u57 Z2093 57),(R Z6738 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨(R u62 Z1515 62),Z5452,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2252 12),Z6893,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3352⟩,⟨⟨(R u7 Z722 7),(R Z4984 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5567 u93 93),Z1763,Z1763⟩,⟨(R (R Z2450 u109 109) u127 127),Z7044,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨Z1965,Z5733,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7590 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4376 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z5258,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2169,Z6793,Z2169,Z2169⟩,⟨(R u57 Z3033 57),Z7809,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4704,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5481 u109 109),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2276,Z6923,Z2276,Z2276⟩,Z3427⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),Z5012,(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1813,(R Z5602 u96 96),Z1813,Z1813⟩,⟨(R u80 Z2487 80),Z7158,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5163 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7633 u28 28),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4427 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),Z5292,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,(R Z6839 u28 28),Z2207,Z2207⟩,(R u116 Z3114 116)⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),Z6975,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R u65 Z853 65),Z5042,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u52 52),(R (R Z5627 u96 96) u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7258,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4135 u84 84) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5214 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z5823 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7723,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4482 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1390,(R Z5431 u96 96),Z1390,Z1390⟩,⟨Z2235,Z6864,Z2235,Z2235⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z677,Z4964,Z677,Z677⟩,⟨Z1744,(R Z5542 u93 93),Z1744,Z1744⟩,⟨(R u126 Z2393 126),Z7005,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u90 Z910 90),(R Z5091 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1863 116),Z5666,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2589 116),Z7334,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R Z5097 u84 84),Z926,Z926⟩,⟨(R Z1894 u53 53),Z5675,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2626,Z7364,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5222 u93 93) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2064 120),Z5845,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2937 57),(R Z7736 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4515,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5436 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2240,Z6875,Z2240,Z2240⟩,Z3318⟩,⟨⟨Z683,(R Z4970 u93 93),Z683,Z683⟩,⟨Z1752,(R Z5549 u93 93),Z1752,Z1752⟩,⟨(R u63 Z2404 63),Z7017,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R (R Z5119 u84 84) u96 96) u109 109),Z982,Z982⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨Z2652,Z7547,Z2652,Z2652⟩⟩,⟨⟨Z291,Z4245,Z291,Z291⟩,⟨(R u120 Z1212 120),(R Z5241 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),Z6744,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7777,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,Z4615,Z473,Z473⟩,⟨(R u63 Z1557 63),Z5458,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u12 Z2257 12),Z6898,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3373⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4992,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1773,(R Z5588 u96 96),Z1773,Z1773⟩,⟨Z2455,Z7121,Z2455,Z2455⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R Z5142 u84 84),Z1086,Z1086⟩,⟨(R Z1975 u118 118),(R Z5753 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2758 117),(R Z7596 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4389 u93 93) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5269 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2180,Z6799,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7827,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4909 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R Z2290 u76 76),(R Z6949 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3439⟩,⟨⟨(R u1 Z821 1),Z5019,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1818,(R Z5610 u96 96),Z1818,Z1818⟩,⟨(R u80 Z2495 80),Z7203,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5173 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z5790 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7688 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4436 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5305,Z1373,Z1373⟩,⟨Z2219,(R Z6845 u28 28),Z2219,Z2219⟩,(R u62 Z3188 62)⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨Z1723,(R Z5525 u93 93),Z1723,Z1723⟩,⟨(R u62 Z2358 62),Z6985,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3509⟩,⟨⟨Z868,(R (R Z5060 u84 84) u96 96),Z868,Z868⟩,⟨(R u116 Z1847 116),(R Z5638 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2548 121),Z7268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z5104 u84 84) u93 93),Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z5682 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2637 u52 52),Z7497,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5226 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z6533 u28 28),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7741 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4535,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u61 61),Z5443,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2245,Z6885,Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u80 Z693 80),(R Z4974 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1756,(R Z5554 u93 93),Z1756,Z1756⟩,⟨(R u63 Z2411 63),Z7022,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5125 u84 84) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2658,Z7563,Z2658,Z2658⟩⟩,⟨⟨Z295,(R Z4315 u93 93),Z295,Z295⟩,⟨(R u57 Z1248 57),Z5248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z6756,Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z7788,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4643 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1566 63),Z5467,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2261 12),Z6906,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z4997,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,(R Z5592 u96 96),Z1790,Z1790⟩,⟨(R (R Z2478 u16 16) u64 64),Z7140,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1097,(R Z5150 u84 84),Z1097,Z1097⟩,⟨(R u7 Z1984 7),Z5759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7605,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4403 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5277 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z6810,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u12 Z548 12),(R Z4914 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),(R (R Z5510 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2294 u76 76),Z6960,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3452⟩,⟨⟨(R u1 Z828 1),(R Z5029 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1823,(R (R Z5617 u96 96) u109 109),Z1823,Z1823⟩,⟨Z2501,Z7219,Z2501,Z2501⟩,Z3670⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4091 u109 109),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R Z5185 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5797,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7696 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4448 u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1377,(R Z5421 u93 93),Z1377,Z1377⟩,⟨Z2224,Z6851,Z2224,Z2224⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4953 u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1732,(R Z5532 u93 93),Z1732,Z1732⟩,⟨(R u62 Z2365 62),(R Z6992 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨(R Z885 u26 26),(R Z5064 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1852 116),Z5656,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2566,Z7283,Z2566,Z2566⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5108 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,Z5691,Z1927,Z1927⟩,⟨(R u116 Z2643 116),(R Z7512 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z267,Z4206,Z267,Z267⟩,⟨Z1182,(R Z5230 u93 93),Z1182,Z1182⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z7749 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4571,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),Z5447,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2249 12),Z6890,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3339⟩,⟨⟨(R u7 Z716 7),(R Z4981 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R (R Z5561 u93 93) u109 109),Z1760,Z1760⟩,⟨Z2434,Z7033,Z2434,Z2434⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),(R (R Z5130 u84 84) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z5727 u109 109),Z1957,Z1957⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7584,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4351,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5252,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2161,Z6761,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7799,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z496 12),Z4675,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5475,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2271,Z6919,Z2271,Z2271⟩,Z3390⟩,⟨⟨(R u80 Z799 80),Z5005,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1799,(R Z5599 u96 96),Z1799,Z1799⟩,⟨(R u80 Z2484 80),Z7153,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R (R Z5157 u84 84) u109 109),Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R Z5766 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),Z7619,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4422 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),(R Z5285 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2196,(R Z6829 u28 28),Z2196,Z2196⟩,(R u116 Z3102 116)⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4922,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2318 u61 61),Z6968,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3489⟩,⟨⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5623 u96 96),Z1831,Z1831⟩,⟨(R u57 Z2521 57),(R Z7248 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3689⟩⟩,⟨⟨⟨Z164,Z4116,Z164,Z164⟩,⟨(R u7 Z1143 7),Z5211,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z5817 u109 109),Z2035,Z2035⟩,⟨(R u120 Z2913 120),Z7713,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4472,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z5425 u93 93),Z1386,Z1386⟩,⟨Z2230,Z6858,Z2230,Z2230⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z674 u16 16),(R Z4958 u109 109),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1740,(R Z5536 u93 93),Z1740,Z1740⟩,⟨(R u126 Z2388 126),(R Z6997 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3525⟩,⟨⟨(R u90 Z907 90),(R (R Z5088 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1859,Z5663,Z1859,Z1859⟩,⟨(R Z2584 u52 52),Z7328,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5115 u84 84) u96 96),Z969,Z969⟩,⟨Z1936,Z5708,Z1936,Z1936⟩,⟨(R u116 Z2647 116),(R Z7526 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z287,(R Z4223 u109 109),Z287,Z287⟩,⟨Z1199,(R Z5237 u96 96),Z1199,Z1199⟩,⟨(R u57 Z2095 57),Z6739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z7763 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨(R u62 Z1516 62),Z5454,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2253,Z6894,Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u7 Z723 7),(R Z4985 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5570 u93 93),Z1764,Z1764⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7097 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5136 u84 84),Z1077,Z1077⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R u116 Z2706 116),(R Z7591 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4377 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),(R Z5260 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z7812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R Z4904 u84 84),Z519,Z519⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5482 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2279,Z6925,Z2279,Z2279⟩,Z3428⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R Z5013 u109 109),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨Z1814,(R Z5603 u96 96),Z1814,Z1814⟩,⟨Z2488,Z7163,Z2488,Z2488⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5165 u84 84) u109 109),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7634,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4428 u96 96),Z334,Z334⟩,⟨Z1368,Z5293,Z1368,Z1368⟩,⟨Z2209,(R Z6840 u28 28),Z2209,Z2209⟩,(R u116 Z3115 116)⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨(R u65 Z1704 65),(R Z5521 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,Z3503⟩,⟨⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),(R (R Z5630 u96 96) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2541 121),Z7260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4154 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R Z5826 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2924 120),Z7727,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4483 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5432 u96 96),Z1391,Z1391⟩,⟨Z2236,Z6865,Z2236,Z2236⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z678 u16 16),(R (R Z4966 u93 93) u96 96),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1746,(R (R Z5543 u93 93) u109 109),Z1746,Z1746⟩,⟨(R u126 Z2394 126),Z7006,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R Z913 u84 84),(R Z5092 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1864 116),Z5667,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2590 116),(R Z7343 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,(R Z5100 u84 84),Z932,Z932⟩,⟨(R Z1895 u53 53),Z5678,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2632,Z7365,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4183 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5223 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z5855,Z2067,Z2067⟩,⟨(R u57 Z2939 57),(R Z7737 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4518,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1450,(R Z5437 u96 96),Z1450,Z1450⟩,⟨Z2241,Z6878,Z2241,Z2241⟩,Z3319⟩,⟨⟨Z687,(R (R Z4971 u93 93) u109 109),Z687,Z687⟩,⟨Z1753,(R (R Z5551 u93 93) u109 109),Z1753,Z1753⟩,⟨(R u63 Z2407 63),Z7018,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5120 u84 84) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1945,Z5715,Z1945,Z1945⟩,⟨Z2655,Z7548,Z2655,Z2655⟩⟩,⟨⟨Z292,Z4247,Z292,Z292⟩,⟨(R u120 Z1224 120),(R Z5242 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),Z6745,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7778,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4623 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1560 63),Z5462,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u12 Z2258 12),Z6900,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3375⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4993,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1787,(R Z5589 u96 96),Z1787,Z1787⟩,⟨Z2459,Z7124,Z2459,Z2459⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5143 u84 84),Z1088,Z1088⟩,⟨(R Z1976 u118 118),Z5754,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2761 117),Z7597,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4391 u93 93) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5270,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z6802,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3059 121),Z7829,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4910 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2291 u76 76),Z6950,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3443⟩,⟨⟨(R u1 Z823 1),(R Z5021 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5611 u96 96),Z1819,Z1819⟩,⟨(R u80 Z2498 80),Z7204,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4067 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5176 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),(R Z5791 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7689 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4439 u96 96) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,(R (R Z5418 u93 93) u96 96),Z1374,Z1374⟩,⟨Z2220,(R Z6847 u28 28),Z2220,Z2220⟩,(R u62 Z3191 62)⟩,⟨⟨Z626,Z4932,Z626,Z626⟩,⟨Z1724,(R Z5526 u93 93),Z1724,Z1724⟩,⟨(R u62 Z2360 62),Z6987,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3510⟩,⟨⟨Z871,(R Z5061 u84 84),Z871,Z871⟩,⟨Z1848,(R Z5641 u96 96),Z1848,Z1848⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7273,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R (R Z5105 u84 84) u93 93),Z942,Z942⟩,⟨(R Z1919 u109 109),(R Z5685 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2638 u52 52),(R Z7502 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4197 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2073 120),Z6713,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2946 57),(R Z7742 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4554,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u61 61),Z5444,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u12 Z2246 12),Z6887,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3326⟩,⟨⟨Z696,(R Z4977 u93 93),Z696,Z696⟩,⟨Z1757,(R Z5557 u93 93),Z1757,Z1757⟩,⟨(R u63 Z2413 63),Z7026,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5127 u84 84),Z1023,Z1023⟩,⟨Z1951,Z5723,Z1951,Z1951⟩,⟨Z2659,(R Z7568 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z296,(R Z4319 u96 96),Z296,Z296⟩,⟨(R u57 Z1253 57),Z5249,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z6757,Z2157,Z2157⟩,⟨(R u57 Z3021 57),Z7791,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4644 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5468,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u12 Z2262 12),Z6908,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3385⟩,⟨⟨(R u71 Z748 71),Z5000,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R Z5593 u96 96),Z1791,Z1791⟩,⟨(R (R Z2480 u16 16) u64 64),Z7141,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R Z5151 u84 84),Z1098,Z1098⟩,⟨(R u7 Z1986 7),(R Z5761 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7608,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4413 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨(R Z2188 u122 122),Z6811,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z550 12),(R Z4915 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2308,(R Z6961 u28 28),Z2308,Z2308⟩,Z3454⟩,⟨⟨(R u65 Z840 65),(R Z5030 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z5618 u96 96),Z1825,Z1825⟩,⟨Z2507,Z7223,Z2507,Z2507⟩,Z3672⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4095,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),(R Z5208 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7697,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4451 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5422 u93 93),Z1379,Z1379⟩,⟨Z2225,Z6852,Z2225,Z2225⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4954,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1734,(R Z5533 u93 93),Z1734,Z1734⟩,⟨(R u62 Z2367 62),(R Z6993 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨(R u90 Z895 90),(R (R Z5065 u84 84) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1854 116),Z5657,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2579,(R Z7310 u28 28),Z2579,Z2579⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5109 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5693,Z1928,Z1928⟩,⟨(R u116 Z2644 116),Z7513,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z268,Z4208,Z268,Z268⟩,⟨Z1187,(R Z5233 u93 93),Z1187,Z1187⟩,⟨(R u57 Z2086 57),(R Z6721 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7750 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5448,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2250,(R Z6891 u28 28),Z2250,Z2250⟩,Z3341⟩,⟨⟨(R u7 Z719 7),(R Z4982 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R (R Z5564 u93 93) u109 109),Z1761,Z1761⟩,⟨(R (R Z2448 u109 109) u127 127),Z7035,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),(R Z5131 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R Z5730 u109 109),Z1959,Z1959⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7588 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4371 u93 93) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5253,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2162,Z6770,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7800,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z499 12),Z4687,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5476,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2273,Z6920,Z2273,Z2273⟩,Z3422⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),Z5006,(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1805,(R (R Z5600 u96 96) u109 109),Z1805,Z1805⟩,⟨Z2485,Z7154,Z2485,Z2485⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5159 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z7623,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4423 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5286 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z6830,Z2198,Z2198⟩,(R u116 Z3105 116)⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4923 u93 93),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u65 Z1700 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2319 u61 61),(R Z6972 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3498⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R (R Z5625 u96 96) u109 109),Z1833,Z1833⟩,⟨(R u57 Z2522 57),(R Z7252 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4124 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5212,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5818 u109 109),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7714,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4474,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,(R Z5426 u93 93),Z1388,Z1388⟩,⟨Z2233,Z6859,Z2233,Z2233⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z675 u16 16),Z4959,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1741,(R Z5537 u93 93),Z1741,Z1741⟩,⟨(R u126 Z2390 126),Z7002,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨(R u90 Z908 90),(R (R Z5089 u84 84) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 Z1860 116),(R Z5664 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2585,Z7332,Z2585,Z2585⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R (R Z5116 u84 84) u96 96),Z971,Z971⟩,⟨Z1937,(R Z5709 u109 109),Z1937,Z1937⟩,⟨(R u116 Z2648 116),Z7535,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R Z1205 u56 56),(R Z5238 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),Z6740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z7765 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4603,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u62 Z1520 62),Z5455,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,Z6895,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u7 Z725 7),(R Z4986 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5575 u93 93),Z1765,Z1765⟩,⟨(R Z2452 u127 127),Z7098,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5138 u84 84),Z1079,Z1079⟩,⟨(R Z1971 u118 118),Z5738,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7592 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4380 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1317 90),Z5261,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z7814,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R Z4906 u84 84),Z535,Z535⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5486 u109 109),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,Z3430⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),Z5014,(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1815,(R Z5606 u96 96),Z1815,Z1815⟩,⟨(R u80 Z2489 80),Z7164,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5166 u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2842 63),Z7639,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2210,(R Z6841 u28 28),Z2210,Z2210⟩,Z3116⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨Z1706,(R Z5522 u93 93),Z1706,Z1706⟩,⟨(R u62 Z2351 62),Z6979,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505⟩,⟨⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R Z5632 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2542 121),Z7261,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4159 u84 84) u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),(R Z5830 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7729,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨Z1392,(R Z5433 u96 96),Z1392,Z1392⟩,⟨Z2237,Z6866,Z2237,Z2237⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 Z679 80),(R Z4967 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1749,(R Z5544 u93 93),Z1749,Z1749⟩,⟨(R Z2396 u109 109),Z7012,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3534⟩,⟨⟨Z917,(R (R Z5094 u84 84) u109 109),Z917,Z917⟩,⟨Z1866,Z5670,Z1866,Z1866⟩,⟨(R u116 Z2602 116),Z7349,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33811 ok33811)
