import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30079 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523928) (lf 90117) (lf 90117)) (node (lf 1315073083908046852) (lf 116559776546900) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120960038027404) (lf 8412670160794827784246) (lf 120960038027404) (lf 120960038027404)) (node (lf 991349) (lf 828750302298767380) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 123156846174304) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 136349911810134) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 2040021) (lf 1026932878112227392) (lf 2040021) (lf 2040021)) (node (lf 3260685) (lf 747687702794911780) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 126457528238091) (lf 1220629) (lf 1220629)) (node (lf 12416606357) (lf 136353133035560) (lf 12416606357) (lf 12416606357)) (node (lf 7181475939) (lf 9150566961834990714964) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 1302559) (lf 126455380754456) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 123158993928288) (lf 106115691405471) (lf 106115691405471)) (node (lf 1062978719843958954) (lf 909809593067159560) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539307))) (node (node (node (lf 1138823) (lf 126454307283046) (lf 1138823) (lf 1138823)) (node (lf 56628540137507) (lf 1026920781068402742) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 8412724203990356328502) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 738672806824542230) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 100061329932299) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1053968767111741542) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 8855464081656258527296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 91264834388006) (lf 3408153) (lf 3408153))) (node (node (lf 47830836371475) (lf 126453166162006) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091763) (lf 1026940568519524392) (lf 105015777091763) (lf 105015777091763)) (node (lf 59930162520133) (lf 1053967664244621398) (lf 59930162520133) (lf 59930162520133)) (lf 3342667)) (node (node (lf 12819095707) (lf 1080966172666970136) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047702560) (lf 125355869110358) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8855504637150434525356) (lf 91264163037192) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 13691314216) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 954868684588482624) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 1008918479200059450) (lf 6107586579) (lf 6107586579)) (node (lf 14020074998952721350716) (lf 101165136658454) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1187857) (lf 954865384912748602) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 128654404042792) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101304989) (lf 125358016594006) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 12348686406) (lf 3211559) (lf 3211559))) (node (node (lf 1261025489527668744) (lf 1080992562758418538) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 100067101556790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007335) (lf 9150621011627589025888) (lf 15504007335) (lf 15504007335)) (lf 3490135)) (node (node (lf 106113677910173) (lf 1080980466318344216) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1117018063457157220) (lf 15235375299) (lf 15235375299)) (node (lf 16175194319) (lf 130854232637448) (lf 16175194319) (lf 16175194319)) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 100067101958198) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 131955086819440) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916693) (lf 8412697184591615311930) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 6494001599448057430048) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 105562176667712) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564863632) (lf 1053944574500093992) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101321375) (lf 1053967670821339236) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 11543052312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1053944578929672250) (lf 105015911211163) (lf 105015911211163)) (node (lf 61030076604459) (lf 720658412006014998) (lf 61030076604459) (lf 61030076604459)) (lf 3375461)) (node (node (lf 2886000675) (lf 100066027552808) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8412580088802280210486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194289) (lf 8781316788803793485836) (lf 16175194289) (lf 16175194289)) (lf 105562176487448)))) (node (node (node (node (lf 155659) (lf 100066028216374) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 125355869569124) (lf 15369281699) (lf 15369281699)) (node (lf 129757137707148) (lf 9150539923744552026166) (lf 129757137707148) (lf 129757137707148)) (node (lf 8121147495) (lf 747678906701889556) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 131952939163760) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1053962170041974874) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51133398278171) (lf 954868679890862144) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 855774093717782564) (lf 3211535) (lf 3211535))) (node (node (lf 1243039678052057092) (lf 136353133191288) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12349489300) (lf 1026937269984591912) (lf 12349489300) (lf 12349489300)) (node (lf 6913024035) (lf 8634103163766457532500) (lf 6913024035) (lf 6913024035)) (lf 3178821)) (node (node (lf 6375612447) (lf 864791188308672536) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 131955086950512) (lf 12953575583) (lf 12953575583)) (node (lf 7315742821) (lf 738678302235164680) (lf 7315742821) (lf 7315742821)) (lf 3342703))) (node (node (node (lf 1204363) (lf 131951865454704) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1116992773615976502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192721) (lf 8634103147273783115830) (lf 62128917192721) (lf 62128917192721)) (node (lf 25233924212) (lf 747680006079299606) (lf 25233924212) (lf 25233924212))) (node (node (lf 1433745) (lf 1008906381418037302) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1117021360918298730) (lf 11745452199) (lf 11745452199)) (node (lf 990912328639266970) (lf 9150639008433912496192) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 101166881472560) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279781031942) (lf 136348502523990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1035951066443415592) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676963) (lf 1117024657037197398) (lf 15906676963) (lf 15906676963)) (lf 3293521)) (node (node (lf 14966841503) (lf 1080969471201902616) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 1008926174841929818) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856929839) (lf 1071947978161569800) (lf 62129856929839) (lf 62129856929839)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 5771689995) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508168) (lf 1026926278626541632) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916691) (lf 1080976073238118458) (lf 14295916691) (lf 14295916691)) (node (lf 16577847487) (lf 1071957876451164182) (lf 16577847487) (lf 16577847487))) (node (node (lf 5435957261) (lf 1008908580172857402) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 112162400288808) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8265136760400524181660) (lf 1008926176989413466) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326247) (lf 111056043720774) (lf 3326247) (lf 3326247))) (node (node (lf 10404368998033136959498) (lf 100066027552792) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184567) (lf 1035927981396901942) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407143526567) (lf 9150639028225121796196) (lf 131407143526567) (lf 131407143526567)) (lf 3473755)) (node (node (lf 123705863938193) (lf 1053962166686400536) (lf 123705863938193) (lf 123705863938193)) (node (lf 1459212463387459588) (lf 1080992564973011050) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943791) (lf 5903624713299868942348) (lf 16040943791) (lf 16040943791)) (lf 116557292929035))) (node (node (node (lf 106507) (lf 105564660129856) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 1008922875233304660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232641470535) (lf 8486511182484352008250) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 747685504442744864) (lf 3482023) (lf 3482023))) (node (node (lf 5570224147) (lf 1026926277485690944) (lf 5570224147) (lf 5570224147)) (node (lf 3959840787) (lf 954868679756480552) (lf 3959840787) (lf 3959840787)) (node (lf 1843297) (lf 1117019165116268646) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 121506840682651) (lf 13690535960) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155389082) (lf 954868685662224448) (lf 104466155389082) (lf 104466155389082)) (node (lf 109412288176133265261412394) (lf 101166210785318) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506533)) (node (node (lf 11476967587) (lf 116558702215208) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 9150449851752004452406) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 675616915288408076) (lf 974899) (lf 974899)) (lf 9060401176)))) (node (node (node (node (lf 548883) (lf 13691486347) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 136350985846904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1035927976699150390) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 693636811356061718) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 837769595577647158) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1035951070067343456) (lf 4228259887) (lf 4228259887)) (node (lf 104576584816600607743361050) (lf 1026926274868330560) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 8781442903887011250214) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 1035944471588290644) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1117009263874179112) (lf 1499191) (lf 1499191)) (node (lf 15369789603) (lf 9150666041026793046100) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 4228112407) (lf 1035927976698888216) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 1008922876307046484) (lf 12819325087) (lf 12819325087)) (node (lf 15906726093) (lf 87965628104712) (lf 15906726093) (lf 15906726093)) (lf 3482023))) (node (node (node (lf 1597587) (lf 100064618266664) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 981886983817871418) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 8855491097756464660534) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 828755799991205910) (lf 1007675) (lf 1007675))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 105564659515432) (lf 16040452263) (lf 16040452263)) (node (lf 6241869909) (lf 1008922878454530132) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 96761721421872) (lf 3293467) (lf 3293467))) (node (node (lf 819742003734659206) (lf 1053965467167572064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1080990361923141672) (lf 105015642841239) (lf 105015642841239)) (node (lf 129757741858980) (lf 8634103167064992415834) (lf 129757741858980) (lf 129757741858980)) (lf 3391829)) (node (node (lf 35736342700049) (lf 126457528238104) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115624272032) (lf 1117012565899018330) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076833839) (lf 96761721257992) (lf 61030076833839) (lf 61030076833839)) (lf 3187075))) (node (node (node (lf 73735) (lf 123154631229480) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 1116998271174115392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 8412670162993851039802) (lf 1744981) (lf 1744981)) (node (lf 16510730430) (lf 999881586957139990) (lf 16510730430) (lf 16510730430))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1026920777309929512) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909938767) (lf 1080983771027472474) (lf 52232909938767) (lf 52232909938767)) (lf 3195179)) (node (node (lf 102814874558611) (lf 116558702215192) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399019) (lf 864793394579767354) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892581) (lf 9150666053121420951658) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 1053967664244621336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027664488512300269574) (lf 7822257256844736544822) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385)) (lf 10470088728))) (node (node (node (lf 1155211) (lf 13691617419) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1080980469271363668) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907479) (lf 8634103149472806371386) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211529) (lf 101165807730720) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1080969473014235200) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 1080969471201902632) (lf 1466531) (lf 1466531)) (node (lf 1585320401323032608) (lf 1008922871206690900) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522875)) (node (node (lf 121506840682645) (lf 136347495235608) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 1026926279700283456) (lf 1564735) (lf 1564735)) (node (lf 130307900137643) (lf 792714901499052040) (lf 130307900137643) (lf 130307900137643)) (lf 3424615)) (node (node (lf 12013854883) (lf 125354795368488) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 1008918478931623990) (lf 129207314768067) (lf 129207314768067)) (node (lf 111830139851395718072385586) (lf 8191102043237306908684) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125353386082328)))) (node (node (node (node (lf 1138821) (lf 119857237549146) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 954863187030343734) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 8265123229802647207990) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 720658409120333846) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 112162400985142) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1035953269090599012) (lf 7449468971) (lf 7449468971)) (node (lf 121510733373595) (lf 8412697187890150195264) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 909828290939273254) (lf 3227927) (lf 3227927))) (node (node (lf 47830433718291) (lf 119855827861590) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 126450683002920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442819) (lf 1117012562409111638) (lf 15772442819) (lf 15772442819)) (lf 3342663)) (node (node (lf 10805829783) (lf 981886979388424216) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1080980470345105492) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 765703198936973320) (lf 16175177901) (lf 16175177901)) (lf 3424627))) (node (node (node (lf 1409359877) (lf 102263909990440) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1053944577855930426) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5704933395) (lf 8043645209526441345082) (lf 5704933395) (lf 5704933395)) (node (lf 958525) (lf 8191147084731138834454) (lf 958525) (lf 958525))) (node (node (lf 1433759) (lf 1080963975456096310) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 119858310889512) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853197) (lf 1080980472492589140) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 104465953243198) (lf 3277089) (lf 3277089))) (node (node (lf 18143619751945) (lf 1053967666459263076) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 837769597792239670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400242012121219142) (lf 8486529217773582450784) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539285)) (node (node (lf 10625612834976808763408) (lf 1008922871206674456) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033730115) (lf 1080987067414872160) (lf 5033730115) (lf 5033730115)) (node (lf 13503516619794991923246) (lf 12348604424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479))) (node (node (node (lf 1237127) (lf 126453166161960) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 123158993797216) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308438262509879316) (lf 981886979388653626) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162371) (lf 101165405175834) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 112162668757032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913148743045081579550) (lf 1053965471798083680) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178801)) (node (node (lf 120409073868947) (lf 126454307012632) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 981886984891613242) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2040037) (lf 8254963720) (lf 2040037) (lf 2040037)) (lf 3440993)) (node (node (lf 1008911880453062800) (lf 1080992560946429976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 918839889314185270) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 666609715362562060) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 11543830552))) (node (node (node (lf 1206973497100812292) (lf 11543863382) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 125354795368534) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419007622332438) (lf 954875284074168384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326217) (lf 999900283084193824) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 119860458774618) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 123158993305640) (lf 12282388627) (lf 12282388627)) (node (lf 15101304993) (lf 1117009263874195540) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 116559775957016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576148527) (lf 1116998272247857216) (lf 34638576148527) (lf 34638576148527)) (node (lf 129207851638955) (lf 792716001010696200) (lf 129207851638955) (lf 129207851638955)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 100067102130230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 1080976072969682998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795)) (lf 126453166161944))))) (node (node (node (node (node (lf 155653) (lf 10470088744) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 11544002646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129756131049612) (lf 8486457137089800208438) (lf 129756131049612) (lf 129756131049612)) (node (lf 958565) (lf 720657308937617428) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 126455381024870) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 1008926173768187994) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2040033) (lf 1053954475876499520) (lf 2040033) (lf 2040033)) (node (lf 3293453) (lf 828759099465662500) (lf 3293453) (lf 3293453))) (node (node (lf 46730922074131) (lf 128656551796842) (lf 46730922074131) (lf 46730922074131)) (node (lf 12013838485) (lf 116554004594728) (lf 12013838485) (lf 12013838485)) (node (lf 6778806339) (lf 8486511196778003169364) (lf 6778806339) (lf 6778806339)) (lf 3506497)) (node (node (lf 2214846491) (lf 128654404042776) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 125358017183844) (lf 12953575611) (lf 12953575611)) (node (lf 1071985919098699946) (lf 82468740972552) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3162479))) (node (node (node (lf 1204359) (lf 126454307012619) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1035927980323160118) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845519) (lf 8486511180285328752694) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 738672806958759958) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187979) (lf 981884783385329718) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1080990364876013670) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253867210) (lf 9150611986836148224064) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424537) (lf 999890383050162214) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 128652189450326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1080983764853276712) (lf 101717107957927) (lf 101717107957927)) (node (lf 13134604257418382426180) (lf 1117018059967332438) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178833)) (node (node (lf 14966579355) (lf 954868679756480536) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 128654404042838) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 909818389160312840) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 116557292929064) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 105563585953856) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 1026932877709574202) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941725) (lf 909828289865531414) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 102263641784378) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 131952938975272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832804045) (lf 126457528238166) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 111063023091786) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1117024658312331376) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 981884785868357686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577847527) (lf 9150639026026098540640) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 123705863954589) (lf 125351037157400) (lf 123705863954589) (lf 123705863954589)) (node (lf 124258908455107) (lf 1053968768185483366) (lf 124258908455107) (lf 124258908455107)) (node (lf 16175194287) (lf 104458168549384) (lf 16175194287) (lf 16175194287)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 100067101294603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 136353133330552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330785941) (lf 8634058113476532584506) (lf 121510330785941) (lf 121510330785941)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 981890280943468608) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1080966172666970152) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 1080989268585611364) (lf 14967070927) (lf 14967070927)) (lf 3195187)) (node (node (lf 8043618172539877081226) (lf 100059182333976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1080966176693944378) (lf 102816351084699) (lf 102816351084699)) (node (lf 58830516477995) (lf 101165137043478) (lf 58830516477995) (lf 58830516477995)) (lf 3391845)) (node (node (lf 3422871587) (lf 102265050841128) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 8486367065097252634678) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177905) (lf 6051207673089068548108) (lf 16175177905) (lf 16175177905)) (lf 13691314200)))) (node (node (node (node (lf 286731) (lf 100066028249142) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 126455381196902) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 981884780365398070) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8191102047635353419796) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 131952939196528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1080983767806247002) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 8412670166292385923136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 116557292945492) (lf 10537312403) (lf 10537312403)) (node (lf 101167016476820) (lf 1035944469373550632) (lf 101167016476820) (lf 101167016476820)) (node (lf 15504023779) (lf 8855464092651374805076) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 2080595991) (lf 112162400288792) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 136353133461624) (lf 105015911309471) (lf 105015911309471)) (node (lf 7584194661) (lf 747685501624123400) (lf 7584194661) (lf 7584194661)) (lf 3408241))) (node (node (node (lf 1335435) (lf 136349911933048) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 112162669559866) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791076880) (lf 8855464076158700388406) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2039993) (lf 747680006213517334) (lf 2039993) (lf 2039993))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1117024659453182064) (lf 12819226795) (lf 12819226795)) (node (lf 999919527894007962) (lf 9150666030031676768320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 101166881488944) (lf 3195163) (lf 3195163))) (node (node (lf 86871553228934) (lf 1117012563415990362) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802102669479) (lf 1080987063388209192) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789605) (lf 8412724223781565628506) (lf 15369789605) (lf 15369789605)) (lf 3342673)) (node (node (lf 1318945) (lf 116561923440664) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 1026940573351444570) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856897103) (lf 792726996127137800) (lf 62129856897103) (lf 62129856897103)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 9328836648) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732491784) (lf 1035933477881299008) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 1117004870257147962) (lf 14698569923) (lf 14698569923)) (node (lf 16577716415) (lf 855766397270605846) (lf 16577716415) (lf 16577716415))) (node (node (lf 2214731785) (lf 1026922978950807610) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 954863182198259752) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1026940575498928218) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 999910174259494982) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 102265050841112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1053942379906416694) (lf 16711688377) (lf 16711688377)) (node (lf 135805726941351) (lf 9150666049822886068324) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 123708011454621) (lf 1026943867054456856) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221259480481796) (lf 1117021361992040554) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055)) (lf 9060401163))) (node (node (node (lf 221195) (lf 13691617287) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 1026937273742819412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834326425623) (lf 8634085135074296856634) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 8191102054232423186464) (lf 3514795) (lf 3514795))) (node (node (lf 5570256915) (lf 1035933476472012864) (lf 5570256915) (lf 5570256915)) (node (lf 11289668611578869858322) (lf 105558888153128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332689952801) (lf 1080992567120494698) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 86322065875085) (lf 125351036780568) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 105564659695680) (lf 102816283967642) (lf 102816283967642)) (node (lf 109412288167125515646877738) (lf 101166210834470) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539301)) (node (node (lf 12013838499) (lf 10469687336) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 954875283403079734) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007699) (lf 828753600296828940) (lf 1007699) (lf 1007699)) (lf 119855827861528)))) (node (node (node (node (lf 548899) (lf 116558702665812) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 837769596718497846) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1053942375477067830) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 864791193073483830) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1053965468576858208) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825607806998102042) (lf 1053947873035206720) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 1080980467862077524) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 119852807929896) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772475619) (lf 1026940568519524438) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 6375596055) (lf 1080963973643681816) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 1026937274816561236) (lf 12819292335) (lf 12819292335)) (node (lf 15906726061) (lf 999887084514967560) (lf 15906726061) (lf 15906726061)) (lf 3506545))) (node (node (node (lf 1597603) (lf 100059182333963) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 1008908581582143546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 9150639002936354357302) (lf 5839167571) (lf 5839167571)) (node (lf 1007709) (lf 828759098526138390) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 1053942377423388726) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 13691617320) (lf 16040583343) (lf 16040583343)) (node (lf 6510321749) (lf 1026937276964044884) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 1071953475719954480) (lf 3326235) (lf 3326235))) (node (node (lf 18143619768341) (lf 1080987064931844192) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 1117019159478976552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 9150612001129799385178) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 53328528744465) (lf 128656551526424) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115624206496) (lf 1026943871886327904) (lf 106115624206496) (lf 106115624206496)) (node (lf 110620845065368920025317422) (lf 1071953475719790600) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847))) (node (node (node (lf 188423) (lf 125353386082344) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 116561924030548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 8486457139288823463994) (lf 51132995625029) (lf 51132995625029)) (node (lf 16510599358) (lf 999881586957221910) (lf 16510599358) (lf 16510599358))) (node (node (lf 5436088337) (lf 1080966174210916410) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1035927976698888232) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 1117012568046501978) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 120407060603027) (lf 119857237147672) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638710399003) (lf 112162669690938) (lf 34638710399003) (lf 34638710399003)) (node (lf 1974503) (lf 82471626653704) (lf 1974503) (lf 1974503)) (lf 3342687)) (node (node (lf 1008911880453079196) (lf 1080989262411497496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736546106338197510) (lf 837769592020877366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 828743704692031500) (lf 62129856716849) (lf 62129856716849)) (lf 10469179403))) (node (node (node (lf 1269899) (lf 116559776374868) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1117009266290393172) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 9150611983537613340730) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 101165807747104) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 116561923440680) (lf 1466515) (lf 1466515)) (node (lf 15101321437) (lf 1026937269984608340) (lf 15101321437) (lf 15101321437)) (lf 3244351)) (node (node (lf 121506840682637) (lf 100067101294616) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 1035933478955040832) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407411962059) (lf 101165002031112) (lf 131407411962059) (lf 131407411962059)) (lf 3457383)) (node (node (lf 15235080355) (lf 128653330300968) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1026932877441138742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 101164465651724) (lf 2023651) (lf 2023651)) (lf 125351036649483)))) (node (node (node (node (lf 1204357) (lf 123155772432480) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 100066027814966) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731143) (lf 8412697182392592056374) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 8191075027137100775446) (lf 2023655) (lf 2023655))) (node (node (lf 385031) (lf 954863185621057590) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 1053967667600113764) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 8855419045659984740416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 101166210482214) (lf 3277079) (lf 3277079))) (node (node (lf 30238650343447) (lf 123154362794070) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 131948912230440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442787) (lf 1026943867054456918) (lf 15772442787) (lf 15772442787)) (lf 3162443)) (node (node (lf 12819112095) (lf 1008908577555300376) (lf 12819112095) (lf 12819112095)) (node (lf 35738356260897) (lf 1117009267364134996) (lf 35738356260897) (lf 35738356260897)) (node (lf 15906676941) (lf 792724797103849480) (lf 15906676941) (lf 15906676941)) (lf 3473779))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080966175620202554) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 954875283671515194) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 8781442895090918227990) (lf 893021) (lf 893021))) (node (node (lf 1695903) (lf 1116992772206690358) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 123156845821992) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853149) (lf 1117009269511618644) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 909831590682116158) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685140) (lf 1080989264223535204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 864791195556511798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219110) (lf 8634103170363527299168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 10625756950164884619280) (lf 1026937269984591896) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570601027) (lf 1117015864433901664) (lf 5570601027) (lf 5570601027)) (node (lf 16175194347) (lf 111063023042568) (lf 16175194347) (lf 16175194347)) (lf 3441021))) (node (node (node (lf 1368199) (lf 131950455947304) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 125358017052772) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 1026922976333447226) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 6125057710773940551712) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 112163072041024) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 954865381221548072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101321435) (lf 1080987069562355808) (lf 15101321435) (lf 15101321435)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 128653330300952) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 1008908582655885370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2040049) (lf 122054045843464) (lf 2040049) (lf 2040049)) (lf 3473761)) (node (node (lf 1335331) (lf 1117021358502264856) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 7822284278442500816950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792527724592) (lf 7453151215494289850380) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 100064618266648))) (node (node (node (lf 1206973497100812292) (lf 119858311258202) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577765) (lf 126454307012694) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248573974) (lf 112163071639616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178765) (lf 1071957877122252832) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 123158993657952) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 126457528238120) (lf 12550824099) (lf 12550824099)) (node (lf 123709958095008) (lf 8265123246295321624660) (lf 123709958095008) (lf 123709958095008)) (lf 3375425)) (node (node (lf 990879889489084556) (lf 119858310889496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893667069982) (lf 116561924161620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1071986469458690250) (lf 101165136265224) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441003)) (node (node (lf 1351717) (lf 102266125385786) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 1117004869988712502) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 675621312663830548) (lf 1859763) (lf 1859763)) (lf 128651921014808))))) (node (node (node (node (node (lf 286725) (lf 11544002695) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 119858311430234) (lf 11611185315) (lf 11611185315)) (node (lf 1062970472097464460) (lf 8634031089679745056822) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958549) (lf 8191075026037589147668) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 126455380754443) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 1026940572277702746) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644833492) (lf 1080976073640771648) (lf 16644833492) (lf 16644833492)) (node (lf 3326221) (lf 101166076264484) (lf 3326221) (lf 3326221))) (node (node (lf 46730922074117) (lf 131955086680176) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416491669) (lf 981901273039798312) (lf 12416491669) (lf 12416491669)) (node (lf 7181492323) (lf 8634085149367948017748) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 2214846487) (lf 131952938975256) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 126457528811622) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 999881586956746760) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 1335431) (lf 128653330571370) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1053942378832674870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130856783569098) (lf 8855446061760190873654) (lf 130856783569098) (lf 130856783569098)) (node (lf 206716307161204) (lf 738672807629848598) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187975) (lf 981884783653765174) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1117019161895043174) (lf 12819243183) (lf 12819243183)) (node (lf 999920078253867162) (lf 8855473088855513284672) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490073) (lf 999890383050244134) (lf 3490073) (lf 3490073))) (node (node (lf 84023517438318590189256710) (lf 131950455947350) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 1117012562409111592) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418382426148) (lf 1080990361923141718) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211601)) (node (node (lf 12819095703) (lf 1035933474257109016) (lf 12819095703) (lf 12819095703)) (node (lf 1441187618913386528) (lf 131952938975318) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 62129856929895) (lf 91264834125832) (lf 62129856929895) (lf 62129856929895)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 116557561364520) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508196) (lf 981890282352754752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698586323) (lf 1035940076964331578) (lf 14698586323) (lf 14698586323)) (node (lf 1933532) (lf 101165136740374) (lf 1933532) (lf 1933532))) (node (node (lf 2214731789) (lf 102263910219834) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 136350985551912) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832803997) (lf 128656551526486) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 122058139484240) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 10469310488) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1008906383632629814) (lf 12953526455) (lf 12953526455)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 123708011454623) (lf 1026940568519524376) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 1080990365949755494) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040943847) (lf 5534689831825006821388) (lf 16040943847) (lf 16040943847)) (lf 9060024331))) (node (node (node (lf 9740061023700435124228) (lf 100067101990966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 116558702231636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832803989) (lf 9150566947541339553850) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 747685503637438496) (lf 3326211) (lf 3326211))) (node (node (lf 3422724115) (lf 1008911878707740736) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 1116994970222805032) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 1117018065604640868) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 88521223397525) (lf 102258474024984) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 1116994973712973882) (lf 104466155454634) (lf 104466155454634)) (node (lf 109412288176133265261609034) (lf 101165137092630) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424613)) (node (node (lf 6644097059) (lf 105563585773608) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 8633941017687197483062) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507124990128) (lf 6493929530858903093260) (lf 132507124990128) (lf 132507124990128)) (lf 13691346968)))) (node (node (node (node (lf 548875) (lf 105563586355264) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 128654404452458) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 1008906378532274230) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 101165002522644) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 136350985674872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1117012564825276506) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961290) (lf 8486457142587358347328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 828759099599880230) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 981901276059746388) (lf 14295408787) (lf 14295408787)) (node (lf 11946721428) (lf 1053958868151468072) (lf 11946721428) (lf 11946721428)) (node (lf 15772459235) (lf 9150611997831264501844) (lf 15772459235) (lf 15772459235)) (lf 3227973)) (node (node (lf 4228112411) (lf 100061329932312) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 116559775973460) (lf 12819325111) (lf 12819325111)) (node (lf 16175177963) (lf 792721498568917000) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 1597579) (lf 136349911965816) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 954865386053599290) (lf 127005338427555) (lf 127005338427555)) (node (lf 1513271052884099088) (lf 9150611981338590085174) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1007723) (lf 747680006884605974) (lf 1007723) (lf 1007723))) (node (node (lf 1302667) (lf 1026920779927552054) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 100067101294632) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 116561923457108) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 909828291610361904) (lf 3244315) (lf 3244315))) (node (node (lf 100065692762246) (lf 1026943869403299936) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669463) (lf 1035953265466703912) (lf 135802102669463) (lf 135802102669463)) (node (lf 130307497681061) (lf 8486511200076538052698) (lf 130307497681061) (lf 130307497681061)) (lf 3342675)) (node (node (lf 35736342749209) (lf 123158993305624) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 1053962171115716698) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897071) (lf 93463186325512) (lf 62129856897071) (lf 62129856897071)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 119855827861544) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1053947876390813760) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 954865381355978810) (lf 14698569875) (lf 14698569875)) (node (lf 16040845503) (lf 82468741349398) (lf 16040845503) (lf 16040845503))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 100061329932328) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690034775) (lf 1035947774753685594) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 999910174259544138) (lf 3522857) (lf 3522857))) (node (node (lf 102815008792731) (lf 105563585773592) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 1080963977670688822) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108016365720846502) (lf 9150639029324633423974) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162463)) (node (node (lf 123708011454609) (lf 1035951066443415576) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687883331) (lf 1117024660526923888) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023)) (lf 123154362793995))) (node (node (node (lf 352267) (lf 13691617415) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1035944472997576788) (lf 97318390292645) (lf 97318390292645)) (node (lf 65427317907527) (lf 8855446063959214129210) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 792721500045443104) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1053947874981527616) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 1008911876090232872) (lf 1499315) (lf 1499315)) (node (lf 1585320401457348688) (lf 1117021364139524202) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035)) (node (node (lf 121506572230805) (lf 128649974317080) (lf 121506572230805) (lf 121506572230805)) (node (lf 855786745484361882) (lf 981890283426496576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407546245323) (lf 666609712007053320) (lf 131407546245323) (lf 131407546245323)) (lf 3359079)) (node (node (lf 15235063971) (lf 119857237147688) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 112162400550966) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7010510422517748121612) (lf 811091) (lf 811091)) (lf 123154362794008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 864791194482769974) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 1080963973643943990) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 828750302432985110) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 112162400952374) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1080987066341130336) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350219) (lf 1080969471202082880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 101166210383910) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 1080980468130512980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 123151745466408) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 6375858207) (lf 112162668757016) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 1035944474071318612) (lf 12819292319) (lf 12819292319)) (node (lf 16175177957) (lf 747687700647411720) (lf 16175177957) (lf 16175177957)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 100064886702120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1026922980091658298) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 9150666024534118629430) (lf 6107603027) (lf 6107603027)) (node (lf 1007677) (lf 792716002487304214) (lf 1007677) (lf 1007677))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 116559775957032) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 1035944476218802260) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 96762392526896) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 1117021358502264872) (lf 135802505322663) (lf 135802505322663)) (node (lf 56631493189671) (lf 9150621008329054142554) (lf 56631493189671) (lf 56631493189671)) (lf 3473749)) (node (node (lf 53330676293657) (lf 131955086458904) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115221553312) (lf 1035951071141085280) (lf 106115221553312) (lf 106115221553312)) (node (lf 13503521126143666798638) (lf 104465953177608) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3375485))) (node (node (node (lf 319495) (lf 125353654517800) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 13691486294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 8855392020763685584954) (lf 51132995510293) (lf 51132995510293)) (node (lf 15973728446) (lf 1071939182068891670) (lf 15973728446) (lf 15973728446))) (node (node (lf 5436219409) (lf 1080966174479351866) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1080963973643681832) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913153249393756454942) (lf 1026943874033811552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867)) (node (node (lf 120409073885339) (lf 123155772080152) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 954865387127341114) (lf 34638576115755) (lf 34638576115755)) (node (lf 2040039) (lf 87969184874504) (lf 2040039) (lf 2040039)) (lf 3375457)) (node (node (lf 8265006124671624773776) (lf 1117018059967332376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504854511622) (lf 8412553067204515938358) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1657386792662171728) (lf 7010429357724455305228) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 10470121496))) (node (node (node (lf 1400971) (lf 116559776407636) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 119857237147734) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248672326) (lf 8634112156672061128762) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 909828290536620064) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 116561923858516) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 13690912808) (lf 12550856883) (lf 12550856883)) (node (lf 123710025212065) (lf 1035944469373567060) (lf 123710025212065) (lf 123710025212065)) (lf 3277119)) (node (node (lf 121506572181645) (lf 102266124582936) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244511) (lf 1053947877464555584) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407411962027) (lf 999880487445102600) (lf 131407411962027) (lf 131407411962027)) (lf 3539303)) (node (node (lf 12013887651) (lf 131951865233448) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 1035940076695896118) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635)) (lf 125353654517784)))) (node (node (node (node (lf 1335429) (lf 125354795655268) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 981884784794615862) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 8634058111277509328950) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 6125057705276382412822) (lf 2023607) (lf 2023607))) (node (node (lf 385055) (lf 954863185889493046) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1080989265364385892) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 8486511185782886891584) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463))) (node (node (lf 47830836387863) (lf 125353386082390) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 136347495612456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8634112179769926238370) (lf 1035951066443415638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211)) (node (node (lf 14966595743) (lf 1026922976333217816) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 119858310889558) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 101166210138120) (lf 15906676909) (lf 15906676909)) (lf 3506547))) (node (node (node (lf 4630585349) (lf 105557411561483) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1116994972639232058) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839151123) (lf 112162668986426) (lf 5839151123) (lf 5839151123)) (node (lf 892989) (lf 855785094336987158) (lf 892989) (lf 892989))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 125355869110312) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305045) (lf 119860458373206) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 12348604484) (lf 3309861) (lf 3309861))) (node (node (lf 1261021641035644936) (lf 1080990363466727526) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 112162401255478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400238163494748198) (lf 9150612004428334268512) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408215)) (node (node (lf 10625756967207516225552) (lf 1035944469373550616) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 1053967668673855588) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090831) (lf 12348686344) (lf 132507192090831) (lf 132507192090831)) (lf 3473789))) (node (node (node (lf 22541666164741) (lf 131950724382760) (lf 22541666164741) (lf 22541666164741)) (node (lf 129205167038635) (lf 126457528680550) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308438262509764628) (lf 1053944574500323386) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3195139) (lf 6493992592248802672672) (lf 3195139) (lf 3195139))) (node (node (lf 96767761850508) (lf 954868683179196480) (lf 96767761850508) (lf 96767761850508)) (node (lf 1080961229026328720) (lf 981886979388424232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195679) (lf 1117015866581385312) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 131951865233432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 1026922981165400122) (lf 105015911276715) (lf 105015911276715)) (node (lf 136355549855972) (lf 666609718516678668) (lf 136355549855972) (lf 136355549855972)) (lf 3490145)) (node (node (lf 2617548835) (lf 1117024657037197336) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094792527882) (lf 864791189785149494) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 666609716033650700) (lf 16175194349) (lf 16175194349)) (lf 102263641554968))) (node (node (node (lf 1206973497100812292) (lf 119858311290970) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577741) (lf 128653330301014) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843413) (lf 981896881838440512) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 125358016913508) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 128656551526440) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 8412697198885266473044) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 990878240020267148) (lf 123156845821976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 13691617366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1071986469458690218) (lf 82467935666184) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457387)) (node (node (lf 55528088969251) (lf 105564660269120) (lf 55528088969251) (lf 55528088969251)) (node (lf 130305886871693) (lf 8043735279319965663286) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691)) (lf 128652189450264))))) (node (node (node (node (node (lf 548869) (lf 11544002699) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 123156846313568) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464460) (lf 8855392018564662329398) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 128654404280426) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 1035947771532460122) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 1117004870659801152) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 999900283352629284) (lf 3162383) (lf 3162383))) (node (node (lf 1243006692703223812) (lf 136353133158520) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12349489316) (lf 1008922871206674472) (lf 12349489316) (lf 12349489316)) (node (lf 6913024067) (lf 8486529211176512684116) (lf 6913024067) (lf 6913024067)) (lf 3547567)) (node (node (lf 4228128799) (lf 136350985551896) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 128656552067178) (lf 12953575599) (lf 12953575599)) (node (lf 7584194667) (lf 1071939182068416520) (lf 7584194667) (lf 7584194667)) (lf 3309935))) (node (node (node (lf 1597575) (lf 131951865421936) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080963976596946998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161204) (lf 828753600967917590) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1080992563899269226) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253801626) (lf 9150620994035402981440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522841) (lf 101166478917674) (lf 3522841) (lf 3522841))) (node (node (lf 84023517546408279848181766) (lf 131950724382806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 1026943867054456872) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134604257418382180388) (lf 1117019159478976598) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244369)) (node (node (lf 14966579351) (lf 1053947873035026456) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 136350985551958) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929871) (lf 999890383049900040) (lf 62129856929871) (lf 62129856929871)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 4630814725) (lf 4630814725)) (node (lf 1333088032240467976) (lf 1008911880117026880) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295916739) (lf 1053954475473846330) (lf 14295916739) (lf 14295916739)) (node (lf 16577847519) (lf 999900282413105174) (lf 16577847519) (lf 16577847519))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 864791188308672552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832738461) (lf 136353133035606) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 130854232637520) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 11544002584) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622839) (lf 1026920782142144566) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 9150621013826612281444) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 106113677893777) (lf 1035947767908483096) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021381) (lf 1117019162968784998) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040943823) (lf 5682263784414951669772) (lf 16040943823) (lf 16040943823)) (lf 100064618266635))) (node (node (node (lf 9740061028098951421958) (lf 105564660097088) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633913991695816810634) (lf 981901277469032532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120960574963860) (lf 8412724206189379584058) (lf 120960574963860) (lf 120960574963860)) (node (lf 3350935) (lf 747685503771656224) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 1026926277217255488) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 112163071459368) (lf 3691405347) (lf 3691405347)) (node (lf 1008928926708908190) (lf 1053968770332967014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408183)) (node (node (lf 88521223397517) (lf 105557411561496) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 112163072344128) (lf 104466155454618) (lf 104466155454618)) (node (lf 109412288176133265261609002) (lf 82471627128854) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457381)) (node (node (lf 11208532131) (lf 13691486248) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 8855301946572114755638) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007735) (lf 828744804203675660) (lf 1007735) (lf 1007735)) (lf 116557292929048)))) (node (node (node (node (lf 286739) (lf 13691486343) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 131952939335792) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 1026920777310191670) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 999900282278887444) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 136350985707640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1026943870812586080) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357961242) (lf 1008911876090413120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 792724798580326438) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 1026937272333533268) (lf 10537312389) (lf 10537312389)) (node (lf 12349374612) (lf 1080980466318344232) (lf 12349374612) (lf 12349374612)) (node (lf 15369789635) (lf 8634112170965712289876) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 981901278542774356) (lf 12819325103) (lf 12819325103)) (node (lf 15906726117) (lf 101165807435784) (lf 15906726117) (lf 15906726117)) (lf 3457393))) (node (node (node (lf 1335443) (lf 11543830568) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 102265051070522) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473473078771728) (lf 9150620988537844842550) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1007707) (lf 8191102048734865047574) (lf 1007707) (lf 1007707))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 102266124582952) (lf 12819226791) (lf 12819226791)) (node (lf 6510321755) (lf 981901280690258004) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 101166881570864) (lf 3277083) (lf 3277083))) (node (node (lf 100066162565254) (lf 1035951068658057312) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642841255) (lf 1080989262411497512) (lf 105015642841255) (lf 105015642841255)) (node (lf 15906676901) (lf 8486529214475047567450) (lf 15906676901) (lf 15906676901)) (lf 3375445)) (node (node (lf 53328528793625) (lf 125358016593944) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624272048) (lf 1080983768879988826) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076833871) (lf 101166881308680) (lf 61030076833871) (lf 61030076833871)) (lf 3539321))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 58827831861283) (lf 1080969474155085888) (lf 58827831861283) (lf 58827831861283)) (node (lf 981901281160872082) (lf 8043735281518988918842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16510730462) (lf 82468741365782) (lf 16510730462) (lf 16510730462))) (node (node (lf 5435957257) (lf 1053944576446644282) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 1008906378532012072) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690001951) (lf 1053962173263200346) (lf 53332690001951) (lf 53332690001951)) (lf 3162411)) (node (node (lf 120407194837147) (lf 13691486232) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1116992774689718326) (lf 1531963) (lf 1531963)) (node (lf 16175128805) (lf 9150666050922397696102) (lf 16175128805) (lf 16175128805)) (lf 3244383)) (node (node (lf 864779649745649808) (lf 1035953265466703896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687948871) (lf 918836590779252790) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 136348502523915))) (node (node (node (lf 614411) (lf 13691617291) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1053958871507091540) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 8486529196882861523002) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 855785095008075808) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1080969472745799744) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 1026926274868150312) (lf 1532083) (lf 1532083)) (node (lf 1585320401457348640) (lf 1117024662674407536) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391803)) (node (node (lf 88521223348365) (lf 131948911853592) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 1008911881190768704) (lf 4362575931) (lf 4362575931)) (node (lf 131407546245291) (lf 747678904554258440) (lf 131407546245291) (lf 131407546245291)) (lf 3408231)) (node (node (lf 11476983971) (lf 123155772080168) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 981896881167351862) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 747674508655378444) (lf 811059) (lf 811059)) (lf 125351036649479)))) (node (node (node (node (lf 1106053) (lf 119857237516378) (lf 1106053) (lf 1106053)) (node (lf 56627600613411) (lf 112162401124406) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 1116992771199778870) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 720658408449245206) (lf 16712130791) (lf 16712130791))) (node (node (lf 253963) (lf 112162400288779) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1117015863360159840) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350171) (lf 8265123235300205346880) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 101166210400294) (lf 3162391) (lf 3162391))) (node (node (lf 30238247673875) (lf 1117009264881107028) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 125351037157416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 1080983764853276758) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 10805829787) (lf 954865381221548056) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 1053958872580833364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16175177933) (lf 101166075904008) (lf 16175177933) (lf 16175177933)) (lf 3391859))) (node (node (node (lf 872488965) (lf 102263641554984) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1035930179346415674) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933443) (lf 7822284280641524072506) (lf 5704933443) (lf 5704933443)) (node (lf 958557) (lf 792716003158392854) (lf 958557) (lf 958557))) (node (node (lf 1695879) (lf 1080963975187660854) (lf 1695879) (lf 1695879)) (node (lf 35737416622121) (lf 11543429160) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853205) (lf 1053958874728317012) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 1071953475719970864) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 1035953267681312868) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 1117024657037197352) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 9150639022727563657306) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 53330676293649) (lf 136353133035544) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 1053965469650600032) (lf 4765294659) (lf 4765294659)) (node (lf 13503521126143398363182) (lf 12348588040) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3391869))) (node (node (node (lf 581639) (lf 126452897726504) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 119860458913882) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509879364) (lf 9150539925943575281722) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135255903944894) (lf 828753601236353050) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10805715085) (lf 1116994971229945914) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 1116992771199516712) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913153249393488019486) (lf 1035951073288568928) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326251)) (node (node (lf 120409073901723) (lf 125354795368472) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 102266124812346) (lf 34638576050203) (lf 34638576050203)) (node (lf 1974501) (lf 12349038600) (lf 1974501) (lf 1974501)) (lf 3408225)) (node (node (lf 1008911880453079184) (lf 1053968763756265496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 8633913996089433210934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792662171696) (lf 666609715228344332) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 9060024344))) (node (node (node (lf 1663115) (lf 11543830614) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 123155772080214) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672278) (lf 9150639005135377612858) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 101165807829024) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 119860458741850) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 119860458373160) (lf 12282388643) (lf 12282388643)) (node (lf 15101321377) (lf 1053958868151484500) (lf 15101321377) (lf 15101321377)) (lf 3309887)) (node (node (lf 720662262378037388) (lf 13691617304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211743) (lf 1080969475228827712) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407411765419) (lf 747680004065902600) (lf 131407411765419) (lf 131407411765419)) (lf 3359083)) (node (node (lf 15235113123) (lf 136349911810088) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 1053954475205410870) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 6493929535256949604372) (lf 2023603) (lf 2023603)) (lf 126452897726488)))) (node (node (node (node (lf 1597573) (lf 125354795688036) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 1008906382558887990) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966972619) (lf 9150566945342316298294) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 828752501456273430) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 100064618528822) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1117018062383415396) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 8486529200181396406336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 126452897726550) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 1008926169741606952) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 1035953265466703958) (lf 1876069) (lf 1876069)) (lf 3244363)) (node (node (lf 10671579287) (lf 1053944574500093976) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047702576) (lf 123156845822038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906480301) (lf 91264028819464) (lf 15906480301) (lf 15906480301)) (lf 3539315))) (node (node (node (lf 1409392645) (lf 105562444922920) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 112163072213056) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107586627) (lf 981896881435787322) (lf 6107586627) (lf 6107586627)) (node (lf 761917) (lf 101165136642070) (lf 761917) (lf 761917))) (node (node (lf 7600842271574581133446) (lf 112162669420602) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 126455380754472) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101305037) (lf 123158993305686) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 12348686404) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527685128) (lf 1080990363735162982) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 954863188104085558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16040911075) (lf 8855473106447699329120) (lf 16040911075) (lf 16040911075)) (lf 3424599)) (node (node (lf 87046201075363972919787536) (lf 1053958868151468056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 1080989266438127716) (lf 14161633475) (lf 14161633475)) (node (lf 16175194343) (lf 122058139484168) (lf 16175194343) (lf 16175194343)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 136348502523944) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204361715875) (lf 128656551936106) (lf 129204361715875) (lf 129204361715875)) (node (lf 14832804051) (lf 8265123232001670463546) (lf 14832804051) (lf 14832804051)) (node (lf 3227907) (lf 828752502127362080) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 954868683447631936) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 1008908577555300392) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101321423) (lf 1035953272311824484) (lf 15101321423) (lf 15101321423)) (lf 3260721)) (node (node (lf 8043618172539944263818) (lf 136349911810072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 1035930180420157498) (lf 105015911276699) (lf 105015911276699)) (node (lf 1925227) (lf 666609718919331852) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 2885984291) (lf 11544002600) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519692063694858) (lf 8265006136212335362102) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192107185) (lf 8191020978444014092300) (lf 132507192107185) (lf 132507192107185)) (lf 102263909990424))) (node (node (node (lf 95118293082253) (lf 123156846141536) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 131951865233494) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950549) (lf 1008918479602712640) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 747687702660694052) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 126457528508518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 131955086458920) (lf 12416606373) (lf 12416606373)) (node (lf 6913040483) (lf 8634058127770183745620) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 990879889489035404) (lf 125355869110296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691405495) (lf 119860459044954) (lf 106115691405495) (lf 106115691405495)) (node (lf 1071986469458493610) (lf 82468069883912) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506539)) (node (node (lf 55528088969221) (lf 13691617436) (lf 55528088969221) (lf 55528088969221)) (node (lf 129757137707210) (lf 8265096208204882935862) (lf 129757137707210) (lf 129757137707210)) (node (lf 135255098540210) (lf 6125039689778361270292) (lf 135255098540210) (lf 135255098540210)) (lf 131950455947288))))))
set_option maxRecDepth 524288 in
private def p30079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4132426780ea099a774c0751dd109a603a82688adf01d42b7413180b204c2046c0710119022e038808a825701640954edb80e63b6a0aec07302b9056e039815a82c301cc0b04ff98a3200d27fbc0ed025b01640964ff58d6e06e2097c059025d3fce1088ff18b3619127f7c59f05053fb614880d1073a0b0a7f5c4f90c893fa60ce84f703a13f9e0ee82009f8b164c14246f78b761952361c7510ded0df61be86c30f421bca756cead048236ea775c5f50ca51c8674c83131c851aa637c8720818f19ec03cc7b10d51010603480c7008201e2368c1e704211a6636882548d1b01d477540a18d1a0282345c0510142014434587a10d323f140914fe58ba610b27f1c06d1f193f86387866e8ccf014403786671fa11a26050871d0d113f1e1de8fc69ef33de40504f53852a3d4a7efc7110e3b1ecc38e4fdd80ea0a8405f43f780ee0fda7edc2d5017d3f6606d81d09ef702847bd812487f301dc1fc4fd780b60a8c05f4fd5831a01ac07383131f193f4e05582de80fb00dc03e4fd1881a01441de83d29f9f01441e94fcb9f9602827e6c72308593f2e345867300c91a4634880a09f93014409b81249f8f15841f04fc5862208ca77bc4eb1ded3f0e33987268cc301443304fa9826e3ea2343c68701413f067ab82268f2f1ee43cb85f09f7f014411f803b00c11b7633986dc9f7b04dc0658241051e1b1a7c0c4eb085d3d860c080a7017216dc1bd85d107320b7a363c0511f021d443638225001e00147b04f8180a219dc34e8f809ef33de411446f58f0a1bd27b1c0a11ec606fa7b3c01501423d9c32e4fbb81da0c2236ac7510da93ee602c81a702551c363d0870c9f6f178477d47198df21c627dac68901413da61ab814781423da40a34ef7814210bc77b86868d2700e402880cb00c61a4c0834fb39f460e927b8c1e71ee13ec602880c300f2018c7d7c6730cfd09461ab82509f5b12bc21d84cd091d3d2602d8f489f5701b412846ef8f721bba7d4c051019606140dc81231efa1ada7d3c72b0df21a127d2c0d904f20b627c4c07101b209e47c44fa38f4e1bfa331c6630e553e860fd830c9f3f0a8c11946258c4a19043d287b90f6d1b2e3c886ca9e9f02847a780628c4f180421a84b10c4d19ae33587369e930a8c7a44f9d9e3613ba3a2c7b90e893e6e15e839e8f4f1ea43d3468f8d1e02827ccc10106111cc63dc87309f2f072c1d94f4d81ae3d32349c6930f6619c27cac2530da302847b386d08d9f1ec43674f9383c214dc1154f918f421b0a339c7a10ce53e3e09b81b89f1b014c0508f7b02511b6e36886db058919f63d9867c9ddb17c43208eed0f293e2e2928f5b8be23d6c3b04f898096022a7c3c7b30da13de67bc86c29eeb060c35fc0a100f61a1c3d8867a8ccf1c64331c0a10cce1a4232dc6bf0d8e196c331866f0e2e3dd2389c68b0141198605086870d16196c330866f0e263dd67ba80649f0b02841e9868b1f071e843894f8180c2000c09146db8f661b6a7bfcf7b01413dde7bb80a09efb1e8434c4f7b8d323de63d0868a9eef1a3478881228dc3198c3704f75800e0f4a7a6c07102de3d3234bc7b10d2d3dce03080a11e9f3d3c3374f71855e016c19282328d5f1e143574f6f864a0c1a7b6c18b02453dae3d886be8d571ecc355470f8f621c3a7b4c6ab1ecf1ecc3444f658d6a06ea7b1cf4f0d69057e039815e8d8b029c16c469b8d361e143624f61824601847afc6970f6219ba7aec7b30d253d6e3e187949eab01d47aa4f0780ee3c1a7acc6630d8d1de63dc87789eaf1b1c05086630d1d3d5615582669ea707841124f518586028436c8f4f8f621a1a7a6c04901153d2e02d82af1e93079c119478f80b60abc0f382348cd319a43c7416380e6058a375c5bf0ca119b633686ea83e707c40f985fe9e53131c7944f4784260c5a313c4590e6e189c335c66b0f593cd630486228ddb3cd43764f4585da0c227a1c63f07411bee37d86e58f861b927a0c4b90c893cfe08f83188f331e642f847338f521cca79ec6150ca13cee26f8f309e73047c09d46a58cd61a9279bc72f0e871f0c3a14f358f861e8a39dc7c30e753cce1b3836905f60992798c2d7059e02fa797c02f00621472796c4c7010207240bd4f2b83ee0ab41324f29838e02040bd4f278c26047c23b4f258556098a791c2c103620e92790c2a904c93c7e261859b07fd110621a84410792005438487b10cb13c762c884b907da0ffa78dc7a70f521d6278cc6050866115a0f5c1eb03d20daa78bc36706d601d40f482ab04c93c561c183669e2702ac05d81d09e231e1434d4f0f85de0c1a786c0b1016e00d2785c6410eca1ea43dd4f0983d607b42ff4f07883e0fe2782c423017d3c0e079844e9e030674273474d8f621d3277fc0ed0229076625f840883a7076405381d29dfb167c3224efb81b60eb416f4ef988561c3c77bc7b10e4513d60ce81d109ea191277ac641073e1edc3dc86fc9de7083c10480349de3167c777c4c70c89123624686410e863bb63e187b48adf15bc775c2ad04cd3ba60f782629dcf180431285251dcb1e943b1c7b90ec53b8e2cf8ee1897e191276fc4af091d3b76300860b0c4d3b6e07e815c8c5318043144ed98c0218343134ed7949e0dbc51d4ed5888e112401a4ed38c620b941b9836f06b13b46257862f099a10ec2464ecf843a0912311c6010c45) (ReplayFast.packedGroup 6 0xc7236bc7850dad437e1528396a1bb0a9416c50db80ea0aac05f50d9855e08ca86bc0e101ce371a86ac0fb02c5434e32e86709ef7014c7bd50d18a2a433e30f85fea19b0a340ef8252a197067c07a81309eff06147bf8126a19306841b082ab072d0b861b08f2485b70b8405482daa18f0ec40b88644a18b0dfc17a8364a18713fc29250c18866116285fc6f90ec13e2e31e86390c6a13fc7c550bd897a191285dc0ef02b542e61a3833ca16f0d2c1da50b58b1a1912859c7650ef542c62fd8530a15f12bc27750818b124202856c1551fa942ae2228466a153083418650a785de0c32852c25d06d5428e286857aa143072c1d8509f897642760aa84a49e373c6c311509b80d601bc24884350e8e42663998458a12f1e9431150958a22143c01a5093888a128a848c4b50c89423e25f8fc09fb70b347ed449189621242846c5c30b82070c27d4fa38b8602fa0e4cfa30741070e0e481c3017d422e088830ca113163c322508785a60eca442c25d0af9208e44288230c89240617783649047208c2638900a10b0b4c2f2508383d20992840c06f00da41d2442c9010b3e221283fc62320fb1e9c3bd507b8c960d9a83ccfad0e8e41de3d38622a0eb14042b550738842173a248c435092141c602a87171f063d64389800b044d41be03880d7017d41b62638f29017e01c40bd506b897212a2834c53b0ee61b8a833cfd100fa419633e8710a0c70f4c7f08064a0c3144c2bd505f898205fa82ec03d07a6416e7f08062a0b3167c2034edb893a3b6a82bc0fb05de056a82ac0ef032e05940ad505384220bc418450518192010c03d50098b1e40227fcc15b02be03f42514ecd8d221cac2154ecb834a04aa28dc51b1ff13b26765841108323b22765cecd081e3b2a827c51d0bfd41361d680db1e9a05bc024827d04f2023480c9010a09701c40be5049898a1912823c0ed1f71411630e864ea08701b414b8f688d3301b414b83570d313aee25f83fe8e431c8475d50418b82193a81bc2ed060d39d61d58e74837306e481b86b69f2b01b47ca503f88221a1a81ec059034a02fa81dc03700c540e6188812e8f7f00dc3df50378ce6018a81ac00300c540ce2c88580a0631bec1cf502f8b223bba816c5c70c9d20962c08824a057104c7da5029834a0a941d38327072d409e2c690258b7615fa811c2a70bc20b723ccc0370f311efe3df8062a04309ec322501f8cde018a80ec03b00c5406e0d48396a033130c322501785b20b7c80ac599050d404e2cb8eee9e0b06a47825011822a03c4183500f8a261602806c3b707a1402e2c982869e0b0acc78250098a1a1602803c0ed025540163378064a00709fc3224fff8d0e1a4433787191ffd400678482109fff019400383d09ffb11bc0944f658d0e3d927e6c6871f993fee0d484e69fcb1ad40de4fcf9f9e0e5a7eac2ef06d51a0e36a868300f93f3e159864e9f930edc1e946db851a1b6c1294fc78e4610aa7e0c5910c893ef62cd8eee8e831d043964fb1864e3e4e0d2812e9f030d3c1cc83969ef319fc34a81069eeb190438283a09ec3063c3434edf80c23d7c7b647c38c560d323e0c0650f7f19c433e807a868319cc0324339867217dc1a0468b80b61a2a3dec41d1ec11eee03486be8f7301547e0444180aa3de2062c0c51ee910fe21f84408f6f03547f24667882a199a32dc0570cb5094603682508f67033c21547b188223e023d4c06f1f8d1e8614d8fd48f3f015c7c9469381c61a4a3ccc0691f611e460c28fc88f1306147de4787881e3f3a03ec06900f90196028806480c30144030406380a2018a033c05100cd15a631685688ad718b42b545678c5a159a2b2c62d0ac9124e3178492844b0154112425380da094a0a4c06b0291052e035814a87a7015c1e943dd80de0f721e8c05707a10f5e02b83d687ab015c1ea422b80aa08aa113c055044d08a602a82288253014c094412580a60492093c053024d048e029812287b701bc1ed43df80de0f7a03dc06900f5116e302845a88bb181422e44598c0a116212ac06d04a90f8603783e086b318c41ac44918c5e1242247c62f091d1e0e3178ede86b718c41ad44578c0a115a293c6030a4d148e30185228a4b180c292477d8f521e623b8c7a90ee11cfe3d4873e8dd31ea437446a38f521a8a3b2c7a90ec91d7e3dc879e8cbf1e8432f46958f421a52343c7b10d0d19663d886588e371ec43c147078f621c6a382c7070e091bc638386f08d9b1c1c36646a78e0e1a9a3aec75f0eb91d2e3af874a8e831d7c3a047378ebe1cda3bbc7910ef91dce3c887728ecf1e443b346658f8619923b6c7c30eed1be63e1876c88871be422147858df21e223a9c6f90ea51cae37c872a8ea31d443c346bd8ea21af235cc7850d710bae3d982ea8cbb1ecc32e470b8f661c2a35dc7b30d7519063e086408f6b1efc320479f8f6e19023cec7b50c811e6e3de86408f2b1eec32045f18f3e17c2396c79d0be11b8e3cd85f08ccb1e542f844438e5a110a175c6e305d5005633280148cbf197c00a465d8cba005232cc65900293d4e02a8f529edb039c0298f6c9f3f016c7cf4fad8c5e3eb2795c0751e553c8603a8f209e4b01d479243f380ee0fca048c0710121023e038808e8467016c11943f580ee0fd211dc05b047508de02d8236846b016c11a423980b608e2135c07504d5098e03a826284cb)) (q (ReplayFast.packedGroup 6 0x1ee2490c65b044d1bee37d83a0922b09ac17a8366920b067c09548c58192063c245807b018e231247ec29d044d0d0621583410e4d1c7e20683db07921c3438f48d58a26160a466c0bb0156075a465c2a903de09c4790858d05b9231607181489173187432848b1893a058a456c48b029522a61e085fe913b0a54115489982d642ea448c1b5111f07243144881839a13ea42ec17b20be03bc0b14859884215cc1e083f490ab070c3f247498eee1d22428c12b0685212e02d8235005602fa422c5010a0a337a41ac5bf1017186c32747f98a02148a3f2c4c109f51f7e30e83850ca51c86321817b02f20124047440787da101a366c2f3021a0c32341c5a50a0a1592142c59f01120a12235c07700ea403a18fc683100e223c18f846b0d9a01c403a85850b160a1c10688548d9b207c447846b106a2164308868305ca201c3ef88590c62180c27f84830902212c4288845096614f62198eed0e5a3e2c39b81fb21820404187446b900e1a0c447831f08d622c429e88ad0d9a01c403a90eb03f60a1c2cf88988d9b223c23587690e6e1d742408483113a22a4440880a8a7b448c403446b80ee445440f846b0ff202bc01582330e4201c4490811f1bce35ec720805f20ce3912235c8072246207c4038683111e0c7c057802b0466445489280b1015e14f42e7821d00ee01d4235859f0fca1c847458e271d3e1584491446b843a01dc0388075050a0a1c20182b503f623f4875846b0ed514f610e861100ee01c403a85930b020a14143857f09fa0ad40fd85a30a761dd4235c6cd04890c7e318912500ee01d445c885d127e0b9410e8611224624ec301831f09fe164c2bf85a3090241a4493843312290c7e892893b127e01c403a8939063e1d8486181fb120a0a1a18fc93f1282141405880af0b9e24ec301861110ba087437286f90cca14f479e8371063e11ac493488f900e4494891855c90cb169474f48398eca1e323efd12310a91a0e41c886503f6201c89288d5112201dc03a91231196162c34188d10b2615fc2c085a309fa144c29288cd0ec2184410e86f90a751a0e403912511aa448c465858b107221940fd87df1122207c88a807100ea1404292876b0d9a22fc2cf8285056a09141258219042a017c4478e311bce1a0c7d5488f8fbe224408f88c48e43390c74c8dbb0e423ab409b8e7490cb201c0388075228920b639d8476900f21942418865100e44dc4164865900e219444746eb8c361baa43cc10108b121964328878a2a313fc3018eec914b173c3274865914a2194265915922a2455a8acc07700e612ec253515791f6133447c5155852a1a1a432c8a5103e219488a80b1015a455c27391550fca45462639150a2af01dc00c802b00e612ec25485fd060e156410848a5816202b445284e710ca207c88a91571036133440c51578faa455608f8e46a2a700ac11948a5914a21c48a8c07700e210028a7c2dd076945367cc90c0a29717f41844829897e20a28a4c5a30ca940962c69024a28f1cdc22b51318e6e1cb2896c6210909240e2ca8644914b12e44084881896601c403988a5035605ec0bb84bb1101229625984ef099622942638898914b12cc03b807100e605f425388818202229243ec75f10eb1e9431448258a2617142c1481f869644b440f8807904a201a414c59708092096432860d226e450c44088750966188c3d287ad0e621d7441481ab09de132c43e84b300ee01c4039817d094e209243ec4c710e120a6038807302f605dc25d8825820244e443e481f903e44c4405481f920620a48919131103e167c408481f8c1a01dc0388075050e07ec31187a50ec6207c2c58525224213f4412512380e201d42ce9122905344941d6882900e201d41829147050d20a6038807302ee20a28a3d125120b167c482490380e201d414282810b0a167c2c9859d03f6240c30688989207188c3d287631206448447e512580e201d41699124a28b0a1c2cf88bea26344c4182807100ea01cc0bb817d075a190c142514380e201cc262811102f944de0388073226d44ee25a913aa28316dc3a8868e9b5708fc11e8daa9247047c491440580ee01c4202513f8c1a44f63008624a27701dc03984db094d44de26081cb02f5229622c8435114944ce03b8073096e44ca79fc6131e7d44b6416912d226d44e621a8458a26f01c4039817b02fa072c89ac111090944ce22284a8a26301c403a807305020a1c1d6912f8c8605ea896c4c7121144ae265848ea25314fc2ff51278b261912892c5990509448e1068286a2371834172911aa04b01dc03a9024a243140429249399272162c2c48940927324e42c3893aa23f0e7c37f87a70c514476306911b8632188c88cc66d0f5d445e3358458a22b00a40568130a13342643ca5113855207bc11a4f5f9ebe048a888c0db221e079c15182110a9e0b72887c2a3220d44360fa81f70bfd442e3ab84eea21301b4146868ea20f079c11a510580aa077432c51038a6e0f52880c0e71ef543fe03784170d0d43f614d81950e2543ee11f8fe6a1f306841b0815aa1ef036c0cd80bea1eb036c879c19d017d43c6150826d21df07a413150ed8062434476a8114a1d7162c86150e98a023b9a293c52721cf3b9431150e5a1b602fc039836aa1c7175c870c6690f55416e399877a8f0b416c1e845e98b0616441f9431d81ae377218ac3150bd2) (ReplayFast.packedGroup 6 0x47e630d850b0a9947de39b8768a3e7108415691f2a3eb186c2a651f384d600cc1fc507f8c1241fc3414f3783f614c2768ced11e6e477a8f4c38323d1416e82d84589f9b3c0c2ff4c6d81aa3f32634cc6d21d631a28f8c025016a09aa0e4c1c91db13dfe0298f7ea3df161c6a551ed8c1641da8f5c1ef055209aa8f4c6550ca6186c8db51e78c2a194a0eac19703a947966a8858b1a9122de18888b68683033c1a0485d89822172821c18d20851a660c68698924f033c493471f87721c7a87ec05521f9478e20987b68ccf033c33344798c1611e28ccc593233145fe02a917e915b063c45644078972101a87dc03b21f5440e20d9102a1ef0a9487b47bf81921efa128c29704a11ec606987b08f5310543d4479f85321e7a349c1390d25476625d91d887b710341ed51a38546468a7dbc2a71f6d47860cc812a920b03d448246838b0e1a0a8efc4b32181426e258909aa3bb030c03e50a38b1e428a458c1a31161465e2a091969db7068c76d4f2b8aea3caa774c2a91dd1474e2b883fd04ee474c8ee808ea13b0fdc1fa8033077e427413451dd803a007c13280bd07e9476e321864f0caa17d41b084a4924314dc49051d982aa129a8ebc64323ab055425285fd06d5474e05480ab04ca00cc1fa51d18bee0d92335c66b1db9473e0e587e4a39b079c11951cb870619428e4c3851171471e1b888b8a38b0a8c11c51c383ce08da8e0c58b0a4517a62f4857ca37f176c8708628a37b033449051bb8bfa0cfa8dcc2ef06cd46de21082ad0aee173a490c865124122760f0889ca36b28b41b78a40a3670dbc52151b18962295a8d7d1af2362162c67051b199d646be2c3858919c511e62198478a35b0dac1368f16907320e42eb48b181fa22c28d5c1e9042146a622284a4a34f068c85d51a58a2e00d21edc3b907b53c860f78f20a347151411c5045a08a0e5a8d0c5910a320fac2bd519f85b2166416f519d81b6073c0eb82d905be466e26081e4a333097414151978be617e40f99195854608d28c9c3b7081e010c82887bb0cfe04747c183d091fb14dc47e515d816e02d42cb915ca323131c0bf518f8986119a8c6c59b1dc144267d586d52211462e18890c8a313178c3225187832611bc09251858752429c1cb518383961f428c0c6450bc60b728bfc06d03c219728aad1550cf5231602288c4a2fb17e4233517b8f56188a0d9c1b30e2545e63d58628a2ef11bc423517583c21ee28b9c0b5014a0b7a6f9c61d1be545c6258913883cb166432241e383ca078c332516f8c4645b633287a28e2b1c547c18f110e260024092516b8ea216da8b4c5010b1214928b0c0b3014a075a8abce3f026e39c2880c6970245380e09a8e02a1a70fb42bd46898d120f6a831c0b7004e11d2761c3bd07b537e60c59100926f12dc32244758b2e16341fa40c5818a24f423a88b691ff434c03148b78c5602d4052805b0ab615543f087d70ffe0b7c76182bd1d1922ae25984ee90cb004c002906288eb0d2c23a4831807a018c1e5870b0ce111d606280b7016a02cc02d855b0aaa1ffc3fb87e308ea3a742738f1d0ff6173c4324475818a24f476140c5927a0312063c0591bf1031624080c708ea03123e3c3c70cb9031606285590c56156c2aa915722c222dc8af8429084e20c449b88ab0f8e22bc10d821700b2013c6bd8db7023a04641e383c51ecd22ae02c811f1af520c602c900f1af511d606280c70ab218ac02780cf0ab615548ab9161086622dc8af84b3115600f423a87c51062214c42b80651e4e0f14110866f0e7a19643988103218111d645b8433126e090411f858b11fe22bc30790eb0ec21d8c39d878b08ea14dc2eb48ff816a029402c811f043a38cc70f882111fe0b7413d8eee916f22dc42d5161a2c2210a455c4330966115c39a872f0ece1cec79388af106222ac11f90eaa2cf046c08b8f669cd719bc38783d0818f18ac02d8d9d1cd602dc05984e7090e016c31580c500b2389c06780b3014a016c8078137026a01747318e0703a205940b78e571bd601ec073818b018e05228b2c59d0c89458e8a287d6a0bb3efc33782230d0d24f630c83471c8522de45b821d12793a3e1db905c9d03016c6d08e8104863a3a49bc8ab043a24da8b0c911043a226a8afc8a7125e08744274ec38fae3b0c3ed515d8b22173a8adc4c31f81455e48f889f043a211a6fcc69b1bf235cc02c8e01826635ea6fcc0591b1e1a6e34d8137027237e234dce01026a3852094c22b0d3604a273cc4650c89364e09b8e789aeb01646c28d93026635d28a2c84f036a20ea892cdbf1c8e04d47074e6b8166029402d80591b4e38bc09b8e9d1cd60d2c0eb40c58c560312761c21d0fed3ab61b88f3c9d4f09b416c4e59897619126f9c05b00b20e3417a8342818b02dc05a80b3014a016c02c804f0ab63ab475f8ec51c8a3b0474d8dbd1276139c8078241047e00f47578e8505ba09e4136827b1be63a9c3228069052a12ec24a849703a23b0c72c8e77082a0312833c0591c8236e409b8e72a01f1f5c423811f10613e2e02d8d9d1d1a090c73e4e83848208fc7414ead9b7a016c74d80b5016602940eb82df1b763abc12087d69ceb167410690b1060d390e02d805905da0cfa6ddc0591c8a36f409b8e7699bf36e44a0c2411d5524fe39d87549277016c02c83850671249e33a871507a2001c0314923851e))) (q (q (ReplayFast.packedGroup 6 0x113a649c2ef02da3bbc2cb84c724ae18540aa877b237249141b5928906e20e44012910d21b604040888431010205ec0d58b970966116439c87050d4e324c1d18ac11e730af45e44c9399262f9479c89a6a0b7141430885a51347087429d48519e7a108c8f3477b89c60f94253456982da0bbc82d8569095e12cc31f82ef251a05b426392570c2a2144922836b251200948868111171e131c1779289022204048dc839106d64ae47778b9306e2140495d824d0b0a131c91084a70b460ff42b3817b0ef61e040d586a30e0a0e844d1505b82aa32260a6874897b748b423b45698ad205340aa82ef02da1d2630a87488ad315a495c82ef251a05b477784c724ae185442891b9248a0dac9448391004a4434080811125622e4c1b892bb0a02165c2c284c72442129c2d183d907fa15940bd877b0f022e640d586a30e0a2f6c4d1c9a319112f6e95083a293472f6c79c89a28e93416c3a492212567107c27345698ad20554177816d0c2a4acc910905b0e93108445483f8892312443a48564a56f00cc22752b382da0bbc2b48155029a139c20f905b898e10040b592b68ad34ae4177928d02da3bbc2c284c70c2a46e4922836b25120e44012824d221a040421892b32576488425385a307b2416c2b452bb898e138c24d80bf0102100295cc38f1e7a0ab448052b388a24aca95acf3302aa05341c182ef0696240495781e9060d2f0e27f8bc2a43f184c7764fada43e2e1a0b6c8510ab605b239fc43b099a1cfc7d652078c06481a0b6c2ef0b42191495a816d256f18ac18452b58b42191425d84c525670bbc30a92b1a48a3c5c1b58033221a3c0c18652638066498a49fc4cb08ed214649f815510a20bbc78b8f0f0c56121249fcfbd127d21f6300887ca0f3182c83c52af870624049488264a553132c910493f927e2e02948c0bd055a438249fcb7f10a224fc5bd525b857a46fa49fc93f10a2476c17784350c521e94398874508b2040494881431f5a2df249fc93f170147ee21184e6a1c3139c32a493f96fe214449f925b1e66050c9548cbb136e2fec21a8cc723f6133439f4ead8c3619424bbc5a31d5924fe49f885116f524fe4bb8b8b24ae10d45b38b3d16fa06d42668f27127e22aa2edd0e10bb54ab60808626a557107c1fb52a985de0d2c18383091e2e14bc0b68644a54f0d1c7a252a58e86123a951c10f041e0c323c9c75d0f254a8615e8ab4a53f10ec2668f26a53b184421a9068a4af0e3492b4f3387063cca94dc41f07e94a660f49270a52b196438483caa3b7476c94a525ba4aa05340a8925aa5234a4478b92450a62007432192968f0710d43c1529782f205f406b808ea4b74314790861d24b54a5665884af195d433e28590ce99ff18bc3168cfea52745b479a52918bf614449225263805e113c931528f85fa0d92946c07300564912941c12b0671214626288511f7a4a0a92cc6150706499479e842309ce02b492c526d883e10849104851898a0bbc088830908ce1114936885106994a2e28285a50acd49b62fa838324da4992941c2ef02220c24233904b061a0d2c2238449041e3bcc052916125054a269398367033605e2943c36507664a1615080d905b94a0e047817e86d30d9c1b4807505f94a06039807506d149fe17e803524fb05449225247a4aa054492a9247029a04aa93dc0ab09cd0bf617d82fd0069412e039904aa4f314440fc4bdd8c1a182c5ee527783ae05ea799c36906ce01d42fb8f32a41f483c932527587060ec2939c17902fa035c0eb51fb9f5a331a428c2f5071a187492a8365029a47ec132910d10a248328fdc38d05ea0d9405e82ad09ce47ea938c2a104c949660d192589e670e0c799836924df0ab4328524785ea0e3430e9247068549b62fe85f506ce068c935c4e708461942934c0bd09cd214622485fd0bea0e3492a836503463c84428526786ca3cac2ff52658706194a931c2fb0a2217fa930cb870b0e2e2292fcbcb0b0e2f3292ec1c70765496e1bf82f510a1496605c81a91e65495e30c82f506ca0d9c790814d02a2214292ac2f5071a0d9a929c2f5071a0d9239fc7470e7e3c9a916c73f0e8d47a68f4922ca4a32f242c58bbca49f12bc544524d8c3e492e28b85fea4932a5c2578a8ca48f3c841b2524586d60d9c1558264a487165c80c52419d3609046de523f948a12bc5234bff896e1114026846697fb2ff42578bfea47b2e3c2578b90a47710ec5c650858b32421291cca67095e29a2873c58921ce1fe28a3c7f9228e1da291bc4c102ba0daa91ac435246710cc68c52318962332a917c4b109662a0a8edc4b1096633228ebc0d70115427632191d7213a10848ed522d87064742775c15707223bac252522b8966287a37cc6f90f4548a63b98538a44f13fc3048ee6a44b12842ff52238e721a9c09d52218c2a193a048c04b0121475625d91d491530efc454521f8b122e0a90ec43108b1296652984b314b1486e15a8282a43308f41cf52178b12335290ac58919c9484e21085e4a42311340ac84a4a41f17dc78a520d871a187432951d1a3a2194a905c4350866344a904c43523f9481e31685010b123c2e78585248c2f185c2a64f1b9e3613ba312c60b0c494816150826aa407162c43e5201804e48027d9cfb30c4541d62c49074a40302dc1fc51ff87820fe28fdc38d23f547f631685050c1245ba8fdc61d0cad) (ReplayFast.packedGroup 6 0x12d4982479d97ae22d426584b10866120c61986310c024c3c98b84590202289426081790c8a050c2c2879ca62f120c3358c32916b4c3c98984fa916722d44598a25250e2d2a98ac6150c9e0acc8f345cd8c36173432845db8bb6188a989c4bf17ed4c460e69308a61f13e45a586450b3e2fda7d1c5c11f450f961f284a2a61b0ebc985c2a721e94c261c48387017d4c1e0e683b2a60b136c27d530399da161c677530185120a1c165826aa5ff15f4774854ca5c74b8c16e527780e601c493b52fd80e601dc25452fb89163b0a6b9c373073d31f66b98c7c9af304e40998d78a5f31aac338454b8a9617fa97bc1cb20bd4bd6222844902c54bce0cb8162a5e30be40b14369806a05441b452ef850e0a24166826a9d07083c74152eb82fe05ec08592ea9c030bb48684d73896231e234dc69b1b1e38046b952ed888e119a975c073006949de05180ad24ed4ba60d4836696df2da42598b6ea5cf12cc63c52e5814602bc16c526f82a649ba96fc0bd25bd4b8e15082a70af94b8615082628d8b02e436252df81560b6296ec2ef0611340e0d08162960f2c1c10e8d02a5b70b4c1444ec9882e3b2296cc2ab04d54b5e2b08252a5ab0efc1f94ecb867e3b2c19d52c3855e08d26fcc46f1bf148ce0b1817887ff0fa41ff4d01897611340a98d01253612a2680c4bb255e12941fa81531e1933e667c92331a013a0e77992c91d050bde30f82f70bfd3a0e08583089b2f4b0c6cb8e831cf94b4e19f92d181f217fa904c2e50c024822967c10b00694b2617882f300690bde17b92cea3fb18048fe52c3a5924b0a967c2f900694b361588234a5970c3c18682ed06994b26121823d1b3907261b9836f03914b1e088830ea5873a347418daea57f10cc62c52bb8c324aea95ec0f101e617fa95dc2f906754ac62639058a55f12ec2514ebf8c563afa946c1e10d314a1e0e180bf00fe2172937c44d0949491e15382dea3b30834298512ba13e4764775c44b07e91e7621a84b10f39159612685648ad70554254456587b215aa23fc5010ac90b3e167816d09820bbc088830d08fe072c0bf804b2586084268bc38306c911fe16782ef02220c240b6847f258d0b3e17782ce892310d42198d16859f12441678eea9e7710cc58942cf82da44dc0e5814d07060d941d982cf04ca473c0128f3a9dd73bac248816d098219142d0816d039613041c1836507660a8416e928704ca02ac01983f9080142362588bee89230bbc84684911dd605b4923901322562e1c26086450b0a404c93784b1086a2cf495d8ed8a4df404c5bf512ba0262dea846d0db09223bac937928d211a12c45d6508da51a49bc923862102da2eb45a584350c1a41dc31187470f4a1cc422c8101061a3c5c0a1912b21194a36923926f251a12c43108b430c1a43a40fd92a5869a0c1a946d24724de4a345a18435257a4a863058b40a51b183495e927f886a10cc5ce526fa4de2e5a901c603240549be923816d0a022e3c59f860d1db225e477387a30f5a07ec39d86a5061a040459f8749171a047c23b926f02751246177849092ef136c84f479da54a1e7243cc4b10866184c08f897708ee050c39e81790e6221e291dc4c10c8946461a583b0a2431c74392509d99a612c465d449189224abc84e84b1173542767758bb09eb73d6c875414d872205341b3508d8fca05949504f3389be1952248c491255e2e2a3bfc4c1211a193a3a4c43524751246964816d0982404c24881cb1e660e0c1d883b302860d941a582a105ba4a1c67c88812322132c080848f0e8e1ccc22c8b9a89231d2430a8cf9111a44840a681430c3618540b68eef0b0a404c9468b9b17962f345e385010b4a12441ec909d071e0d9412682ad0ace195495f877ea4df06ac92cc4cb0fc933e621a843b19f1448630a816d09823c5c1b3836b061a192c12681010fca05bc5cd8bcb086a49623a4d2af111a05b494687491dd64ac49379121071e491c96585ff029a4b3493f81ed061a05943f284df23fe4272966c3c121394b2e08792a0a5933bac5d892af890605b2937c14d0bea113c01383bf213a0e3c9378364a13b1304200816701021f9426f80be9dd705b494684c102aa136c1b392451dd64764322838f004a4274796877b017d05b6177816c983312c460c51a58a2a4692926d24d00694a260aa8366a2f345e4292416da51204441868f17029a0554957816ca58f491c1a652c58b1243a20b6d24702220c240b6834ca55f4abc961c38303d20d927d3cfa708554b060fd8ee4a2f31d9c8bc52bf8e9644aa772cee50c5144261469108a243499c3284ee59dca448295ec62325771e947d0c7630e6244847d08458a5430d3418449778c2625da944c16d090949f61a68f0ea4b3116439a84010eee0f6483a4977823e25da5edc43b12ef2f6c24748398b120af441c91208ed71dac3b187050f160e7c4bb85d682db4a8492c816c8e9300bc93e4569a3ce2144273416d82da15a45c04085810a46422b4d2a10ad2053417787488ad315a426282ef02224a222b4c615254215a295ac76521d54a860aa82ef1e2e18ac7875257828605e2928c4ff0f2d3e860808fa0a45b0af42eb50dba4a2161c2c48bbe992704048604c89896648f22b3c5010acd05b695a816c8ad30bbc958416d8ad205b41778c931912324c177816d098e1854922836b251200bc019910d0222)) (q (ReplayFast.packedGroup 6 0x98a989c1ef261f151411a52b1a21a3c9236ec6dd05853d8e1488f62a55315042ff48cb91961912937c24300c148e61de841507a50d6e172835a9d6f068c0ad4d79834e04ba6b8ceb71af235c2917c9b72427331c08f8bfaa3f301b41468f509d733a5c1898eb8a3e7287c4f7821d152147b60f782a904654766939819902f1472636882ed068a013418451bfa0e20f4c8dec00d00261ee275ac58f1d6946a620e85b8a327014c02a831aa2ff0fb48355167896a136c252515f856208e2857c4cd215d445e206842ca20b107c1f945bda42616f42bd509787e2128a83dc3451e89225e44b902b868a40da418c5010ece1ddc4188524a00b0a3c8de4ffd9dc207427e5c19702b53d3e0288fca9e6f4b747924ef9882a0ef41e841f784ce098c0fb857a9d9f064c7fe4eb7827204dc6fb4eb58a1a15f2759c5bb0af93ac625b91a89d0315544964e1b819a0192702c4cb09dd213e11f884e9bfb0ea43294d7580b235d470d8e05026e37f270dc1350272386a736cf59045538ee16f8d969c6b17dc2fa815520f6427a6d8c0e1087a11da6c9c2230a7524d67238d931b7d24be2bb83f4919f18c431688ce925b02dc05a85930b32173a074c0e901c2116248dc0b7016a15b42e748e585ca0c5a0dcc0cb037123262598f1a914f088c11087bc90ff367429b8db8909f00ec88290048b570b8c33242bf909e0afc2d5855b12691f3688b86228b5716ac49786090c420afc48d88e50c461eac3d186cb0dca21fc15a85e10f9a229c8af8ecf126207ec93e88c88f9b182431187af0e0a1f3243fc2bf10fe24b42cc85e49b5711bc335493185ca0dcc18b492d857e155c496887f0b5624bc30486230f4a168c2cc89330b7624c248dc2bf1236168c43f82d30b3216ac4978557125a18242dd8931212e24ce2c487630ef2430c418c8310acd246e43f9085057d20c60fd824d05051fb625d808c8f9b37cc45c88c906e247b22f7c5ff08c20c322d5c553057d125630f8e42857f20c449685ab092a168c49985430aaa24d415f88a71c860d148b388e4857f24cc2d58555126a20c4496858b092a168c30686230f4a1eac3b186690bae1fb415f891b0a070ad40fd823d1d010afe49984950b46162c30686230f5619a42ea85d7057e16ac29987cd081e140c293c3b71df20f4a281c2b9057e183431187a30dca1e943b1858b0a4e148c0fe81ff047a17bc28187bd0635246e8b485c5126120c62a885ab8b5624d44188559125920c649785ab126a24cc24a80b7016a24f4453861122be031426591e706e2173c2d180a509fe14ec3b787750ec619b4875831703f621fc17182e5060e23241a582df233116ae499892f092a02dc05a85cf0b46182431187ab0cd216ac47282bd0bae16142c5887f125a14348ec45ab892a24bc30486230f561dcc2d1893b22be14ec3d186e5114e17bc18d87ed114e047c48d44959c6a16ac49980b701661884418892f0c12188c3d587a30ee61b948e488a722be36ac2d28931092a0c5c17182e511920e0c78a90e10caa127c851855c892b24cc2d28931016e02cc1b8865121c219542f9887f0b26191424a857a9b5747248af88a7125e02dc059853b0aba17bc282831712620dc4851858f21c2195424a8644910b164c44248319266016c2a8892d0b1618042d587cd009e47d430d91c909fa17ec28988a70ca224c43068371070618b43118ee721ce23248f887a50f561e8c0fd81ff05ca19a43728307062e1e5c88e83a9074e08f410c823f1b560eec0748d8d237e175c8bf818501a640aa2d5c05b0b5647e449689330aaa24d48f99193114d16ae49988e5014a02d416f87cd125e20c46d889350aba182428f86230f561ebc33487050b5520c64188e35926a36c695480c4906324bc49980a5016a0b7c02d88e5057a3a442d289311266239449786090c461ebc38287ab0cd21b2c05280b505be0af43e6922f125a14342c785ab1e6e09122d5c2bd00b2013c10d88311b6238d475b91610b563ad47368eb1019e061409b803d1e9d20c602c85370bae176471d8db30c7a033c1d28eb3026e0edc418522f8c42147c2ae51f39266029405a82df0a3e18848f989310aba016c28991f4a3e71834188858b0c42016c87481fb069a365a8c9c05b00b2187c8c9854d0bf60d0c1b886290f5e37cc8e487051192239415e91ed86de0e7a8c9c5a322ce239449dc3451275459e2c58629057a438a764c4cb1d9143b604492b088ff162423f456b897615aa3bdc4b90ef5159e2c48566a0ef48bc91c505d8aee47ca3fcc5890ff13dde2cd8530880f16442034c1d897649ba609c0ed23c12f9601990ec924f014c8c948b380aa41723dec05322cd1e7614f87bc8f230bec1b2471580a63dda201c0530e291006201864308011e1601e80628cd704dc4938f110f220044001878485970b4416580be89274c3c45a879d09262f5c1b78a2517ca2d2c26087e50c8a138426f885d116609f41c383b289271e7431f930f116a30742418c33144a13043f284cb1826182c21d8493180a41dc3a3848f028619aa249d30f116a307451287e5182610ec26084cb090630cc32291ed0e8e124c0a19305822205e23ced3130f3a2892335c179020219ac22c479d8f3a19145fb8fbd2609124e24983d917ee3c7c982c59f059e30a23cec79d08fa30123ced30f116a30743ce8c12916b) (ReplayFast.packedGroup 6 0x4e569ed81371b8a3764065818100a206946ea829f033e371c03587131f064f749ca83d2a7bf12f423353dd8a6e37629ecc19927b237129edc41b1bb11e763ce8dd0a7b304dc6e4819b033a45229ebc46f07a94f56188939d81724e7411944039ada032c05c8403062208e429985451bb2378420d900b9d1e375a201cd6d019637549e88dcb048637447bf8de1080637627bfc0bb014e02e42f085452046173c889900a8807060414f841b080611bc6ef81a31b8e435c03587148807100c7bf806d27a700346e783d70a66444a9e8cd6d0196375405c81e7239a441c6ec861f0a8a378414f841b0d16371c0d18656a79f47b40368dcea79b09b416e468b81ce01ac0c080b90d154f16188823287173d241c590f0877f033c7a7412183de373c03681e71b9637149e282af08de377c0d481db0a664f2c9e683bf1bb604846ee43bf815607bc0f885170066492c24d85e9077d4f366e58dc508de377c0ed802b004a02fc20f8ddd1bb635b4090c3bd00ae00ec7e886670e22048432e53cba77637629e2c1ef1b9e079c6e5802b004a0a646f093b71e0a377c2378dd8a76f0a349db8dd08f2347b46e74337883e377a199d197081e0a8c0678333279600ec9e2433380ae19bc339870f07a614cc88982350472373c01781f106660cdc2ff8dd5275e06040ca818d1bbe371c24e879102c54f2e067840f00ae0a8c9c989051b8e01ac9e385330a8a0f4c6f08f8327920ccc6ea829f031a1c4a9e4c233005e04b29e3c2a3221e08e49d58dcaa78b372c6e983291e914f0e20683b907b94506004812281ab14cc6ee82a91b9e01b41518dd105623784029828b01aa104c2e99140801f0644029831302521c4c7c68f91001e08aa094c009001604a29e0c2af270a3732636c5d318d94efe6e293bd866637529ddc46f277319346ef52d181ee4b429dbcddd275a376406d8dc91ada04dc0c2806d00a23774060866b08de40746ef866f0ce61a1c9d7829922523752937c137273d3e06146926f1f023eaa9dac46f273d3bde2088ef6a767157c13553b1830e0a4434353af80da0a5c38953ad881e37629d5c23f2753374c1948dcca74f03d47dc53a58ba644a29d0c9051b8d4c4e145828d051e0a4c6e78dcd262637829bec193031e4df46e251a39ba2090c06a82930ba60b1238dc71b1bc108b611681f103de079c140828706ca468c06d83ab233d468e6ee81ef005e37246e7822f069e076c20780d32346378414c93a0a34707bc0f38281045e468a9d1c3a71ba54e8602b806d1f563e1c7da8185273f04c46e2539d83ce07c4186539b9df6374a9ccc19b23394e5e1d68dd2a72b0edc6eb5393819e01928dbc2ad084215dc8db83f507ee00cc24c81e504c91b5e1948dd284a70a6412986d70b654e4615082d90bfa4e3e136830ca71b0c946e9517580da45d29c5c3112713373c8648dc6a70f09046b653859ada4e0e06a829d0482248238dc40f27061c6c39187b6a7070a4c2e9840f0b6d4e068898dcea6ff0604097537da196371a894c64d1bc1150e2a1912880ff01fc0bf537b8b2e1c829bac62d26e94de602681149f1f032c7c753758c5e18c46315157a2ae36da820c4df208127be188879e9273444c88782869053055c8dc481b80220f4240cce9b1cc63a747138e971b3a10446d5481386d606841b24811928a27bc0da89e48ddb03ec0ad44058b361012010ced90dda3b4a00cc02100e200b400c802b095a204c9758819095e2042409c07100e644cc9ba8177102612cc408c8111052206a235c58508d624e2202c4c3080923ee3178631118d23e647d84af11f14056038807520294dde1a2838506794dd6899802100e200b401480190056045425d92eaa6e701c403a8fc491ab01dc03a88d49cdf39bc09b8e3ca6e33f5418f4d999b3215846d44fd580ea01cc7ea536f8bee0c1a8bec4c322fa3dda925c61b24954db63158e14a0d728cc2598a2c9d6f00c4225906b1d6e128a9b5ca7309662a5a9b4ca31096228b29b3ca31095e28ca9b2c07500ee40228ccc25d23324d8e14380d90119081e28882071eed493e9278a92a6c318b42c3913ca6bf3c3c96e804d04c14d762c585d6a6b7033c7475359893e3c029abc3150eeb19b43ba4443a10a05b21a9c353091d00562218014a6ab1c3c3845353819e1e129a8c61f06854d3e2c985130af9098612e82610421268e30889a290a30d2c428530d833a065c9074851870621448f3930d1e79499e1b18edb24cd4c369869274a69b17142be521b86de0dcc769839f049a486a9a5c2bd26930dcc9a3c63106de3bd29a0c2b510610efe1df849b07f14b4e19d833f034a4b4c09549ada682255477789aca68b0e0c1d7534383f63c3a8d3d06b234e128a9a0c9ad0b3e25f299fc33102610cbe2ff854d03e60cba99ec25b06d50cbe157832f04654cee1788306a6730dbc6b9530b88464c2a99bc423083e4182974c1a325d1239610e88e4a66b014402980571afd06f627581bca6670144066828d014149be93782430db94cc625a84c102b94cbe13882da86b30b941ac5225a44a0daa996c0ef01e61292995c4c508cd4ca61f483c29243106c490532781860192992c18701a61a42991c5cf0846194a990c2ad04d54c7e308821d12614c769848652a2a7454c05f526f807649ba36fc6b90dbd4c6e0738124a633039c0a45317a21a)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c2a483e087bf0cb46d5854b01ea371c04d8dcd00aa03dc07c86ad06e2037c01786d707be410c6e746d780aa157c32385ff0aea1b5a6d5c32d0a9603d46e3806b012a063404d8dcd00aa00c407b80f90d5a1a4435486b30d5e0dc406f802f1bbe36ac6ed848b115a0d5c6e783df2353157c1f083bd1bb136ae6e38dab1fb70fe41fa84b9094936ae02a855f0aee1b5e9468dce8d67152c07a8dc7031a026c6e6805500d6025405086ada75a377232fc5730c8e17fa196c32d0a97067c6ee45498abe0f7c6e7432d9bc203d46e3806b012a063404d8dcd00aa4f6c34787511eb20cb46ef93dd06e2026c6e680f701ea025401781252352157c1ef8dcf20722272196d3db1bb2374c6bc809b1b9a14dc02a80f51b8e01ac04a818d0d1e3d641b880f901ee006c0178311065a227411584410bfe373c0ee9387122a372c6e8850d04c243c21efc36704d5026e36b809a85f30f841a793b2824f00bc11a409b805e08ca04ac095051600bc11980950136378414f812681370254145802f261d02662a4854a812b025414580df0062006c0118029005e04946e6829d05360a3c14a8de11baa37446e7809921ee37246b6809b069e0bf41b08dc705f209948d68fdb1b9619342e78ddf0a8603e42268dc507f204dc6ed8fbf25f222b217ccdcd0536375414e8de12772373414a8dcf053a37842bb8ddb0abe0a6c6ea809b06c2371c1a7809f01be122c45686b30d520f7a04dcdcd051e37440928029051602646b6829b1baa008c87b8dc9017e377414a8dcf053a378404f8095005e09ac79282d1072e0be432693251bbe03e46e28dab1bb102666e6829d1bc210846ed8dd9077a108c6ef82951b9e0a3c6e8829b1baa026c04c828b01be00bc2e3826504d609b41a783611b96371c0ee88ad0d5a197c01d8d6ca64b19242ba85fea5af48841a64ef783123bda8cec5611b9d45061538fa3017e0b7c21187dea1af06443398053033e4ebc6e7866f00121a1c14d8dcd0a8a444a80bc19100a6067c09b900b0cde19cc3878697024600446ec840f0f0e4ebc2999380a017067c7f6c7851bad3dfe0c88007000600ec0918dcb0d3e443c38c85330f0e3762766c413053e1c4a70dc0551b9e01b43378687155f37544f7c1911b8a06349d04965824a04aa3cec41b0a6e0f4a379c2411c350cce1db840f00ae067c74783d3026e1c646e98dc5066635e44828dcd064e371c14e8dd500d64c92330c661032a06246ea8dc927460a94092919c8cc3067c20d8057053201b405086870d223c4433787190de6198429b8dcd221e47146e58311007601949e38dc508de206c767466180da0a6420d86f300ae067c3478f590d221c64092866127ae37149e38dcd13de04ba379c057033e1a3c7ac86910e320494299878727ae004c6e2812f062208ac9d4437f85460b7416f840f083e0d246ed8fd10e2e1d441bf8dcf053215842dc437f8546107c6ed8fd10e223e1c37987190cf2067c13691ed03de09c46e59337260200ec1bf80651baa4eac14f8dc50322199a379d113046a373c0ed869985324b5a1a4c5330d32373415191c505be0b7449c859d0aba0d246e946999ada14cc207819f00ae049429b8de108460a9c2e7864d0abe37543458fdd017e373c03981e10d32371a345c29b00b237140c883131ba63edc8b98dc9073204dc1bd86f30dea3df48a080a0880719346ea4125824a37620cfc0cf1ad904966ee81251b9a01540c0840f080637140d2819f034e06646ea8dc71bbe372414d806b09d6034c76644039bba103c0928dcd0302100c6e480d30d1611bc6ef81a9034637546e390d705360c4c03587150d3b04dc6b6468b9bba100c6e4840f01a610763358d6c8807377420781251b9a065c0ce819b1ada371c6ef8dd5019e11bc3d0438ba21a09aa0f8c0cd1ad9049609286d72739049e9c68dd4824b049c6f08dc51ada4e54092838a824f4f2409381251b89049e0f381ef1b9e07c40938dc9032e066c6e3836d1baa0d5c7bf8281155d0e2e6e4819b1baa06746ef81971b8e02e41c5823504664f2429983111bc23db420e829f0d3a1a2c3618751019a1e721c5cdc9033637540cb8dc7024e07c40f78dcf06da0d5c4b241259ada049c0658137071637849e481e71b9600ec030866f0cee1a5c37081251fda3752092c18103424f2c86b8124871735b409b80cb03024f6c9ea84030002000c01d87151b960a4c14c93d11ba20e2c6e74403826e049c9ea80cb0302100c03080091ebd100e9ca8051024e060406593d51dbe3dcc6e3829f03423752093c1271ada100c6e280b9272a37846e993d906524732201c0b908060c446b68127272a04dc6f08dc927b2065c0ce910721ae377c2998dd91d9e11bc20c869f0e320f52201c0b90466079c0938d6d272a4f646f04127830202e46b68127220e444c11c8dcb27b2373c18893ab1bc201b414c8dc51ba60c942018ddd1b924eb4067819721ae1c52093cd6d0a6615146f08dd90836049c6e281991b92032c80541278a8a37846ec841b202e049c6ef81a9033a4f8280bcd6d014e02e411991ed03ce372c1218dd1202e35b46e982431ba20eb41d393e188063722093cdd908de14cc0c08311024e1a7c38c93d6a79302e49874fed9fda4f229eccdcb04864f267bf8dd0a72b4e549ec8dc8a72b02e409b8dc51ba64e546e683292791) (ReplayFast.packedGroup 6 0x9560098dc7006200bc036806f1b9e09546ed41478a96026c6e281931bb211bc04a80df0d3a3dea093cd6d03e2026c6e281931bb211bc0098dc7012a00c40178241024e14dc6f0814700da01bc6e78ddb055a0956210857704d605641fc41478136371404a81931ba6376423780df1ef63e3409b8311062637246ea83a90f85049e83891bd07ad004e0a380131bc2049c6e6809b1b8a062c0358dd9012a037c0118029024a0a9c2a58255017e036c6b68dc91bba04dc2078df90e2a1ac46ef42558026378404d8dc5031601ac6ec8053012a102c21084230d22376c6ef871904a9051e0098de1013637140c5806b1bb2014c04a8dd103e20be43488719028e10842118ddb1bbe09561de846f07a1051e6e881f1013637140c5809500d6014c17c86910ea63ed47c381271b9a051c6e983131baa0c441ef80131bc219346ef83e11b9e049c6e681e11bb2026c6e2846f03160254018812509b2135c243848b1bb60fe42af8255069e0e5c1d48dc909d637721f0cdd9013637140098de11ba2051c0938dcd062637543268ddf08de07c40c5809500d6014c17c86910ea600c426c84870916376c2bb83f885f3026c6e281271b9a051c1898dd5002637846ec84192771051e6e883df024e37346ec809b1b8a008c0148125028e102c20780bf063a35b43c48dc8828f37440a38dd503e2004c6f0809b1b8a062c0358dd9012a037c9dd8f8c828f0f7c0f880131bc2049c6e6809b1b8a062c0358dd900a6025401781250d5a3ed434787a10dae051c355871d0d8611bc6e7834f1bbe0be4135855f0aee376c1de83e1090e139c27b837b073a37221efc1f1002637840938dcd013637140c58dd901be00c405e82b3055a37546e7835707be1b5c0a58415090e376c2e483f88027049c6e6809b1b8a062c6ec80950a6e106c00985b71ba207c46d58d6d06261b246ea45b78026049c6e6809b1b8a0a946ea83130a9636aa009c54b1bb2106c0938dcd0a6e026c6e2818b00d6014c04a868f0d223d6438c8dab0b6e37449c388fd1ada004c00283d7023e3dca2dbc09b1b8a049c6e68dab1ba60c4c6ea8dd90836062c04a806b00a61a4438c868f0ea23ed435588ad0a6e037c0188125074e0e5c1a785b70b72052c2e8855f090e35b416f80ab1bba0fe4782cfd11bb536ae6ec841b013637140c5809500d6014c34887190d1e3d640938dcd0a6e08aa456cdd90836049c6e68537013637140c5806b00a60254188854b0a931a3c3488f590e3208ae115801307a5049e0178549024e07c48ca8dd0824f1ab409382a9055e373c36b8dd4824f049c2a4c02f0a920abc36cd38d046515262a5809b1b8a14cc6ea85451bc2014c6ec841b03160254035868f0ea21b5c6e78147069e15248f5414781363714035818b01be025402981468daf026c6e2806b0316037c04a80531ed11b2615282ab1ba2373c0f8824122e91ac618984028d1301940028224882f3e34188823687bf1ac436a81e104a1026e6ec809b082e37841588dcd07be0ab46e782a71ba24e1c7a98311024a04ba220c1d71b910f7e04d84171bc20ac46e6805501ea371c1598dd5055a373c1ab81e1054e37440f883df017a01ac04a80df00621b047c88f870d561c4c12a814b082a157c220441787be026c07a8dc700d6025420b8dd105461a246ec8dcd00aa106c2a58fb48d1303d46e3809b082e37441528dd50542373c1ab82a31b9a07841ef80bd012a037c0188f870d5609540a5855f0ac2110624383f91bb5105e20b8dcd005e03dc07c8dd3065208dc2a392a8882f4e1c9ed81f107be03d46e3806b012a04946ec8537207211021efc09b017a02a407a8dc7004600a40c78183031a377c6e48dd51e0a43dc1578de11ada37446e68dd905934e0c6ee409b9bb20b246f086890052008c09283df017e026c6e68095082d15262af85b8882f0304196c9211ad90b263448029004604941ef80bf01820cb46ea809b1b9a015407a8dc700d603e407b809501be00c401786490c9a17fc6ef818f0a92376c20b90ff0916028434786910db21abc7ac86a9115a0d3c8d4826b1b9e45d47a985330622173c1cb85d107323cc41648dd08d1337640148023024a0f7c05f80c1065a375404d8dcd00aa03d46e3806b012a037c01886891bc214dc9c3841b1ba243dc6b68dc91bba060c6e980a10d1e199c81486af0ea2376c1a7814b090e16e42af83f88d1300c407a80f701f20f7c0148023024a02fc04d8dcd0d5a03041968dd500aa371c03580950c9217fc3268ddf031e1a4435492fb1bb615262b98fda87bf0cb46ea809b1b9a03d407b854b0a920f7c9c38dd11ba60dac81443df9bb2026c6e6854b0a92373c205805501ea371c035809507be378421184211bbe376c0c7848b077a1a221efc1e1081603d46e3809511fa14dc36491750e32063c1ef8ddf077a1ace20f8dda8a930cb46ea85491ba60c9c9bf4549881602ac1968dd50136373402a80f51b8e01ac07b809501421a3c38986910d5e3d643a88f830d520be46f08dd90a6e0f7c00988fd270e37442a4855f0b6617449d182de8a9300bc9c7826487bf102c1e942f98816037c0178423084237646ef8ddb091622b41de82f8865b026c6e6805501ea371c03580f7012a037c0178371031a0cb42a586b30d5e0f7c205842308421a446ec8ddf1bb61aa424588ad077a)) (q (ReplayFast.packedGroup 6 0x49bc6e7901d0ce64eba116cd6d08160a746e983ad074e37246ea81870cce376c20f8ddf0f6245ac3944217a21e3d242a791c88407376405e82032302102c05e8d6d00a2003409286450bc6467c138827b1b9e372c03681df047e37346e98efb074e37240bf8dd50196061c10b82970d1e47147cf86d5045a094412a425384a6377c2b086b2840702c46ec8d6d1bba0c8c81184211bb63f4438c867904064e4a191c40b1bb235b40588ddd033e196c4328de111fa37341918ddb083e377c33088cb1b9d0c8e2058dd9016235b46ee819f10ca196c6f088fd1b9a0f64212918906fd080e01d90211b95049e1918dd4816302c46e68127065a080a19ad26f1b910cb62f09246824f02c46e681270bc2080a093c0b11b9a049c8118203a7ba3782093cdd9016237346ee85330692377c093832d0ab9049e6ee840f033e35b400681250a3e080c6e5826d1bae373c1db806d2746375487e8f83024e0f42196d3a323cd080e11f81dd00764e4c10186bd0ced02c66ee85332226373c09280b11bc20a8c4258dd91ada19846ef83490bc60cb449c92de865b443c81591c481630a8c42580b1238a016c8a0432983e608d2191c3ab1b910be6149871285930cdc6ed425582b6371a11dc40f1f9108ae6ec8dcd051e015c0cf840b001a04949c28de10842108c6ed8ddf00de0ef4115868f0d0e1c4c7ac866f1f060f449da831105f108ae0c9809b1b89084e6f084211bb6108c6ef83bd00de076c02b819f081600340928d5d1abe084c0f381ef1b96373c146822b0d1e1c4c88486d51f0643341e883d30ac64ed4236846908de41a46e28355277908ae9be8193032a4efa114c19f055e0aa41588dd51b9e37840c8806d1d99085e6ee81d59ba6054e1888329064a371480b8dd482531434298412788de03ee0958dc481ab0ac42a2884a813700344b2409585461b62029c5930511004e0c490fe801f0c8c6e9400d806237640098dc701f603f4006840b0836106420a8de11bbe376c24f865f07f100366ee8dd9001e37840068ddf01aa35b404d8dc5012a014c09381290a96095411d8ffe81ab003c6f080d51b9a00346ef80230052054c6e4930b1ada09046e841538a96049c6ec809b083a3712007c54b024e376404d8dc51bba003c20e8dc8801f0754094800d1bbe008c0a98dd1024e026c6e280d51b9a152c04a8dd90a6e003c6ea802921ea0eac06d8d6d083e4b7c16f9103047e376c2e887171b961d44136919d0b6507566ec80d51b9a152c04a832c82a7376406a8dcd059235b2094c12701aa37346ec809b1b8a02542a581291bc214dc0078dd5054a37449e08ddc8253049c06a8dcd0136371404a80df05660ab46ea8dcf03220c4c7f141278a96376404d8dc501aa37340068ddf0026371c0118029024e06140c88dc91baa13dc3268d6d1bc204a46ee93831ba243d41d588cc825313dc05480bd1e020e1c0a981d4824f03546e68dd9024e375409482a505560acc6e88dcf1bc201b40f08537270e248a094c21704aa04a46f042178136371406a8dcd042e374c18881271baa37640068ddf0026371c0298095024a3ed47c38229045608549c38dd1074e43241cb8dcf069e3eaa115c0d51b9a004c6e3809b1b8a014c04a91750f72373c0ee83612192372c87883991ea23742114c5372251085e0938dd5001a377c1149128824f376404d8dc501aa3734029809501be0c4c09382291bc209543898fb50e2a19cc7c8822b079a085c17cc6891ad9085e06a8dcd0136371402980df042e197402e8d6c8457026c6e2809500a61c4c7c88f8301aa37341158dd8845303546e68dd90136371402980950a6e1524094cdd901aa373429b85a3001a377c0098dc7006201b403788231b9e376c20f849f07f215e48fa412781aa37340068ddf0026371c6ec8031017a049c036806f1b9e376c156849f07f237842bc853723ea208a093c1271ba203546e6809b1b8a014c04a87131f2204a46f082ad1b9e4e1c7a941299bb2025429b93870451049e06a8dcd1bb2026c6e28053012a0a9c1508de11b9e14dc0368f57113903560948127013637141578dd503220352093c00d1bbe04a41548dcf056237840368095054637440f8809b1b8a014c1578dd503221a4435482f90d0e1ad434786c3017a037c0178125024e37241ce84170322139c27481bf023e0dea17cc0131b8e3764243849f0f52376a093c1290552373c0368095054637440f8809b1b8a014c1578dd503221a4435482b11bc202f40068ddf0026371c6ec84f7024e3c046ed84870f5108ee0c884028253004c6e380fd0062006c0118029005e08cc11a854105ed049e20f9358801b00bc0938dcd02520abc9e281271b9a04a4157809b1b8a064c6ec846f0026371c07e80fb012a037c0178ecf0d3e1c642a58f8d00da01bc0068dcf1bb60f5c1b0853323d608ec2bc83350bfd051e2998234825337546ec80df013637140948ecf0d3e1c647be81271b9a064c2378053012a152c7c693af27a504a60938dcd0622026c6e28193005e08dc06a8232824f026c6e281290626049c6ea41299bb2051c6f08537013637140c9846f012a037c2a581291f19049e0938dd1028e132c1888dd3074e4b5a0a3c1271ba2026c6e281931bb211bc0098dc7012a037c09282a70a9609547c6814706220c4c6e48dd50756036c1cb8151039d) (ReplayFast.packedGroup 6 0x8947a98dc703b6373c87c82e102d209d4322400b80da01ac0058dcf1b8e462c112419f8012026c6e28d6d033e0e64116867504561ae4128cdc9030a3e3a116c145045108ae1d48dd2833f080c6e881450012026c6e280071ada025c0cf8193030a377c6e4831d1bb24e0c8944229800e03040338d6c833f05140cf8006812f026c6e28007018235b4036806b012e373c6e3918b0d8d080e0a280090136371400380c11ada036c6e481850d8e374c18883a703be01b4035938883bf026c6e2800701b637240c2819f818235b402886870cde019a0a2c0090136371400380c11ada01441208dd11ba6036c1d38dc9026e06140a286870cde3fb20a2c09b1b8a001c06d8dc9030a35b409b806d00d64e2c0cf40098136371400380c11ada01446ea8191028a374406d8dc9026e00246e6831303bd00260a28dd1001237540f8cd6d000e026c6e280db1b9204dc6ee8191018201448f68dcf275e19cc8054145801235b40a282430482080c6e581e71b99051600380c11ada014404d8dc51baa06440a286870cde00240f88dd6842f079c00380a9046507c66b6803d03e105160048dd50136371400380a900da00040058dcf028a372c0f48dd7040607c43378f6b042647346e6421386260892101c007015235b412082331b9907c600380c11ada003409280fb00c20c7419a41458012026c6e28dd51ada090c0a28dcd062620ca0a2d3cf001337540a28dcd1bae07c400480010622026c6e28191000e03046b682031ba2036c6e481371ebe018a101c1f100da373c0048311013637140038d6d04060c746e4839d1f51080e109870f0406444a109c723222615143db8de083e3026c6e28191000e03040548d6d00a21a1c389866f1f0637740f88dd11bae03ec1218dcb220e080e6ec8533047507c60038d6d01b6085a0a2c311013637146ea8191000e03046b68051028a077e0cf86870e2a19bc81a419f800e026c6e280c11ada00240918f111bae19d43c241458622026c6e28dd50322001c0608d6d026e372418e80db1ba209046eb803d01f63d3c337800b1ed60892003c0071bb103ee01e939281ab06146e440b186220034092811b273d001e6ee8007016237341478d6d048207c409293830456103c6f080d51b9e01d415680bf00b2371407d87c5024f014434387131e9e3ffc3378f91000a019c08f822481f706440938dd481ab02c46e68d6d000e09049c18de1045603546ea82b301f6049c6e2903d00e6371c0c793b8824f064c9dc40fb816237340f0806d081e35b4003828f048207c4028800d024a1a1c3898fff0cde3e440338225023e03ea06ac0b11b9a0784036840f1ada001c147824103e20144006812513de1c4c7c88253044902c66ec8dd71ada001c6e981f101620a2c1588de10552373c1578dd501aa372c6ee83b7024e470c1958650824f35b4028800d024a14cc3c3812b1f0608a46e240d580da014401d824303be019433786770d9e1b848668fab001e0b0c1ba85a70d0d02c66ee80071bb202c429985450e3502c66ec8007056a35b409291071b9600ec12193930cee1b848d182350426212a007c28d0589001e6e8800f1bb202c46b681251bba067c20780071bb63f447c1872701aa373c03a8fdd1fae373409382510ba210b2093c0591b8a35b4093866705360cda093c1850322049a06acdd9016235b46ee80071bb63f4438b8f59040603546e68295113a08b4333831126fe371206ac203049a37640588d6d1bba001c6ed8fd10e221c74007812500b6465c151915301aa3f5c2c190c51bc201cc14c85610f52371c333814511a1080e0038ddb1bb23774007812504063734151884b0aa60b7a101c0b11ada3f443888f8703c20cb434c8de0800f37646ee840f1ada067c0078051001a049403b8fd71b9a080c00382511b9e0b7c19682a51bc2375455793af1f221e7c129c31106264e7a128c12522e63f72003c00f024a01dc7eb8dcd1bb2103c0cf80b11ada01440038de1054e02fc01280591b8a08b46e7857704d60e0c3458dd4845b103c6b6819f00a2374c1d38dd5155e0c4c9d78f911139001e2078d6d033e02c4028800d024a0a74191823f1b96374c1d683a71b9237540c3822d1b9e386c9d78f831f220f4c3cf8007062249bc031422d85424f32101c00f024a01dc7eb8dcd1bba37640588d6d0bc2378414e8323047e372c6e9820305a63cc41d38025002e01646ea82111b8a0c4c2a78345115d080e2f08de11bba178c3228d6d053a0c8c11f8dcb02a6373c3308ddf016204946eb84f3066611020a9c2a11d4d003e6ec80b11ada02f420582030c86054c116832d05be37846ee85d104a637348cb893904a2151c12a8ddb083e377c3308dcf2722003c2ff42559ada067c7e88f830e4e10b2129c40b1ada0a74191823f1b9609b46e7866103c2094a116c153081602c46b6822d1b9a4e5c6e480cb1bba0b246f08423084209546ef8ddb1f0601bc87e8337a7463752164cd6d053a0c8c11f8dcb1ba609b41d38dcf155e198433382c8864735b40cf892084ab35b42108f051bb908b60a982d30c8624e42a28de1045a3772128d1ed1e920a1a116c0bd1ada0dfc6ef86611b9e47b49cd821783aa37220a9c0b1017a408c16e8de11ada37740cf85d125be102c028800d024a08b46e682171b96374c1d683a71b9237540a9818723da))) (q (q (ReplayFast.packedGroup 6 0x232e52084b3148d23260da8a32916730ac2c48c30915f22bc4e9858913b122be2c5858713a10a5e14d82971d1522b67388e731b1e397c73b83b7008e0caa367c6cf1525216642c84a2915717dc2fe838a8bd317142f4416182c212a22c1c5130b051ace81786b284270a6c109489d87d23ada440c61d26ed21467ea88508ea701b499945bd8b1a16f228fc02f0ea50b3e28f82ce8e3702e438d4865882a3b0a425c40f201920ce2cf8f4084df09bc94247c38b2e3aea061c0c320751ee601b93268f6f418c48d47a98b1a3aca3d0c59925b51e7e25f88808f2312dc849429982de0a62154c16505511e260168be48c4b181431247858b324bba3bac589228d1d4e00d8d008e370e1c9484715896a48da1ffc4b907fd1b662748c88828f127c0a346d783164c6a156c2ad0aee420a36ac5f5237508e615782388d9f256c0da8a4c8d930aec2d685d68d8f130c77e46c38b32412235ec3730d311ace778816c8d6317f42fa9265093a3c52284c4ff0a124a52356c11f03dd071e0e383b48d57184447246a99f3a3b7234ac4330c1612cc31188c90f4a1e8c3d687310e761d748608f1908ee36c42768045030a04cc083c10701a61a547fa469d836a22aa34cc2e51e7d1a4630290988d1f438c311468b886a44e4247810124ad1a2627f89a28cef18243e6466b86de44f2333c44517fe4002330c7630e62149431d90c08cbf39bc6da465b9cf6392409b8dc08b07171483085830b263ba22f1c61d1d9516e6289851704d516de10692ca880f0fb48d3844d022a012420345b381b6075a2b1c21d0a97047c18d4329867a0cfc15783288a93398c71381371b39151e1a3903689b3118c32241298b1e111c2248ef30251135e2cd901883bf0e140ef449986ea194a236c38306ea4992220c58f0251109631882e50f2d1076207842c882f01fc2fc917e88173cc41d94403830a06ea1f0c4ff0c1e17c21efc0db1ff9014e286807f0b3604a420381e9009609cc02943d78a8a457a1bfc61b09be172c327437587620ebc985865086c327f41b789fa82c3056c0b081a30945007600e802f02290d26157901a866f043c08591a4866b186c32943339f9e194a195d393081e39aa191c04d009605f218ec8e50eea268a17cc2ed1c024932170c599126d0b2684a820d01350b16077815c855303bc0cb815c8533035c134c049011909562c890d284a700cc1318269055a4682128c3ed204d08ce11982511b1a08fc7304251848608f46c542339cba36241208e5a845b16649bd422b805e006c10842298b2609741434227a662191210bc5971dc1077608781dc840716ec32841f18a26007c00e854d046647b405e85e883df18a409d86a50f59077e176902b068a41ec1d783b10676013488841dd8416429a0edc36f1461075603b841f21e5067e7228e0d026a36f20a3c1a32565051617a92f0824b17d42fe833c82434b342be40f1817208d206ac2f3021642a2058c5872515027e2d285d48137167429840978b2609742c0409582262ffc853407f87da40ca030c20b02260c32029c08b01523c74132400d860e0c3c078804902ea02342618114801710440ca86868013034417c400781a640fa001c00d0622025c6e6809b1b8a000c00380091e92372c9db87908013002c004400d8016001c06e80971b9a000c04d8dc5000e01846ea800d1b9e4edc6e581e7012900360308dd5012e3734029809b1b8a35b40058dc9026e001c060800d024a07bc03f8dc71dbe00ec6e58f7104da3cda030c0071bba025c6e68053013637146b6800b1b9204dc001809f013a030414f8f7f1bc2018433790d7220101fe1b090f905c2058c25d807e812f374c04d8dc51ada002c6e48137000e030404b8dcb1f7e19c435d90fa812f000c14d8dd5051e37441d382951b9e0a746f08007015209b40f482db0b760992029c0031ada014c6e6828f053a0a6c14a823f1ba237846ea8dcf1b96374c1d385e104da0b6a029c00b1b92000c04f8d6d00a637541488dd11bba07540f840538006027c029400b8006001c06d93131ba1002606e800680071ab4004800b1b9a000c029d38d0136371400380c1015235b411982391e96372c1218dd101b637746e48dd9024219aa001c00b1b9a002404d8dc5000e02a46b68125000604dc6e98dc9064a3dc48c240038136371400180d5000608a433b86e10cde1c3c04d8dc50326377c0c58dc70012002c6e6809703be3744003831d1bb202c40a28dcf03de0d84170805323d5051600380c1274a003a058c007063a02a40f38dd7028e08ea001c0090016373404b809b1b8a001c0608d6d00a23dcc001803b0e2a372c1888216812f0034092806d00de01ac6e78ddb1b8e07bc1b082e123d6058c2c984990c89002e004809b1b8a35b40ed86750d72374c005839907520942005cd6d024a067c6e581dd000e03040548009028a076c3378f6b044a0c4400586cf040637447c08dcf044e026c6e28097219222cc0c58dc68017026c6e2819f1b9607740a281db0cde3dac1128dd30012001c0608d6d00a204dc0588dc90d0e0ea400541db833e372c6b6803b028a026c6e280070182018409b8dc904560c720cfc145013637140038d6d033e04dc6e4831d03b619bc115c0fb1bad076e0048d6d013637140cf8dd3026e37241d48145000e0304028800d1ed6002c34380b10316) (ReplayFast.packedGroup 6 0x219c400827f07361ccc3e882bf0fd23b743d287450e62130427d84c10996136c3f5873989621a2a399c27f02a602cc05281ab039e1ccc3f48edd0f5e1c1438183a102020dbc96e87dc8e67016c02c837106721f6c1b987dd25ba05948dc47039dba1e943d787310e0a3d0c860439b89d21144433848484ff219c46e870304fe0e6c399832111351cce39984cb0046005c06381150fca1212399c0591db21e8c39d860d126a121448584db023e243421d8476873709fc38180c70202016446e886700b60e6c49a873906721cca39cc70300b20e6c49a827f11ba031c08088670c96390c399c4851b6a136c311862712321e8c4518433023e20b2353c2ef25110e6e01188dd002e1c0c063811510ce4964242427f91ba219c242870310ce237448b827f096222d4495427f91ba1c0c0638023002e045426086450b0a219c46e89170e06031c080892921821ce435387330046005c08a84c111ae0c0c302815300b609fc0bd839b0f9e178c45d47cf82a6219c46e89170e06031c08090c10e721a9c397873b08661f3c02c906700b6152402783110c26047c8648d7b0276379c23b8e31019606b401b807b083245521cdc0c70202016402d85490672197c45d83131aca04ec1cd879491af1c0c4338153016a02cc02c90371e1e22ec1cb88d706e6197a13fc27f11191c0e43388e31252219c46e88e3122e02cc05281cf11c205bc0808703023e0c8445d4703816602940eb84e90356054c02d80591c8235ec713813b1bce1a8435280371c8a1cc4381840f218218fc1d282410681238e05980a5039e23840b2810103ae13040d5815311c61834322862311ce1eb41778f0f06d61a9413a813b023e21da473c60d0c461eb4352813b023e072446148e3816602940e788e102de075c1908895155e2182470c0b3014a075c96e8f45061213dc2fb833291bb02cc05288dd08fa075a46ec153018e11f40888059057e06d470a88dd0642202246ec11f1029236e088914b265522de02c915690cf24f4433483b80b6016441d4893857a047c7194867816e02d405980a50046005c01285550ab2156c16f86151b921204265833324424b7478782ef0b9e04541088a4102d6429241dceb91c951f8608091708643187472141538fc2224c0a9855d107602d405282df0642016c6cb820d10cd224e052883b0fc223ac19080b300b6016449e8893043a120c45b81d70a911f863f0815311de0c842aa855111e6239c2c584951126183477385011ba223b2406c05b1b2d1f860a98321016a029402d81fb1c7620ea0a9c1530aa623aa0a9c1530fc20c8405a80b31e1e40dc18383970bee19420a9c153002e00942ab82110b321f842f24153802e00942ab82110b3207ec47387e1101a182419080a502a6191446d88330986238c46e92c50c4623b43d2857d0e6217ec7cc91708fc31f84449832100b2016c19c86491c851f862dd88ed0a0a168c19080a5002e009441d821d1346155c19685dd1f161dbc473893304210c8619088ef0fc2371415f47e1864223bc3f0880d8ab623ca3f0c62109d20c8447788670b32236c80c848488ab16247d0409f8b0e027a190c4551ba6238419082bf22c21f846e58dcd1ae90c864708dd311e6016c02c834d0c3a0bb41a1880d0c9e13043228867064214cc49648e19ba623846ea84db11c623cc30580b3004613cc27b847d069a23743138df3101a04049194dd59ba602dc05984e711b612e424284451b9a119a6e9c4551b93120c062445588aa23cc41d8dc90ab2239a6e4cdc911d613fc265845511e6238491085a323ce0dc41a388930fc2047c4d1821d26ad372622a855511e511562658dc911d6374447684550b46202a6e8c05b0a07144c2e291f488ab3724475855111ce20ec28088e10b16016c02c860b1dce1a3c121823d0a0611bc6bb432191d6171447685870b46009c011847d0fc223744708edd0866182c3d287ab0f5a1d8c33486a5101a374c44983211ba2113c2a8868f116a239c41d81ab0a0245e48e082431f4211540a04dd38c42373a6e8c5c50b4600946f983212642433c473935d056a236c14288669b9f0c441a64dcd822220326e5c4e9090937262998dc9101a236c8ae8eee8a13141c2844dc98c42132c327861d0699371e02d8059069a0bb49a84dc5842e236a1b1c5ff06c64c5a236c383250211b26dac60b0c1a227a6d8d309093136ae15588aa9b1b03f494b48e586e6239488c8f349b1342cc23f4d6d896a12f42274d5f876e08ec9aa83ca828b127c0a24d5d8bfe126e24d841f25a905160a2836502c5004e27580129a0315849e14c898c0618146864c6d9daa119a618c3b70837015c20d8f849857182c8744bff8bfe2f96226844b00692abe2cf81d88c4b294c5318a5523621892523c0bb07e5290612e8fc48e2b1c5427d492f884224ba4fdc84b20ca41424f7c06b1ec1004e20680d300263f1a376c1a106be1bb24eccf3520fa02c24e8c5f50be61294321857c92cb104c63649398ca24c2c329492383360eac152839705da187419f417782ee05fc25d8d028fbf01b41468712870b21947ef8ef886eb1f7c1c2834506e9246e30e84db0ca523f62c5915091a30dcc818931e8dbf171483046d58a0a268a157c19b06650a8e11a911305460a02092c125055e1b52161c0d105861b7c0df48cd85be0a021adc37306b5)) (q (ReplayFast.packedGroup 6 0x2d405280cd233e003c3f8805b125a164c3fd85a510723a4411f8db2819b01943f480cd057e031426686450fd612e43f140cd8906019613f8005069a0bb400787f11002054c02d80591be618743ee83430c620dbc1b887e90c16188c3d78705073e1f6415a82bd0ffe07942cc84ad227a16243fd803b8b761792007c00f057e09fc05a80b30fd200ec26584cd0fd6019440091e7068e12041cb87d905de008c00b90a90b3a396408a40658fd2054c13f800500b601643108edd069a1ebc1768df30c3a1c143ee834306de0dc41cf82bd0aae1ffa01dc00f018a1f443ec91350b6d003e011801708fa003c08a84c11fe21f8a007c4830b6e1f62002c7d7007611f44218005001e04cc0d58489119e00ec03287a50e6245c445a884c801f00ec23e8843000a211c08c811d023e233c30580e50912054c01d80650f5e1c143d686a50f4a1cc43d188030982003c300804f0866033409a810510ae087c17581e304261b0411287c50cba0f343228201069e02d401282e306aa0c346d6826b0b2643ba175cd551ab213dc2378d5a844b0a6c1be8212843f1224002885702a6233c00780650f461e9439887ad0d4a1ebc3828847023e033408284330232182c300804f07420e8c31a836f051e078c11286c105d61e5c28387c50cb908062838796819b182c066814081cb211c4678489000a00ec23e88570c1204040a980650f5a1a940a087af0e0a1e9439887a3001e047c42180cd8c021c0c8608433053618fc31981e308b608941d2803d1ed619bc37940658c463b74304891e8077054c15f81b5016602940eb8005119e188440191350076380c6c8403b919e200c3109135108e00140598485098a49cc05281d7016e11bc6ba84e7093a119a007c005119e188440181530166029402d800f057e075c0da8d8b026a44d46ff400f80b6001401d813704fe11f40998d6f060a36546d281530362019427488cf019a016c2448803098219146d187b71b52418c6d084e908561c9c3948f830e1a1b843a8800f0476367a007c05b1b42233c30486230f4a45cc3bc8d9f1b360edc02383cb0526174c00790750b69033602d8da108561c9c3928f830e3a48e443286090c4e210a01dc00500ca200c274827f00b60394100821f026a03347348dff060a396c01d8340819b13a402d84f71d4a382c0b780cd1be1087e02d8d8b09ee369a100d177000904268b884d30e9e3e0c80683d1086e116a072c4e900b63a846d08e67026a38240b78def019b00dc1a0406580b6019420784111b423a8c09b84f71ccd019602d8da51d4204dc20c8e6909ee3a92002c05b00b200147158065081e38b2032c05b00b200146bb827f02a603340d881b5027237d41828e1d0076019433c872b085638b2066c8cf019a182431187ad0d4a016c02c80051aee38ac05980a51c2604ec0eb803909d2237471640cd8912215a002c48910ae233c02c86090c461eb435280cd000a35fc6a9813d0a6e361c6c18d7d081e01141db810102a606d415f847d035a06c446786230f4618040528059009e1f144238843065a040c2198d7103c60a3c7b3400582a603340da82bf08fa06b40d881ab04fe233c02c8139000a0424072803b040237ec1828e2284030f3c42340e5857e019433886bb01ca09fc02c8dfb060a3f9c71141098c12188c3d1873b0c4e242c1e784d108f503961e788b51231001615f800501ca0194338867d0d76042487d805900f6378a084c27f10060c1482f40e584fe016401d803700060c146f14005857e11f446781530c12188c3d787050f4a1cc40728001000a00f4084829b051e0e7c31f845d10850426467862104fe013c3898f911b9e0892072c2bf08fa233c30486230f461cec032866f0ce219e43a686bb0e5603947a787c90f96426c21984d508ed039613f88cf02a6182431187af0e0a1eac33480b500b20a6c147821f073e18f43648201085e38941828fa51bed033646786090c461eb435280b3014a016409d813f0072033470b81d709ee13a47278e5108220d02066c0b3014a09fc46786090c461eb4352813f027600e429b85350212235c0eb84f70f461e94300880300b2013c4708e531c9a39546b38419076e3edc71b828f0de60334337870f13de4034708846902ce078c3cb8de901ca01a432c48e18166029446786090c461eb4352813f027600e429a810911ae075c27488dd881e0d0246bc8cf0c42016470c840f090a13a41a041098072040446786230f46180440180b3014a0164228847d03ae358470c932b272610c433886651eba039408448cf90be120c2409163016602940eb827f00b212141a3900f26d9219e1b8861d0685216e40a84cd102d214e3db84a2906f17f4233448984fe02cc0528059106e075c2448347201e1f5c8a2936c8913122442f48378912120c42f4489908e09fc3108dc706e214cc2a9885b0912214c2c5834d0fae054c76e87af0e0a182c6e88df3106e233c1b7913d11220e8415f81ab08fa22d442184b1109920b60d68c308913154442b401589120052413c5871dd91f9630485870b4a1a3a3edc59d24751cce40182bd104d0e6e1b885a31d5909fe13f839b0fce11f439947cf9ba21fea399c0b3014a075c13f839b0fce219c40081530fd23b743d283210dde1f6c39984c5022205e496e81430fba0d6e1b7835a8e6709fc3e8439b84fe) (ReplayFast.packedGroup 6 0xe64266843b1e4e1a5440484c51135016e0bb8153009e041415f8005016e02cc02d8059100222ec08f80e51256139c2668d851c8e38bc120848508ca38e41d68d7482ef013c08484c51029039625b848480cb10cc212404f81ca042446d87d10212039446d806502ee202405281050166042407288db03a222dc83383b7057e36ec207805900b61524228804f043a086411d87111f061c2c1e4800100ba35ec6c7811b036504760d8811c82ef00148158495043e1572032c90301ca39d405a80a505ba019440640e5821205dc07282790c8a166c4074233906e0c32072c109046605dc08280b3014a03940e882798222422c2fe932a81cb157400280b5004a374432282790b3e0994072827f088a463c088880484ff02cc0528023002e48040b18401260a022a13cc0050c8a374430d80b7016602940138023002e16841fa827909ce4994329864f23e2058c1d3853f050217bc046830102f109e630d8005004611142338111060205842a191ca846705dc0848105016e009c01285570aa619140f290b50b2e177423a851d016a00941328017014a023c11985f721162012119c005016e02cc01186510c9e03941d484e7088a17fc0b0830102fd05de0bb821f8aae087a0bbc109020a0c142338065016602dc22284e70bea0c14002834503f6005c01282110aba08cc0bb88010fe236d496287ce846737f40024177816602dc22284e70bea0afc00280231aea499419a900302ee216a112c0b3016e111427385f5057e00140d58d7510b605e493292f4843f005c012821383ca08420d8c05b00b206c411f8e63019620620d8ce5f1d0e13ac742411d9b1e36fc2758dbc823302dc01385930b3e0fd2084c485020b042408e810502130014084834506420426084880910c23bc444a4109823204244008ed90f4a11f40d884cb043e001405b80b50046005c01283a9039613e432983350caa045432285f70b9e24b4186858f042106c63a2873108fa1f9c00281b104261fac25a864509f60ea432983350caa17d44294213800a12c43e884c103961a2a0d8c7450e6213dc27984db0fd612c434587d082330464265847d09ee13cc0d8860d1db21e943d187310e8a1cec26d821312162464258868b1029084e08f8477087610cc48641b1899624a448b882b10f2136c495411988fa001405b80b3014a009c0118017004a473c08a82130c8a203c2c8859f1fe6022c18684010bfa415c7ed4109816a029402d805908fa06c408c81091252047c7138d7b048208fc7198e1f05ba09e455789068233001405a80a50046005c27b84f3018e045485083b50c8a0b7413d859d060e19342fe85f70bf60cbc2ae41099db211f400280b5014a016c02c8109023e389c6bd8241047e38cc70f91cf05ba09e4557880e82131eb435287a50e6213a402c890b044a046413f81091c820c4c119427f8236391c0c4813a8233001402c81010d36072c40a410989d2001402c8023002e04247078119126908ce002906710760eac66f422580b601647138e971b3a3a7408d81350213106408441b1836200148c1821f800a13ec8e78213897e203a0d8c8011db21e9423e87e709ee13cc39880050166008c26d92750fd6058c8b8810102f21f420a9c93b000904660e5811481cb0bbc68b40cd800a02cc01184ab255e49940ad400f89921912002c27f0c560014446827f0c5600144158ef1120d001613f862b019a371c1b881530c521ebc382800f111e0e8c1b78153000a0af413f862b019a0d342a98df311a5003e002815304fe18ac0668dc706e218a43d78705001e005c01281b5057e03942a8855308fa0844444887710e64b2c15e860b086604041cf863f0f9903960a9800f036a0afc05a80a500b2008c00b80e505be11f408c8733022a35c208cc0cd0232144c29f8153001e039405a8005014a0b7c0d681b10a6602dc02c80271de20fd41098101027204cc6b88d7d1afe36046c382b700de30c2109c153001e3bc431481b5057e11f43d2873102a6003c0da82bf035622d447a917111ed04660a9800f036a0afc23e80cd035609fc315834d0c3e0bb401380230bfe22d422740e58aa603360078153019a046407281b5057e04768cd8217101d039613f862b01ca046406681e5120e131c41540e584fe18a43d78705019a18ac1a6815301ca0ad42f091c70745039613f80050c560d3417681530166029402d8059023a073c11981fb01ca219c44740e581ca18f441092271039080625b90aa823b033408c8599209209fc31580cd0232466c2424119800a09fc31580e5019a0d3417680b7016a02cc052805b004e005c01282d90422046411981d7039e13dc27c847d0c8a42d496584750a3a04040b284a71e0617fc303888d10e6189c43d4119819a054c00781b5057e041610b886c81cb155c066c27f0c560d3405a80a505be157406680e511050336002827f0c56157405a80a505be003c0a98059019a0af40828119060a35c408e83a30dfe1e9c79a888c823b09fc3158059069a0bb402d8866823302d405282df04fe18ac2ae80cd020a110413f862b111a054c00282bd0fca221a082c27f0c560d34072c20d0b3a110407240cd816a029416f827f0c560d340668305088222242ce80e5850637cc8f840cd84fe18ac2db888880cb14bc322400f8fb2054c00280650ab61ffc15e85550fee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194a430c7dd029e136c199485f96ee0dbc5b1485b8b363d020b0c4b502c121661b78b5c90af136c0a984b50f1241cc25148558bf2136c42c81528db31b6491e84b11751214e143828301b209a2428ceb52012171c1f948198c3a0e3492991131031213695e8114908f0b2c98341f9864a07e2158c61d0eda194415883428b870e4c2e188b89083210466b4511997212cc66d450f8a1e1442421c0b9014e0b7226ec4dd09f5048688981208a2314441b642f58c3a494c79082f482fb18741ca817c908312cc65a483b8066007c10848399d62107c41bc445096e20c60b080ef095120be26a85fe905712cc57c44d989b217fa253c4450bfd1136225844d07ea3f2c25345b7803e16da410c90523710c9e17683271f7604aa1b6c11306d9207625884b318bd0db6086803485eb0bd41c6920d06861384482812b06da00bc48a481985ea0d9c4828342902f12cc65948158522002a17cc78905f1203e076833e901b03bc08a48098b1220c2402c3c50f8d1296906838d094a4e9c8dc42b78b76163415b82028fdb20d43f686ea9007139c199411d8b76163408e48018b7642123ffc4ff25250ade15b80cc8edb4c8c32845678ec21db42b347fb89960cd23fbd3431dc91fc630d874f0bfd1fb60d49269072d111e23382330892111c10582050069195e30d85c50cad1fae05580bb039d1f6645887d88fd30d2c3e247d98fb2194a3f3c4e10fc7173c32a47dd9a06058c0bec4e10ca5016e02d817c8fb31e4468147518b8e1d423ebc11125b91f461c985cc8df70dcc0da86fb0d311f3e48291d88f97005c1a145bd89c20b5c98386c08a37007418642d785ae146a0aec15d058a08ac853444387064a041d9925d0886070471a86c10ca1110e1c19281076649740e086c10f9243842f985bd0885146e28d86c11e651f261c1926b24c9031626d80c4800b001463647c5800a36c23dbc00517fd1e260028be488db0014236477f800a24e2094c0050251126600284988593001416441d5800a07523a8c00510a91d3e00291a4866f001419b42f9800a0be2205c00508150bde00282f68e9b001484a4733800a4c72381c005251d0b2e00282ca8de7001498446c9800a4c42360c0051f451aa6002930a86d300141b4468b800a4baa30fc0051d0517be002877e8bd7001496445e7800a4a1a17ec00505f916de00287888b6b001487a4573800a43922b4c00520dd070e00281c28a6b0014836451b800a3cc2283c0051de502fe00280be806b001401a44d5800a3b52269c76f134513463bc876e894b0bbc30a838d2171125696e90a704ea494c1a643ed869a4b7212ac4cd0d51094626d91671dd6129a0fbc5970b760fb4128825503ee17cc155820282ff16ec26d815302fe1bdc2fa861d0f5243248b3448d89fe183c7ad44899ff2129a23dc5010849116e208842a879b001430d837f26390eb62cb8f40875707a43d443a78bee17ec17882031e4a1ea21bec2d30b2e00ea1bac26b26420aac3284355803e3c1a1a7c51325fd0cb62c8934c864302040b180ef25ed0bae171830683bf18740ef40898b3e022414342d98cd2162c9a085d6857f07ec2a342b7855607dc10f92b0819b409c06687a8838f001424c83891b620b2c0e342b3800a18741ba427f85ca47f2113c0050c36202c1bf865305662152112c02f256d087e2fa92d5093640b20ecc61b0b8a19420d9d0eb23ee11620d8c00517ca425c01a417f896a136c2fc85f3094615cc0a941778bfe05c6002851a82af112c251415389b6193a059c1dd0165047610186f70bee17cc1b381470af504662e48650819b146488240c7800a2142062d2650bea0e0c19a865523a2483c0ac8157096a128c11391e90b2e46da05bce050ded02d601e80cb11fd02ce00291d5213e096c5f240a58b8a202a02dd2f302fd01662cb81d8809f18bc246402787564e62012c46f13f5008e002810f259d005e968812a800b013c241804f018a132c0a98023000a02cc00b830f060e3c3c24085fd2022009482a81710c8a12942b4922107563a04406882e804b013c0118005018a132c0a9855b057e02d40528059076a0b7401280271b7613ac833936d023a11bc4564027809e031415f87e9099a1faa012c005009e20cc011834b060e17dc2fe80a5004e005c91080cd023224bc32287ed050d008e002804f0696013c49e8023000a013c2aa891f113e18446e484cb23ce48841b883830b46156442388c3123a13fc18e4023804612040274023809e008c00b8177057e031426584cd036202dc0638115004a047c0638101009e05dc06282bf0aaa07ec2ad855900b636ec35084eb027502de15f804f018a13342658555016e02d43f592210ab6173c78e87e2804b013c49e8555016e02d400b8025114648842ad84bb0b9e156489382108363029405981d1009e0afc06284cd0996155405b80b5002e0094910855b0b9e156410891271de212ec47b41778906013a0a9c04f06960012084c3b7079104162f385eb0f990396219869080b71d8c398805b23be249448e90eb123d016e487891321d62442027c04f00b6210425f86450b3e20ba02dc2bf00b6013c24287d7108e3b743d6875d1006044499584c5088a0894857884c80b7217c027c04f00b6042426187e280b7016c0bb8105057e054c02780e5090a131425b881681cb3b743d1873b000a) (ReplayFast.packedGroup 6 0xaf40ed88ab11920e9228dced7115628ea21ec891087a292202ece731ce201746af443d8c420d34448860d0c461e943b1862d0b1245a40fd8f0f087a232c89e836112764b2c28d859f202201241439205051110f6310834d003222445b6860d0c461e943b1916903fe07f43bc90810ff2140421e8621069a1d8c8b481fb1e1e162431686010ebe28fc91f9133088a12e448a92a4887b11440fd8f0f0c1a188c3d186e50f4a18b4300830705c6464c3cb83bb07921c24520843d0cb12db60e988110aba14cc6c78e771ce239cc07d8fe104752d4615e9339132927661b78c48923f0d3446d486986de2b62199c8db0c1a188c3d587730f4a1d8c300850122d207ec5b38b7710d22da45a8888720b610945b9843506662db200cc557003123ae72f82b5047a0a0c8f68e62912318843e1c34d0f0b236c24243df85ca158a02cc4c71205006600c80591412016400c83df03ca12fc52d43df803201645248621069a2ce40e48a3506ab166496e8e7909090b067a591ed1201093e25a81e480b3006402c808d049e085c5c1424f82da23ac4bf82c116b902368cd86c32259016612780198c1a18b4310834d0b12224404687851db24b143d281fb0ef23c3c1b0913f0032247c4ff859700b21f0c1ec847f0b46179436280d921ba0f7c04583550ca9247e455906a803311f431685890f0a22440468621069a183496281fb1e1e0d8489f801911564d9c5a984b912264a92455ced90f5e1c143d186e50c1a0dcc0e48931073e08f44084785811a22444fe4355916a0d52046c8910c1a18841a686230f4a1d8c8b481fb25960c1c78782f10f0a012480888ab011a244626181e49157166405482d511560a0a448c60d0c420d3496281fb11b64a9493e82e31122019676c87a30dca18342c4862d00ca44fc49489109123188430686230f4a1d8c8b481fb254a4b2c93e82f10f0a05d40f246d3942e20cc48f46ad967e45c45a145b1980e02c4601453981122f621e7c1b50391093e8098c8081d70dbc5a940159db21e8c37287a50dde183430082e506b600841278425232603ac00a42c186e622445d9413f8b124b1428081fb0111015608f8ed90f461b9435e87ad0d4a1eac33487730c1a14142d883cf13b216943f2809f0a760b0402a822122123eac0d686d30d5a04fc339803927250e161c285388b5f0dbc50943cf8a0a16bc1e785388b6314142d88d928a1f3ddc202850f22f92abe5578a1497a7255c53c8a490d7a28d24d7c9af19824a7c6654ba9949e06d454a4b8d8d9a0b2404d85fb00c1244e2fe891291cb44ec47044dd896a137237dc36f0df502ce8ac80b2913b182447241bd81a606f2432c5f710c9219e8a18866897312e444e488185da220228fc0310a3d2dae3008c8896bf0d746d5431d8c220c72203c4b9080d25961498964924f032449343e18c060f82068c0d12761001e0c480069243164c8cc48b3853a24820dec189037904a69b281288593448c1644703a5021c0a30fc61f110d1596459858b0b0e30a2044c0890aca43b25abc6cf0b122ce65248957036a2a3a557ca1f036a2522520d1b3145d27ee1b78974927f2da41b78b54918725341b7894a8b5714042d541db86de28cc5098a2f12964a7c46481db11861ab2032c93f0c461e8c37287a510f60d84962850103f609e44fd860112222dac0328b5093f70d8449f92c503f609e428086230f461b943d2887b0c7e18d4300836f12222d5c2d5c4330b5611524ccc36f16c124fe305860d17ba0dbc5e948c18982053c49f88c117a1265e641836f188d24ee49d8a3e927f0dbc63c493d86de28e249dc36f145524e62cf80870811041643e810519fd24b62fe8301231d20e641b83f5017642ec41c4907920e21f2432c5fd10ca459a417c61b105d24ae5f98cc1023e26ba00cc0a3015a075c00c49298c02140487384530cc920be3a7882e924b12bc542491f943212c450e491d8876109248ccc010966308248bcbb309662e4a48ac2f1095a0db4233491385e20db48c748c798b226644638433122523066268c4f132e230421d8913823e24fc113491196d22d545c686bd12f1243e5fe84b3183115ce30d890123720cd49338650871f0e441c78572921b33dc08f89be92170e449748334855f0abc32949078c6218b451c48ff8c6218b462348f7960a4a7c58146438c8617fc95e8d8c8ff70dc43fd847691eb183431187a50e6218fc67984590c4e10c44bb8d1291cf239c51a48f3a43a17fa477cc912182322a476d1711a2523ae0b6885891cf0dbc52443338a2a112c994414f86fe186c26d912b04a2053c199482b90562bca471c4b119a1219e08882792656083c43348e189b6089a46bc585203246ba469c03107e9233e76d85fe9187040410046258c6618fc31248bb94e212cc54a48b78c16183460a48b18a0a2a62456d2171a751cce2fa87328bbf029c1c481c1045a068c1d985df0ca9228e5b9836f16bd227e318862d15c1226e9188cb290b321645b8489590da44f243bc877119635cc83545bd8c9a16f2436c60910d9205e40b8cd4911b1bb40d090bb061122265f884b317d5221e183830f021e17aa441c0230bd60c2243dcb3b06de2ce243bd22b143113760e284dc90e70c1c184822b26f1146e178851a90db182c3068c1088870b4c2214855896a17cc42a486784121352432c4db0dda)) (q (ReplayFast.packedGroup 6 0x279482d8551149504fe17580550032283a02ac0150032183431187ab0cd21dcc310834d00aa04fc2c3814f06a20b6c4b082bd20b6496c2eb85a71b5e3aac9ad8ea886a318841a683338b3a48ec3c2414f827e015400a860d0c461eac3b9896720b615444d2413f80aa005400c8621069a26144d4860d0c461ebc38287a50dde16741068f0f2436268202ac0150032183431187af0e0a1eac33487730c420d3409f83330b0e053c16d8055035b0af482d85d70b5206b42a888231b5e3aac754805f186106b61bb81ad0745015600a813f0666053c2a88ab700aa2afa199c0150aa200641758ac3002a18841a6888b174a2f1430f811f043a00cc0188237025a389a175c0150c42076e1a68e74827f005400c860d0c461eac3b9814f03b604fc82d855116e504fe00a813f112213a4310834d107e187c0188ae90c1a188c3d1873b0c420d340968aeb023e10cc23c8477083238fc7228d7b007a0d020edc2db0c420d34478861f006600c45788621069a3254096811f1c6615446bd82370482389a0a7c8910fb60052032cf23105a0e9202ec0d11fc9005600c8621069a01740328015029e183431187a30dca1eac334877314922a742c389f1057a416c2eb8a9914d6168c30d815317a62a1495692dc802b019400c860d0c461e943b1862d0c420d342c4916903f6053c00a894d1e1e230c89f84ad12ba0ccc1a88946802b053c30686230f4a1d8c8b481fb00ca017400c87af0e0a18841a681db1e1e00541dd936105d60af41d2839f03560dcc45a936885d712b44f3835113bd005630686230f4a1d8c8b481fb1e1e16243168ed7227e0bac00a41db829e183431187a50ec645a40fd806500ba18841a681db07764d842568a3f13fa0d46310835125950eee787862106c224ec96584bf06a324e480841db80ca0064527414f88fa0172032c05d09d2006430686230f5e1c143d586690ee61e943a281db00ca04fc0a788af13a61fbc3f987f512d626ec15e925b20b6175c4e785a30b52169c30d822711c2194426589c506e212c421a83a3091e034c0c18f64829f04fc03281db00ba183431187af0e0a1e8c39d87ab0ee60d4421e814f07764d8428d82bd20b60e941cf81ab06e622d46288c6f0962231a28dcb0909622c844198abc87773bc442c414f887a076c1a8813f00ca183431187af0e0a18841a6927d25ba0eec0879361029e0af41cf837112023bc48d5414f85de2c24258814f164110f603281db087a310c17283731256447221ec351027e019402e860d0c461eb43528621069a4b7408083bb26c2226c495813b035622d21ddc621069a4b74080927d05823f540ed83510b0e04fc032805d0c1a188c3d586690ee61e94398863f07760af482d85d70b4610f486088f4887b341c19b91f487772c248608b1686a3019402e801919c63b8c5df414f82aa3bc478b413f8c42247a032c1db0032183431187a50ef21d8c3d1862d0c420d342c4916903f64b1c93e830705c601940a78333027e27ec89f892912f10cce30686230f5e1c145a88968829f26d409f898480cb183431187a50ec645a40fd8621069a0c1c171927d258e1de403281db00320ccc2c4860d0c461e943b1916903f618841a692c724fa0c1c1718351057a1ebc38287a30c5a053c89f839f12520dcc61d414f8032076c199860d0c461eac3b987a50ec645a40fd8621069a4b1c93e830705c60d4482d92cb02020174260873106de0eec8b88c45029e30fa1ddc36f0c1a188c3d1873b1182314a1a8c5890c1a188c3d287790c5a005489e885f027e276200ac60d0c461e943b187f90c0218b42808797077645a4023877921021e8c3728929002a3152199c60d0c461e943b1916903f618841a6830705c649f4963877906660d44032c13f00c90d46306835110d24d821a8c60d0c461e943b187f90c0218b42808797077645a4023877921021e8c3728ad91252005635e80148667162431187a30c5a2c3c57189290cd5076e02e80190c1a188c3d587730f4a18b430081db19422bbc474858720b6327c23e8c8b06661d7c25888e119310cce47484c10c1a188c3d287310c7e0d441998859044e400c27084db09ee2172199c621069a0ccc96e43518c424b2c199c10111dd076e30686230f4a1d8c8b481fb0a02162402e84c100321eac3b987790f4618b4310834d0c024b1c18382e303b610f482d83330ebe24a45b48c8d0112053c63e43338c1a188c3d2876322d207ec310834d258e49f418382e303b61eac3b9843d20b60bc42fd85f70bfa4b2c28085890ef20d44044833286a318fc30686230f4a180431687a30dca1de41a885ab18f50d4646f8c37191a008c1e183d908fe41d42d183511e8e153221ec6230f4a1d8c8b481fb0a0216243bc8c8501122dda0edc6230f4a1d8c8b481fb0a0216243bc8ae701122ac202ec60d0c461e943b18621069a224402e894d03b645a44ab41db83f63c3c46188ab12950176310834d003222445b681d3087a076c59c855d0a66363c02e8e7683b718841a68b6d0c1a188c3d787050f5a1a943d586690f4a1de43b1862d0b1245a43fc908103fa07ec0ff8f0f03b6146c15e925b0bae16a42d387bd10ee44fa3dec36f236a4b2c4648a33078a040421487bd0275146e76b88bb227d076e310834d0c1a188c3d2876322d207ec7878b6d0f5e1c143d1873b0a36) (ReplayFast.packedGroup 6 0x217c0da8b6303922d320d8c4db096a1fd40d8489192f645c44bc488d9396270c83c89c4907f20fc4c2488b96ee162c5b848878c0210d48b74417849a050c20b4883a42a33b243dd245058a21de05c8265102521a69a38a3c90c72f4c510485f8b162ee242cd32d253620c241fc58b12fd20b602d808f014e058a410cd1101ca34a240fcb6506de2de21e1c5f50be60f0a29cc5fd0a71094e28c825307151ff614381750c8903ae0758b6687e30fc41e147f7a6c60a0a3fac4b524211f8617785eb04a61f823f9c6031e151f168b490eb1a991a4691a869087c71f141f1840087df12643e2888d09c60fba3f7c3f1106d1f96317863118c91f862fd838b0bd50fae6a892071a950e2e1f5903287032e242c58b8285130e048dc428185020a242c9838a8fb7221c102820b11050ed62c983b48fb3042c08783010e9a17fa3ebcfb90ca503fe7d880fe8f7b28349628a088a3f25c428f8ad6876b0ebc1da829916be0a023c2cfb110411b4e06d92e28d9f15f42bf807702e112ae7cf90d907650fbe1f784aa8d3b00c400f81148cd7040418088f28c4f02a405c81d08c3f16942eb45ed9faa0bbc3db45af84da4a622d4c1d101720b722d3cd8922d1161e6cc8da2868b0d1440f4565817a02ac789914e8a7317ec1e1451f823e2c7228dcf931af2194a261cacb023e2c0a18ec5050b4a0c72254c3070612013477f447986e245244d14455980a2c3410e8d0e8897392472285d31c65112610e8548870b41fc2d28384887b238c65c4207840e45f2204c4490fb1081e20284c30b364bb4204804b000a081c04580ab07f23c7a1e7c17d0c3a12d41e784db02a6122421083f504a200c40ad43ff96b212c45aa43cf871a246a1ddc61d02a50bde868874f05ed0e8e8468bea87372cfc2598b4486ef182c2d543558b5e2852199c62d10f90bee65b84b319b10bae21a82858c02188c3d285010c5a1e5c171845483df0dcc90c8930835b18ec312414f8bee0bcc430413f8a3e1e242b58e350f6e0f0401a40b3a26623e204dc2e30619023617d825b01130dac40982c480ab083485485fb013500661068b8c802b005400c8b4b002a0064512801500323bc45fb4019802a00644c180150032269c310834d12b6183431187af0e0a01544cf836f06e600841cf824d056a0a144d940558ffa183431187a50e621f5c4df8f0f25ba07741028101110645c44e489b30976055422583e90951006600c8055002a2832032c04d2355015600c860d0c461ebc38287a30dca0054032805513e60234044912d01661af453e40b3842e311a046c93d14720dcc1cf82bd154d022600a801900ca01542cc90bd0d9e072451c40558032183400a8621069a4b74080805514de297c313883315110156310834d002a006403292dd02023c3c10682c100aa11f430686230f5e1c143d686a50c421b3c0e98b6d03de0504731824106260e8a032c019002a293202ac5991cf1006630686230f5e1c1400a801900ca02240468999158202cc02a813f06e6463462340b396c20f3c5db408d8c420d3403288db0c1a00541778f0f25ba3c5c0808155172e189c5d6408980ca006430686230f5e1c1400a8621069a236c0448b97011a02cc560813f06e62d8209fcf39073d02ce16782ef1e1e4b7478b810102aa189c698408d802a01948098b86811326641678bbc80cb18841a68e75002a0234310834d00320194778860d0c461ebc3828afd19d60af47d9839f036a0dc41b98cd9188e13043228f0f04ea2402032cef10c420d3400a88db19c218fc31e80150c1a188c3d287630c420d3403289971e1e4b740fd81010a4a17b43e64065802a32da00cc01500322dd202cc59b07fd01562ca923a803300547788c82802b005400c8973002a00644c4896300b2264c4a482bd0fca264402a8551131d016600a80191292005400c8055131e01644c540558c521e943bc85890a0245e40fd80891315006600a801913f2006400a8621069a015455680b300ca2d3415e87e50aa22d22032caad01660b6c31487af0e0a1eac33487a50ec6218c5a68b47057a0b3c3fc935d0fca21ec2d480651d5502ce8098b3c80ab006400a8b3a803318841a68e7500aa006400a8621069a04fc2b289e1029e02ca09fc621069a005400c8055029e18b409f86d310fa1624510414f8c7a16bc3fb8a20827f166402a86290f5e1c1400c80150c420d3485e81d3155e0d542d783a5027e16244888bf2827f278451092c111d502ce31487af0e0a1eac3348a27057a1f942eb839f0736288a02ac019002a285200cc621069a0ccc00c80150c420d3402a813f0aca02cc46d814f2476167c5f9414f8c521e943bc87310c4214048bc81fb259602240808bf917d60af48b887e517de23945fa40b38c420d3448f80b2827f18841a6859924761b0c059858920262fca059c6290f5a1d743d287310c5a04fc48c8c01184221f434e836f09962f5405992dd0fc2306a09fc6290f4a1de4316850122f207ec7878089111221f41b78bce80ab18a43d2877915a21624280917903f602245644019802a18841a680191cea2f8200cc5010b1218a48bc87a503f61de429c401580aa00541758946802b015400a80190c1a188c3d787050f5619a43b98621069a04fc2c3814f05d60b6c0d689de829f04fc02a814f00290d4627b880a829f183431187ab0ee6))) (q (q (ReplayFast.packedGroup 6 0x7dc2ab883b034215c410881ed0f5220e41d541f7868a12d443989ff096a054c1a28053060e0684080885b130a07dc1298a10870b497c9ba86911735094e43690770c461e943d587310ee628045078a0b141a45c4860838483ef216c183804d0a1a094c0fb92bc870b14141c244b593fe0e9626b855c8557159437983af0b520ec20fbc58f1d6a19241d786d30761014e1558053074a07dc41443a5874a054c08081a10556014c4b3801503ee29644368b7b0c461e9439890c116f9014e2ae82ab1422005402986f715650e9615581a102a612d41d2924312cd13d60e988110a3e38521d2c15303420aac25a801503ee16ec2c685e5056a28fc43683610c461ebc38283a511be251a25ac55d2266043425a801514c612e4283850e896b44cc3f7820908810aae0d084f5096a0aaa129c59b26ca094c471850726dd13d627a81a1090913d60d084f50ffe284227ac4d702a6119484487d4834306841a2847d10e506861a28153060e013423e880d022a068407991668343054c0d08345060e082423e918d0d3a1d84286858f09ea258c4978850834346340d087d5802a298a0d0c58f2122163c286834502a60c1c0268963217a1a74426885111f241740d04345868a1f543f383ad13fd0f7e4be8bb5173e2d141ef8b5a931324dc24248f5a48612123f3ca1110da188c3cfc7a30e76281c4a38a0513f24a7c50146ad87523c4c7808654896b15ec41443458f3e054c080834d068a1f5410b84b508fa007447688ef0c0e2e2c0d68b6b0c461e9439887e7170e1ab42808b7f0e9245c42128b548fcf23ac65947d58aba1e7e3cf848509ae27fa3cfc153060a463422087618aae265a399cbcd16f2497c9b584dd857a137237bcb85167a2d4c44e8b668d8b00545f48ca71956416c654457b8b2e16ec2f292df0d8a139c37b82a520890aae414858d0b760adc2f987a90af60aac37b841f220a139c01980b904c5189e41f913c89bb29cc51e8a290c0a4d220a9c3090faa1d841a6820102a6121425ac4db096a13ec26e81cd07521b0432a4571a1de43c41c386268adb16540b0d0910909054e3ea8761069a0c3410088f50456121426d909102a61f9c2d0815b0ef61e7c399916682a7058426d85710ada054c32a89d10712056a0b0c4b509b6058424485f50712194a47ac761061a080447a84848c4f189c1d948f58a5e42423eac0a3015a445418f81cf069a1a6c3ea4761861a26244cc88f5134212121d5c1fb07561d824d0c21714c523d62ab848503f6085c1d5886d11e926664c48485133215723f3c0b901760e243f34999a31a27fa27ac58f1d6a43bc8788f250152195427a83b293130c340fd847d1312266492185570ec326844db8ce519ba27dc55489a50ec245a24d2c6e5134a307c69a8c651a320b943088562934b1cec5fd929f198d26664c4830d03f6266426b89a39422268643687bc924b249454749999312265e5088a6110da188c3d5877313be2834505905b13f11fce3f98ce493230ea478086529313456c4ff49858e3643ba002c209041e00121d5c2b711da17cc1d54829802a28421c8c391105124f649e8a50929b17149a780a51d5a09644a644b1973612c45d84967990e259c4db4793888a0804899924b06d9176627687930bb116268f2858923dd1f1617791b9058a02ec97487e287c319b41f043eb8f8a0faa477c69d003a23ba1f8c3f1194525ee5398a8123be2a5a4bcd2b50f29244698a85ce855f0abc45a414f89820c240a79296840716ec488820287e331cc1b98c2c806b0fc401a49638b0215ec2e490ee906f20e44548836925318743eb833c91a7215489d87b690c3007443d473f903e24a2157c4db02ca258c15744a38c0a32ea226c4db183a17f42fb886084a333745fd8cc70e7e334a0bfc17f116a136c25a87eb089a094425188d31f95259e66e8c4b17f61bec66349638bea459a4a6c4e1072d18b6318862d18ed1a363468f550ca124f61b78a3c90c321848b349399a7a34cc69189d50e7e30b208cc2631e4a0462495cf251e5619420d1cd0302c6068c32a49299eea2d941b98b4e83430aac32a415f82be06840d1865285573c9415583970066291a490c2ef214e42940b582289233171c2bd4915924201241144911a036193a47cc647220a15ea47aca5b258a297a42cc0f3096a2162075c0eb10f923ce30e85e31e5e4b4a478c60b0c12330a477c51d1f990fc63c483f091db16342dd82b70bca17cc97087a891d7430447648e9a20a0fcc32a80bb20891fbe3f7836c914b139c45248e382e223842ff80331e0523860b88035115215ec2c085c904c5237e0da8a06919732d42588ccc90af44ec42b48c3918618a229dc4ff0a75230e1b0888b1185232631483610c4218041c0862511871e9c46187949183246c0be84db077612d41c990730911105e2e2861b014a0d24328435b86b6105c76948638c5e28c23ffc86d0ffe218a41fc62f0c6230fa418c445096e044441847ff90da188c3d186e5107e0d84460923f0ffe21f43178c3891832304463c87d118718bc3188b5891834d9c46084af1409230653b8a1f0d7a2552431c6230f461b9443147ff90da1804318920317ce326c6528c9505ca10ec3ff48bb8c5e18c451842b78b760adc32748af85ca13fc8b648ab89fe221a445ca010962281242fc4ff084920fe41f888b0b16) (ReplayFast.packedGroup 6 0x12121f8c16109090c7618e802100a63b8c50b8a5f14ba0f8453043eb8a0a11e435543e19db21be482d439f88aa243418d431d93ee07be010889f02c2014c300886d0c461e943d189e70b3e3bf47a084ad13c607bc4f989f113d216ac4f541ef8b3e21b431187a50c0208344f0853105ca13f40f78425040710d479d41ef961a2c145858b03087647f2045c021002a28a40298021002a18b43ea883301162a7c1cf8a3c8117155c04541c99dc6298a045c021002a022c316893d02c2014c0e4936b063a076c5b5858904061d7c3b7878b0d8a07bc6178c33186a0af430f41ef802a4dac316893d03de28f218ec08b0c5a2cd45998ad715ca2c745888b370a0a0b942198605104d072601080531dc61f520b0c02100a600640e481610b32490c18e82d3210a2a7c2d189f717f60d4e554831715490c76029816103ca12dc0e4801907c22a7a0f7c6030b121d7c3ca86e70dfa1dbc3b286c503de0faa101c20318e508de11b91c32675080e6a48d4b1a8e30b41f8831c8393014c00c8021002a21b4363847d02c2166417082d3210a168c0e4820305ff0bfc1a98a2506ab20248bd43538c461eac3b988090d122a8218bc5011266134a17fc86d17e60b9431187a30dca0bfa101c9f10c461eac4048afc839328d45098c411db21eac3d188090e76318c62e929f133d058602981538032157204dc6010c462bd457d87a508664942010c0530042164c0b0802100a6072410181b701362a7c5b58a3d19f241dc04587e5151a27dc54b8a81154a28a455584cd09fe0b94212877d11fa1b9c3a383530d55026e02980210392080c0db809b02a60d541cc886d0c02188c3d2831706fa13fc1d38425143e28741a28a1a874f10d42198a7486fb2a4453d8345150d0c5e5338a1914ca0c5c53643558732094e5358a85151e0d1453c415382a621b431187a50f4e1cc4318886d0c0241dc12983551dae12443ca84570a42109451343558c6221b4300920314820d541b78433084a13fc5254253a0ee46d49018a708407072401080530b2607942dd84c906fa094c2f282cd040617cc3d4826d2549026e0e4802101360e641c0ca2d146228cc5178345899a1a52155c435257d026e02981b70392008443681530c461e9483b82ab1476162c51b84ff244e07ec43187310c02480c520843321821e5c080809a8557313c31791b5240631520e4d08f14c60724847802110da0aac1a28a1705ca18c431187a50702188c3d2860114ae297421a925087030b94318860114ce29941d38a6c868b423c52d42ff953229e42b189568557423c51542538bf617dc10182590f51072602981b7841a1102010c05300420064400855c804306dc178802122661fbc1004021836e0b8c029801900421f9451e8a9f05fe28a2010c0530b2642f42af825303920aac010834507010086436802113c10aae1c0834513c5072615581c9143d0aae43682ab159d06de0298593126e014c00c8593217a06dc3f2808b153e1b1c6258a971452180c66982e515022a944af843b09fe0f8e3a0929e87c328f451487e5073f0b9417fca8d13ee29445408aa508760f8498f41b780a6164c12981b70c8a20043638a170d8e21b485e839f07c6188c3d186e50e760bfc257894f253e2952257c2e512a62a1c2b18a7485ff0bfc61f43e38c461e8c39d8af7128a4a7c4f5439f90da188c3d287a30ec61b941cf82e512aa47cc2a58a76873f31a40fd8465061906de2c990bd036e287c1c0c355143a18bc25788950b16289c9218a16836f21b42af81b7068b21b40e486230f4a18041a2863105ca0e04257839f1486292c1d3c43b24a10e7e318836f113a480c551924314b90e06522889d150d0d160e48a3110da188c3d1873b05ff28bc94f894a839321b430086230f4a1e8c3728a3303920bfc64e8c8f062f13fc48e42ffa63e2a420e4cc97263e34b20dbc2ab13c600864f684af0c62188c3d187af0dca1c144f2836f06e600840e48931073e480c0f081b70db50aae3008b1f15be2c545948f350c5e10ec457425380a600642c990bd0d8e288431487a30e7633546658a79253e255a0fbcc6118b64a7c4ce415390da27c40a98a2103ee0b9451a41f78c461e8c3728317043a2a620a9ca21146a0dcc524408b8116305c3078c2e811718443098d2680a7014c0a98807011627fc11984850bee490c489892d055612e405480a703ed08ce8ad8484840f0bc42fb8667096e1fbc11941f78aca22920d0c79f0c51022e04581a1042e15720d0ca6300a6219404581a110da11f45b582e326ea188c3d181f716fe1d243328501178507de9ba8cb303db2a1421a866511622a6a0d0c86d00a611f4432808b05c60e9c1c08b6b035a282431386230c6a280450587a509fe49fc3cb41539052014c04583a70ab9022e02982f30bee054c403855703420bfc107850709320e1c1c489ff231a216c3f088a50156022c1f141a180a611042ab85fb0a62166c4cb415380a627fc0d08303041e46340f6801503ee155c0a941f78402081a0f6d3650fc106862cd90b082a71ccc562405382a60d140d08053060e07ec02681f704a6490c1d689850aae08ac41d8211089e07b478487a90c0e1ef450843ab953e2aa42808f0a84a707dc1a28153060e01340fd81a104a60eac8d5821103da1ea44d143ab920615b42644253868a014c1838153009a)) (q (ReplayFast.packedGroup 6 0x2b020b0cad9188a2f3c1f08c46829f053c0108867036e2acc5a991db16f618045c28609167a21ac4378b7f05ca087476c84350f4a1e8c3e68731084a1b9422b831b008a03a4284414f804211f491d858f10da16542ce8ab3029e2e140e48b3d043a05841f0849104fd07265f58cb907c232da0b0c2e51db21e8c3728ba30636047c4c1414fa476163c2ce8595156631145e78c4707c23122045c75f0dce4c7a042c08502c21fb40458021002a0214809814f11060d3446d9375190e312c580836f16d642743af86e717f64c7c67441618116008400a80852026466c5c5414f8aae0216010891f090a00840458015029e058448f8ee316f200542588b9b0b124dd440f8b6b069a1a4439f810103564b2c042905282c3008448f918d0909053e045801512ce022c00a8c870116008400a891f029e2c045b5909d260605844a188d9269622f20b0c08b02c20dfc1fb814f004248ec2d0891f002a0d343ed8cf916d6427498193750392315c6048d0d06de07320e4d09d26064dd40e4836f1895072634881010a720c220d4d09d0d2105862ae8021011600549ba834d11b639d42588b9b24be261c40f8605029e46343af876f158a1b1439f81b51a8a35046a1905b184d053e1a6802111b61214010834d11b6022c73a814f0202005440f84b10709053e1a680212596083c0a7408b8042247c04590b509821212045c08b0042247c24280212476163c2ae4107a21a0dd2029c3870b99013e5b08b5916ba0bac5aa40218042014c02788350dd616fc0d48107210a0e5a083c599059a1792027c05302c2013c4198a62809f07240b08053004249243f2820719f228f4027836f0c7224f45468a97150228a453982ab099a0b94309855115522a7c28087750f2e1cb41e3873d0eae1cdc3a58477253e42bc27684590f0603a40c58106809f008402981610392081c51e82530aa22dac54f82ab0b122aac67c82ab155214043f292490c36298c2cf83010c821e6c37882d90b46193c32884cb06e2013c514856106b10c0668c8c1f05ca487a155c61b0b26171436f80a50ca2107c1c484e684a700840b081c9040e49245558551153e162c52884dd13ed081e0b080530d8e298a0e6c2e519da14047768613198d07260b081c900a5058601080530aa205841298833235e073410382ab142e183452d8301063a294c2198a548603296461e8c3b0c461e8c3d286350c0216ac62342ab94b20aac1998bf68557183447f913c84a700842a881cd040e058400a839904a600541cc82ab143e287450d834514310aae9ba86010c1a188c3d1873b07020b9418a86650a022a4c4ad8a7d253e2a220b0c0210c36058402941cd80a60084155830122760732180c02100a60bfc7718551235e081c312805300420bfc2a882071dc6296c1808315142e0c76300860d0c46297c23d87a4862b0e9c532843b14cd0c067718c3d0c16188c3d287a30c164dd43008c470b5630ea17fcee30c36144c2c985c5014a1b7c756849b065d0aae4a68014840f014c0108019040e005415582ff040e0aac89984b7088a235c0fd82070d8e186c52d8301144a30ac50d430183f6183477384fd0bfe0c0c22342ff926e44cc22286c70c36080441b883906020ed416883ee8557081c46b86c708fa0aac45b86230f461cec50b8a9512ba2a2c94f8a7e8557279c52d8a1714aa182c31187a30e760aac4a7929f14ad0aae30586230f461cec37287ab0cd226b4541811f087611dc265880b066a168c1b885d70d320c54635823d2589097e280891c840f186c0b0c5130b2617142be91ed0a99014e0b08053090905860108161100e07341038a10839b136c45a81cd0799081e029825f1116081c9ba80531412280450682ab0c16183450d42ab8c02188c3d287a30b56280a12fc5510041081e0b08053004200bc24241ef8b8a144c103402f8c36171432880a50a26201c1bf86c909b600bc01984ab23e900be289861b0bd2046412f9317005e113a0d0c361117621f20b0c021011620a2029ca110042154c010847d00a600544038551034224dc10088310b42044c1f485eb0f25014e010847d0c36144c2e288d500a605843278651071207bc2738207883e160c8fa41ef840e129a0f6ced915a10586010808b8c36171428984170a99014e2c7834e8043014c010808b063a16641698557210a168c0b089f7153e0d4c51441618116014c18e82d3210a168c2ab859907320584010886d06aa07bc15586230f560bfc1d681ed07d628920f6c86d0c461e8c37287ab0ee618c430082e506fa20240f68a6a86fb0b94436839f04a61a241be42ff90da0bfa1f5c80914410aae43681e505a642142d18557095a16641f584af07e20eb451a82ab050912be2ab82d30b3231445e88c53062f0c5c23cc5a321090fae6388c7517ae188c3d58773210a168c3444355804221b4029831d01160b4c2cc831f02c23b8c1279375210a155c2d185bd08f212bc25c83eb06aa2fca1f5c60105ca188c3d587a307d620240f643eb8f561e8c3b988090dca0fac68344b990da180424982e50c461eac3d187730dca0e7c0f6868919cd12be4368afd15e6080c25c84af05ca2b22257c601095d12e62808505165912be371880913e111e64368ad907e32f3c31187ab0ee6311c40486d518dd0c761f8831d0392014a22ac68309a2416a18ec161063a) (ReplayFast.packedGroup 6 0x3c0ed82ef011249f40f4887b231a08ca007c02105de05e4044806502c209d4026800f0c3602340e6884d0a7e121432284f3101507361778fd500c2043441741b78a1614c20bcc3ed004104a62b3916880cb003c01082ef025202242a8806502c349f40104129801e008485380210aa204a40f491ab02c20576177815d2489058630d85c503e1057643b815c829f2f1c10e8b4e82530bbc1b5881302b903562518f74801f0084177834d25ba022400780d504ba3c3c10681e50252119447741299e1e0bbc96e808904ea09b40f2804d025211942644129a17a20342f2864906cd035601082ef069a3c3c96e8089009a155c8d5400f80420d34787800f041a1572007c021069a3c3c17792dd011207a402691ab10f61434007884d025217fa007c021069a3c3c17792dd011207a443d804d2356163c06a800f00420d3478782ef25ba02240f4804d235621ec2c78e7881ab0084177834d25ba0224787804d2356181c0f4887b0b1e0b6c7fb8101046e42f4322869d101a12b41b3864921460fcc3f580d51602053c4ee8c350892353a0a7d22f0895035606a89f9128e112450540d593d2080c3e640b79e12413a04dc323252d02162e485c7017d01560f2855c80a7219c242402180a60084242402f89662dea010c021005e04441004053805e008426d91cf004200bc1a6844d055e0c22017c02f010a008402a84c71f7a3bc47e088070136014c0b08cf916d61f945e08b65179614045a78bbb1762261c5d382e503d9014e02981cb239e0dfc27080d48137008405b80558042053c04d802f02f201540db81cd0fca312c02a8b6b19762fec6698cdd19ca33b44db82e5086a140466381ed8c260f8a0e6c6c303d906de0108085005e026c0bc8055036e2c040e6859905a633a45fd8ce5062e33b20e6cb0118962dac3f28ce917f6334c6778cbb19da21142d2821d05ca4a720dbc6c30ab905e60a781cd0042026c2c99049036e2dac01787e51602312c6748bfb19a632ec67289b709fe0b9410e8611086a17c433692130635053e0428021226e026c0a7805306fe179c27091ce829f008491d919b0b3a157204dc02f1715013e5888971164a21e458e402f810a008401784c71f823bc404d804f029e05844878b4b16862cfc21a92a10509058601080851f7a404c0b0855c829f131c0e5847d239e18a426587a50e621d145a18739167d013e04d8085004200bc2638fc126ea3ef48098ef102f2053c0b081f7009e094c28082e50c1a436c30086291dca1e943d181ff03fa1d8c3bc84250dca1b643fc9081232610fc5c785ab1739094e30686230f462edc5d689830e764a7c5d1404f8c1a013a0fbc60d26ea07dc1728ac10a022ad44438ab883ef2b6c5708add103a0baa0f7d0130ab905e60428021005e3bc440381cb239e137c27081ef029f008401780b7a0263ef42ae409b804200bc7de8ef1168e0214010802f098e3f047de90131de2201c04d80b70c521e8c39d814f04fe25fa0b0c61b1dde3bc47de84c70222236c0b0846700b60ff42048179075226442e58650816f02dc31487a30dca1cec155409b898e072c23e91cf0c52132c26f84e10f4a1cc43a2809b03df014c06ac535064202fa04dc09b0e722eaa04dcd071a122c241f08d0a805f026c2a9802f0042021406a809b03da476c30081cd26ea18a43d287a303de07dc5fb8beb06ee2fb20fbc6290f461cec3d2937523b60e6430681f704a6097c66282eb1979097e30085ab0d2a13346674253935632b494f8cae83ef18349ba91db0c0231040fb8cbf0b5633620fbccf119f6097c68241ef8c521e8c39d8bf3135e053a0f6c1112286131482481cd088e16820e6c61b0b8a029432881ef1ff5053e30689ad1a36319c6958623023e10ec3d1911b0e761fea05bc1ed164e25ac3d1873b04f1026e04280d5039a026c129802f07320c6443686230f5a1d743d1873b0dca1e943d591db0c020e6416680b703ee18c41728315029e166440082d3073e11e440441f7987e265494f8c3c816f1cc430081f705ca0c04475920b05b210944e18d1f0a0a08743558d2106360dc409980b6860326ec67e929f19e50b361668c410c620b9418042cd83ee0b94166431997e22fac5f6834517dd0c561728315198622ac65e43158c0210cc34a8425099a13fc66643018602335c4558cc8860326e46788b070a950b6634a84cd1a5e158c4e242cd9a3634e42b189ca855721b44bf83df04ff2eac94f8ba083ef07dc633409b805e094c06a883f15b22b241728ac910da188c3d1873b15f225a413c809b11ed09e6590929f162d094e06a80850042044426290490aba16642ef816100b6058c0e4d297009609e20b0c22b0d9900be06a8085004248ec89b847d02c2014c1bf91cf09c2179c01785530b41058601080d502c2466c2ae41618042021406a847d02c2072489b886d098248ec0e58601039a177c8e784cb09be102c1b886230f4a1e8c39887450dca081c129873917de0b943558319138e047c68a4253829e2cfa103caf30e722bda0e6c0d50ab9072643684c1189242d4027c3ff009d058606a85d10ab9053e5c98b8f172a1d2442f40d58aa200840a7805581aa015408782c8829f053c010886702c2155c0e48bc5169a2f245cc9209175d07262ab8c4902c305840e48b85167a0f845c341c9957e2ab455a8ab92412)))) (q (q (q (ReplayFast.packedGroup 6 0x540f98f45064a013a023c0a724f500569ef80030c3a0bb40108f090402119c8c784ad1e8a005403080b121a2150c30e880b0ca2011c1ca8f0d09cd02c6001861d03f641ec01982ed0bfe13f4007855d0b8603fc79780b1027a0dc408e413d8c3a1f5c1a1411da6ea047444187f2823b4dd443e8b570c52223c3d28763023a45a4641411d915a326412a8c9081ff14642dd88e9204d00560018467095a463c100861d004207ec01982ed0bfe13f483d80150a264dd47d6836103421fca00ac0030c3a20ec1768015016d02c631e893d22f2239a027c8b901324b32019c00305da18742ff907b0a564b2a007c003001e49541c6861d00663b6c329403380060bb4007838d0c3a3d143c2834310320264328400f80060bb418681e90c3a0dd400182ed001e42a418681e9041601d401984d504ea09b424282ff00761572019c00f00060bb4186861d0bfe09642dc857504ea09b48548032808f19440af80fe806717942ae400f80061874176800f10320e3492a890506863c84011c513119e195a007cee900061874176800f0bf200840f490ef1e4a02e43e54021800641ec9654015800618742ae847d0af60ada007c61d0bfe4434495400380420bbc7ea800f1a2e0e0c001814d251200540ee825b06d2008c3e4844305de3c5409f83c2804748ec1388f96802b0084177800f00060e0c9448d17002a404c81786b3239e3e5c26f826f24e200cc1fc8400802b0084177800f00060e0c944814d002a1f242fa848502224caa00ac02105de003c00183832512053468b8fd508fa3e5c16b826f25ee040400a8cd100461cc48b88cb8804721d467740158006008400791cf07063e5c1778d17002a49c40a68fd505ae48ec2d0847d2512498c30d86070396130415082cf04de4bdc08082dd01823c5426590cb028647b4126804f004633e484e8cbb08b21cd439787770e86123c69b80b11a69008e8e790a125ee0c140808f97056a132c91d85850c521a3c2ed87a50f561eb439886cb0d4a22443a28731266a4bdc0808f97056a072c26084e90046011c122811d17de1ce45f5411d843a232c0a78ccd17b6330a023c413008e047411f829d028204f40c2814f0856225c331414f843a047c661411d88561c9c392870d0cfa0f2c82883b71bdd008e08e814f004639fc71083131d11053e124813d0626370a011c023047e399208ec7790e62124c1d1845d0b61013e02780c58c521e9400cc7310e8a081a00ac021001e0e0c00182ef029a3e5c7ea82d72476163c0ec855c800700840078003002a3b8c3638484802b0e0c1778d17002a490c10b83ad023a1c6c4309083214d00561778019018a429c00a8484818b00641778d1703d20314242413f828e47a2062d18d211e03140ae4019870615cc1d2400380420bbc0078d1707063f544ff8019041609d4136934507664c3409f90850b821b04423848500423f5400789ff0032083410582ef1a2e09d4136934507060ecc09f930d210a1b0406085c1108e3c542a991b70b4617440d583050c8a09cc0fd825d2196050c8f6824d07320b843e48607095a000c49c82510252276a001c6230f561eb43b9875d00062234404896d144a1a244eb40038d96053c0ac8f1b09e23b2421687250e5219f437080030496091c14782c6800747740018161026a37920b0c241058e0a446f6415999aa202466c414f95ee2be483c8af4827f19141778d1704ae09741c18f151faa04fc7f584c91e261ac40ac84970fe21f8a09fd30d217a24dc78986ad0f92186c2e7401993fe00840078383214e006484382990f410066007802113fe429c09f80c505de345c12d8485003205e209fc2ef1a2e095c12e83831e2a0b1448587c4804704dc11f8e28802b0e0c78a80c5058a0aa405c80a725d20ecc32a82dd0b7611f4430400f80420bbc7ea800f002a4a940aa84bb1c6a0dac0f583230f6e1e244bb856b0af21acc09f4015829e121400a800f096e07940b08205004600841a692dd02f307342ae414f80423f5400a81610416003c102878900460bbc12784db0fea1fc42ae408d9fde0a1c04182de802b008c01082ef011a00540118021001e49f4333861b012b490c2ae405996d63bd4643401580420bbc011808d0042003c1c8802302c208ac098883b0582016400a82ef012a199c1a691ab0c360d9432589370f22168423a87eb0e2a13d44db814f0a910166011800f00420bbc0bc90a50b26056478e81b1041601620d8c915214d05e60078f1d13fd02361a6887280b300841778fd504c205c41b285810d9e19249124023801e00841778fd502c208340118f1702b2141c02c87d5004700840b0820f0412003c7ea81b10b1e2622007c0230f86003a044d02f02d9008e044802105de003c9528fd50982076c8cd90b510763c5c0bc8111021e008c781816523563c24046836483b70084007923b01120bbc95282c11faa076c13a836503e2157430d83370a9a193411341f1892a48ea0edc021001e130404482ef254a3f5441d81790222043c0118f03235607ac784836502ca023632584fa8113003c0bc8111090a0084177800f254a14bc91d404f809e2b5a032c6491151003e0078065042e23d2032c02102f2003c03280890b3e023477081cd09090196032855c8113019401082ef02f202240ed815d03d249f20edc021069a4d7a032c02102f2) (ReplayFast.packedGroup 6 0x43c30e859502fa042c09582b107261a34183832524f2215c9ba83711f7a1614080908b205601640d48cba80b318a43d78705118e31f47cd843c8033001400182ed211600643d2862915890156289832d00c100ce2c78032809f1d343db4033a6ca2382011c17101460b7c9b9400580061874176800500663f5440c838d24aa494c2db8905068608c4117836d004609940278ee30165013e001861d000a00cc7ea82ed103216dc1c69255120a0d0c117836d090900ce00280030c3a0bb40198055009a0c140278115109a12a4079833f0a820ca2027c305009a170c30e82ed021a490c7658929009e441c0f38395106e20d42db8f0d09ce12f42a7821280ab015424280330aa6000c815803300aa001430e82ed02fa085c0bf90410b86016447790250b1a00ec15b82d5017d01662ab803280ab00cc921800300660bb402c86eb1ede015202cc0050006187401985c300aa08d423081f280ab000c30e800500660bb4027810d027a27fc08981e50b321fdc231910d25b1013e089810d204a16340b884d880670014001861d05da013c02a8033009a0c1408a884d095203cc27e85130a16220480080ad03f612141e780fe80670154027800500061874176902b00b200cc118809523d601fc2cf808c80ff013c242803300aa000c03f8545077501fe002800300b20bb430e804f00aa025405290db205601fa052c59b036d025634e8513080e3f32019c059000640ac02a8005009e007430e82ed0a060254052859f1fde0a1c0438083022a0b7c0768032814b013c242800300b23b842cd8585097e013c815807f09b613ec001817d00b212fc30e804f20560bb400280550a063b842c2859b200e0d0c1b8807f09b612241ec83bb0b460d840d580a515522a7c23f87810e0a0e8452840a586c218a444787a50ef2292423f8b7480ff2dac4618a1080b3000c8158055000a013c34e81010c3a0bb402c807f016240dc5b58325014a46bc0598a591276241c31687b50e6e25ea059c3cf1d5a3c0c04c40a58a26160c6ae865680ff013c242800305da187402a80591dd20184002804f0d3a0f3c78180991ede3ab2030c51300fe17fa02cc00320560154002804f02020bb44ff80a500c2296405891af01660dc449d8907160218b46438821057a0162059c61d068603b43eb40b18b3a06da030c00305da1874002804f014a40ac02a810102fa0f3c2a8900706860dc405891af035a4dd4030893d1556321c66382bd01ca2c42058d1af16d606b49ba806110d2321a052c00313fe40ac0488005009e029202ac04f000a000c30e82ed00aa01341828115095203cc19440ad8b3e02b202ac00300aa001402780b1090a187417688c11dc2166c47740b180aa013c2c880ad9dc2121202ac005009e007402a80ad046a0a8c0548268815b000c02a8005009e0bb405680b10909025696c826b012a0d0a058c01d0c3a0f3c1ba88ef0b3a214a056c0032056024400280a58d3a0bb42c9861d090a05f43229091200e13cc78183430c9e4c94042828301b20a1a02ac005000640ac0278055015a49841b0869d0202121442c80a4815b000c30e800500aa4af4286855c80ab1574002804f0d3a0154930800320560d840808485079e02969ba81ad020a1a4465d409180ea01c405180af1199013e0488005009e044c08680030c3a0bb423085ff0fe201c405180ad015e04ac44082df05020c142a085e2812b02e4803409182a6013a02ad3650a0e1102027c003000a044c08682ed08c212d4925882f00e201dc20089fe801f00ac016851c800b000c007925300090086014802d089d00562df91f4800b0054001907b05da001402a8485088a117c2a980212152111c038807711f611ac82c80b31276013a010c00f002a17e40028055090a11142a989ff065a154401081fb000641ec0588a1080ff029424d882480ab001401081fb000641ec176805521520bfc77183cf08fa154c8d781ad16d64dd4030893d07550156002800302fa00840fd80150bf2003c83d8055107608ac6b6809108fa113c03f83bb1236136c45a85a30b7e0dc424481ab07b2025455485a7153d025686d8361111e29247728b748123008402a822b1076001400a800308fa113c1e784db014901562a88005802a000c1768091090a117c00290a900a9001600a8091090a117c0108005012a27fa058d0db03422494772924e800b001420288708123049400a85f9001e000c30e80910aba3b8c3d481e50b3202c2092c00305da42a4048c021002a17e4007800308fa024441d822b0aba113c3d48217079d0246010847d000641ec1b0861d02fa14bc2ab82db231a42443228091035a13cc27c80dd0c9e04949ba926110fa2842092d365010904762fc82ed25a6049411a404f90fa2422019c393068500560278003002a12140be803305da18742ff8ee3023a144c925837f061a08ac108815b0096459c8ff8400823b3b8c001861d05da0c34847883b016d013e00a84850066000c176861d0bfe13f483d8855004207ec027851313fe03fc0f284f3106903fe9ba91af035a2dac030893d1e162a7a030c93b10f9013e001861d00423c2400a848505da17fc42a8033001e41ec02780610b8607942cc80ff016313cc32785a30bc2298c47886230f56296c4048a5e80c300cc2ae404f9076147447688c914210056001861d05da)) (q (ReplayFast.packedGroup 6 0x1b620acc4ad03ca054e0199013005d053e5da84b3172905365db84b3172d050e5aa84b316b500ce83b8a59106600ca09fc49f0801007630c8347003904f65d4895c824b0d1c30c855509020072090c0cb1ec9047624f910482330afc29240678196019a089c05700de1054389410d800618ac18741078b1625e2082c4db239d03fe07e912107b503f620687b281f30d7c86a40f38d2e1c3c23784191036461a04dd003013503ae05c80ea81e3437c15280eb814e0b7a072c27b05b503761eb80d59e7a0d2491040bd817a3f4a057c0af01464b9480a82de819b16cc05c80c4818f2b3c08f8b14818b036c16f40b58472457c79e40b3958e047c575408d8bea0232058ce9708323a7204ac61905da3d1404a8209206d02b60f082951f2902964889220802b00541d84091845e024200ec2ed003a3d1404a8205206d021e3178631113e2b7478e8ad88067021c503401d85da00cc00e830b04560266765878f220e0cf405c812a80670bb481b8f45021e00ca00ec01d012b0254961880f1d95025619e833b01e2401a00ac01525764a0a048c619011b17e42fe92d2805f00bc5c0408789662802038c4e307c901562c8825d0452021c041805500e20bf43818813071e02141f3857e80b7162c66d402b834a00aa014c24100510166252800280ab14641c54053818e000a027d2b90005012e02880b48077180c246402d81a63bda015c3271f25009e15280268053103c80240218b9e4c8c21084230bea4aba00cc18109cd00560cc8338801f0a441ce82c2800b1884001c00305da0014007801500323f5492a925302a200840ee825b105e1212010c38d03b205b200cc0150006001400c84c7004249dc77e81de8043001400c8ef100060014176861d005600a4010402b802a001489a80030566001400c84c7002a187417692cb0f9e00ec115805b00a6012c1ca86d10685006600a80050032450c2424019802a121400c8005022213142234019802a000c002861d05da00642428029a116219c333401980060bb400280190043005424240198222131484588670456029200ac00f0006001491d817d0fa20dfc00a8fd5071a494c15981c3017e1bac756932f0b8a0bd413b80dc802b000c30e82ed002a3b8c00c820b040a234c00a800500321304801800f06fe000c3e8817d05da179c42e8029005a450c8258305089e178c04c83508033001400a919b001e0dfc00187d102fa40ac04881c3116a179a00ac03b001e0dfc00187d102fa001400a8019045600844728162804313041918f2d042200ac05f40198006001491d800f05da0c1c186810b021e006489d874f00b10066001800502fa0bb4186810b2116187491d800f007600541bf87d10fba3cb405f8071004244bc2ff853f06a1005691d84c10c3a0054046883b045600642d0883509b6113c3ee83232001005691d84c105da0c1c845830d021e013c2d086eb106a0c9400a8517066e145403884f70d15013e3e8861d0a26171402a85ff07760894131403b8aa2003e001800505da003c1c6925524a60544889813c8067042c04a400f8066003c0f780048067003c7de8004801f003c00180050c3a0bb405685c3220e00cc08583051d9500ce0018005001e00cc05680b30076013c11586c30909013e0018005001e00cc05680b3016200ec0018005001e00cc05680b30c3a079402740b38b86441c30e82ed0982466c481883b045602dc059830511e502ce260904b0136029424e85ee8163131424240ad80761572029c16324e5013e05680a480770014029800f0412083400280030c3a0bb495184c1247605f429685ff0c8600ec1829007023900ee052904b009d00ce0018819001e0014001861d0066404c85a858d0b7612ec327803b21e20332019c0050006003c019855c815b199c24240a58136016c025882c8067023430e82ed25460834104858f0a1a4d940ef80330f6e04842ff8031021603e41a180fd02320e5493984c710a1023630e82ed2476423c2c9858f045602340878305012b1b44765408d89821874825809b0fba136c1dd85c90ea1006611584c10222199c02d87dd0391003e0018819000a000c176830d211618740078019011a07942cc87fd09760dd41128106811b02342ae4019800a003c2c9923b00310236007800500060bb4186810f02160b2203fcbb909662e62030cabb09662ad2007c00f0033000c00282ed21161212007c00500060bb4845861d0982006403090b500fe44ec00780210bfd01fe00c800500060bb430e908b00c2404c26090b50b86099c820923b0b0a0c1c81585ef0386132c26d92ab0bba22e41b88325011a025403f8b8a812b232c27f889a811b2e2c062807f0c7e31f444d911f22f208f41218587170d01fe9ba80ea80c300642ae40598c3a0eec48d87b70ade07e200cc0030c3a001491d858f0d1a40ac2ca8fbd0b0a05f4176830d021e042c183908b02560ac41b88393064a49e442b816326ea01843a6801901561c840d58059103e427406a8c8680b318a43d2873100fe016431f866b127d01fe3d2873102022ad48b88af680c3008429485fe8033000c30e8005247616542c782ed02fa0c34085812b05620e4c2e7864f0996043c3468307064a49e442b8fbd09820404845902b0fb2070c218801900c218fc40f893f0cee228a030c0052476163c00182ed061a) (ReplayFast.packedGroup 6 0x36746f5802d006719fc8ee402d9d1a3674028804300d23e0c33987b91b2e090c0168e07009a00cc74b8e070012398c1db840f07a6042442583cb0c1e114427f8115182619840b28e270ede395c0c589650a7500ce703805101be03b40778e271cae062c4b28e97076e103c1e9810910960f2c30785090a7619843b7402d8012398c08081351c4e005e0cc8f45025d004e8f08e26801f104c2088e9f0d523a72004cd9d001206ac0328e9d0272381c2a48e970162003c00980170952114474a803d034a3a4c72b806b0312032c02891b9060e00b47c490f11bd60a5c35f402d807a01ac0288e8d01a21c240844017834a02e40588e9d031203b40658051060e044400b812d090a186419d40179d26395c03581ab09d21304850817b1f4a3a341ce805c802706ac019400f835624142a44009835604e4703854905da3fda000c0a70002005c02080371bd6367402880d91d1a002474e80171cc6062474d84eb0026104400080c1014e00b4745804704e6365c033800f0cde19d433c8e930d721cac07c81bf0f62395c15d89ee805b01440c484eb082201b414687530fbe00b435c8673037e0af40334047806e37ac6ce805101b23a340048e9d002e398c0c48e9b09d6104400085fb0bee17f406080a903ea098c1b1835d1cae3a4c035839d1ec500de0048e9d002e398c0238e9a802f005c33f80a7015202ac2b48deb00fe367200bc0171c0e029c05480ab0ad237ac6ce80010ce6030c09a8062802f000418180a7015202ac2b48deb1b3a00dc06d80c11b2e1f02009c4871d36002474e80010182005c6f580690026398c06d8d9d1d1a014401b806f00c2389c04493191cae020c03d8e93102a19ea044c0370d5e1a0403d40839b3a000437681650f3204d4703406f80123a74000818f0326065472b8e271d260cc486540639c4e018607b91e08027005c0094047882203042758e951f4e4142020c0410a91005e74d80091d3a104400080c1014e036406b8d9d1d1a398c0288017008e3a4c1ce8291037a035435a404781ee4cfa00bce9b00123a7406b8e6309d60304713854908061ad40798e9680133a5474d8d9d002e1efc0048dea808303dc1768130802f010400085fb0bee029c00b854880833a5405580a9014e15a46f58d9d1d361efc0208e57014e02a405585691bd63a6c0348d9d00a2028c2da8e8d000217ec2fb80171c4e062c4b28e9f0c9a3a4c1488e9b000217dc05385fb002e389c4938e968083029c05480ab0ad237ac74d8d9d23ba19ec38384f7008e051c24383db1d3100060318deb1d363a5c00080ab0152028c6ce80131cc616d40208e9503f6028c05580a91cc616d47468e9b081e00dc06083b700fe19fc3428f830e1a1cac425823b0796478c216860f0a7642fc87540419d1a39f40038faf0081004e6f58d9d006e004c33f806080c7000406b80651d2a002606b8e6301b23a346ce8e9b1d2e103c02b80c1015602a401e8e8f00c614cc33786790ce61c1c39580090ba2174c74f864d0b9e3a4c2af8187275e4f0c74585771d31002674d80d71cc60364746840f00ae030488b842f1d3213a40a38e5700d6060c06880091d26193474f40659cc602646ce400180023a5c74e80a7015202ac74d84eb1cc615a46f58d9d006e014406d8e8d082203048ee867f0d0a3e0c339872b0f7210b415c87bb099e212c74a40019d3a00046f58d9d1d361044060842b0e4a19f48ee40138356029c339808880033a5c02b8e9d1d36036406b8e8d1cc6000474c806f00263a7c14985d30059004e74c83bd01ae398c06c8e8d1b3a015c74d8e9d0b463a54208803d01fa0d0439387250026090c386871d051a0f2c09493c2800f042c6ce4001800219e4395800680033a6c20880c1000210aa003ce9b0822001a000c0d71cc6367402b8e9b08220304391800101b23a34055829105260a347498e9f1d1615dc041806507e9020e06c8e8d051a3a2c1498e9f1b3a3a6c04182ad02173a546cb80fa800300044f780bb0a91001e060842a8003014439387230ce6001c000806281ab27bc05dc9051cad02662a48139208e381a044c0c30067152409c803280ff00dc030c0c100f500ce8038e06805f000c0448555029e00bc01986d91f7a245c0a9807f090e1acc0a1902f029a018404c801d073502662d285010c6618ec31b82e508aa184410e905b20d21dbc3b887630f1a45a429185d503fe114c38f4089805e12b477e402f811200bc00186150132222425691db00660794288912705f620ac1a580530aaa210418f8455038e1f6c1ec84e302ad0266256800322ca0492044c0890005024605d84e50149022608c8b6f01220e6c0ac807f00c218fc019815b005e02240a183731f361bf4377835b029a0af4468814f095a1c0433487630c7649dc7de891722d2175c0fd85a3021a035419b86168123056c01984ad0c3249dc2a392a705da0d1c087810b01320d1c17682f701220be208cc15b02b200cc77884ad0c7618fc288882b224e459417d88170a02057c15e815511121dac08c41558a2220ac0af82bd095a00cc8b28817224e0bec28086150c7618fc18892770ed614940fd815d1f361bfc38087710cd2416c2eb88410b460434087833702aa035430b415582aa0bbc99e85ec82bb00cc1b883730d4e05720afd2e718fd057662084b31875056e01991db1de2))) (q (q (ReplayFast.packedGroup 6 0x14cc0208acf068e025400e4041808200b402486b315f101261cc881103a6002418880030c2a146c063936c808300241cc836f06e6012440880410741012655d8ef115f1010637f86e90d7a2c5200dc631002e181401780412692006c15e8d3e808f18544014037806e252a021c555000500de4ca8ef112e9006e1b7808a801325a44a28ef112c100164fa801b000a2bc4595896f006e2b5458d86fb15c61acc57f4005800a2cdc01b8ad512de00242408b0e806f001401b8b3680132c6c2198555166218140298ae30906156431882e516562cbc27f81ed15fe2c8c00489f48083016c66a403f800600de2ac8124803b120400e40338c5636ba018c21d000f0d2c003402d96b631047788a328057087400040258f3a14dc7368716803f21fc6e04019846e000200bcb9114d23bc465840158b262462003c237000d004e2ad8002801f429c02a89211229002672c859f0b2e164408280090d6617f42fa800303be1554403834b01221264184800f1e521dec379400f9132128420040098b22165c26380710012020479480030aaa04fc05240098006131c03892fd0c2a1fa2000c00f1cc600040048016800300247038d9d1c4e03840008e991d2e10540078e63000e3a5401b8e9d09ee3a6c0078e63033a000474c8415000e4d4c067866f0cf23a3c383872b27860f6c88b85a5090e47ec74f400f9d2a000474c800f1d3613ac0038012801f3a740078e9500023a6400384e91d36004e0128d9c801f3a540008e991d2e0ef420a80071d36034c6ce93531d1e19bc33c86730a661c3c383872b07b60f7420e84870ba2169474f86470846006400a4001800200b46f5400180020ff400740018026398c0038e9b01a6000420f803280033a5c6ce803f0026398c0048e07000213a40a386931cad00060038e9b1d2a4d4c33a86b9081e015c01f80131cc6034c03b8001005602fc14580411cae127c08e83f70062007c1e0808503462214047404180d6060c090403f8026398c74d80d3000e00ce74e818909d606ec74a80070d6e19cc9a98d9c80273a6c74b80071d2a36749a986790e5619bc3878673019e0144000823b0026389c0198199025e395c035803f031e063474e8e930726075201fc40f00ee0004389828b017e108474f85ad0839004e2078013000e3a546ce93530cde1a5c33980cf00a200048c38e9d09ee051c0ea8e57051601ac0c587128027002470380df01c2004a01bd18708de1a7c38c900c806703d48f0402d8012381c0168e9b01920024703803f000e36747bc807c805b038407180368057001c0d3819d1c4e100c7314025a6a63f0c07e40099b3a3a5c74d840f00123a5200dc4830005002600484e9000e4d4c7e187b2801703cc80f40099d3600ac6ce8e951cc6034c00393530cf21cac00d80091d3a13ac22d40098016001c74a93530cde1c3c004884b1d2d00260c28e95000e4d4c338870b0cde01e434b803d00a200240808d691ad625443e989550f7e37ac0248115101a037c72b81230292184c0168ed08037001c74a93530cf21cac33a86b90cde01e434b8e6301a6002408080010f7e37ac0b581751cae01ac0c181bb09d63a748238e2700361b5c98c80251382445c768402b9d363a546ce80070002014406793530cde1a5c03c802b1fd2074c0e88e9d030206640cb819b0822389c72b82891d261b5c0738f6d13de0de44cd84cd029500ae003816f005500b638383b927860f6c1e583c90cb2140421a917105ce44c2015c7bf1bd50096069800700023674028803d26a606e4337867507321ae40dd84270d0e0a2c15d82df1d19006e1168644802b0ef4089923907ba0a2c2d6855f1d3e1934991400ba08e389a004ce9b08a23a546ce8007007a4d4c338870b02123a5a003ce9b1b3a001c00a80091cc6000400584f903a1002e00a800b0012398c0cd8199005a389c0e98135075e41347034007802a002c0048e63004a00b46ce801b000200540048e63004a00b40e7802b012602741cc800b0c8a400c13e8e8d1b2e1b74003402d8012398c0cc8e270016367409a8e0705323b8c7a6402b804a005400580091cc607146ce802b00373d348eb8e07003604d40958e268057002c6ce80cf07323a5c20780572006191413b827d005900960048e63000200540e881991c4e002c6ce81351c0e0a6477e8f4c802b002c0048e63000205bc0b98e071b3a04d47138199004a075c015812f011a00542338484805b3a346cb91f91d15009674a800b0012398c0b38e5702de381c6ce84f71d3a13a401c8e9711ba009474c848b01fd00960048e63001605cc3228d9d019e05bc70381671cae038c74b840f00ae0ff48e9809b1d16365c82180271d25003e1fd864480173a546f580091cc600b400580270065002e0048e63001e367402880c9004e002c82886850e561ecc21684e90ba203340208fd9033a066474e8e27004a3a5a020c0091cc6414433d8e93001e07041658041052e0a7c1388e9f0c8a431c354842102d2381c74e8e99118a395a020ce93019201a43438191031a00de05d8e268017002473180271d26003c6ce8051019201a400090510cf61a14383872b085a174416e884305160a84153868700163a2c74f8191031a3a746808e271cae3a6407a8145219500ce749807300ea01dc9408e571d1610041ab88be805b36746f580330e1a) (ReplayFast.packedGroup 6 0x30c40d789bc801f004c0018615054e193471e876d030e157c0564009800602d400086150026146c6bd82411c6608fc70f80111c620a540f0806d019e390420783b71aca358c99a800f004a392400a80171d1e264c4c680370096183c1748009131d006601f80130006185401380cd26e21dfa00bcd7b019e06ac0d781b509d6028472386f50c9a0dec32f4015854e000c009861508da2404062864d26da13ac7234011a1e24d7c2d7400f819e103c01e83b70432087410a88230f0e3a3c3888f830cba1c4c0818439035e488c22c400d800e00fc024800300261204017800b000a185428d9335016a0004006800f0022047c0158219022e046c10a88231a3e349421484271f6a1c4c7c183d5100a3af2008c00300261204002800f016a000430a851b266a00544508c151822303c214842717da00440c58193002e06bc88540178e8a1e0c5a088331815004610d8f8d0e26004421c8f8300360f446dc40158006004c2408005001e005400b8b4d17f23bc451340178866181400180b50002185428d858b003a115c8ef83c5020204cc09a80171aae36e43ab875b0eaa11bc23987630cd244940f1830f003207ec2eb922d1b82430c15a864d075e2f8a00ec58b0866181400180b500021cd439787310ece19a43ab8017035606d409b91571aae36e41e2847303c600642eb82b5047a42dc8618be280330a740124017800613bc265846f23ce36e47398027128100565a38bf31de22882007c003016a003c5f58b3f1de22862007c11f005633d2006c0490006120401f80b50002001c017800b000a003410e89b113023bc44ac400d807e262c4b98ef11291002627f800c800b000c30a851b0012004c00284270852000c24080b5000200543ab87590d46005c0d7800f0b460a7400c40178e62109c214801f002e3af4720803d098604d48608459086e007200bc7310ec6005c71f813b008a03ec1db866f0ce21c3c38586bb0f0e0f2c87d90ea802f130c09a80e92182117400b8849076e213a00fcdb91b6e35ec0a083b7008a007408f8ac913c23bc4556401d96322b3442488a6802b000c05a8001002600142138429266a120400e800f002a13bc08084cb25ba1a6c8f38923010e0c2418782e303f6007c6dc8db71af600cc1db846f008a064c070828f16322b3442482211ecd007e09a80391c7e39047199393076e00a4338832b0e1611a401d83ca803b00042d1829d2442132c27781af0033006409b88b31c8100660008db9003e46fa00ac005084e10a499a800f09de00546dc8db71af60edc23783d109862c645668b1710921c4411081170f8d005600a81930986006458c8acd162e21241118127077e0f1c75e401988e2047c23790c115a62b4439a84ff2451005671f8e41027603ec01e83b70d4219c419587310e16477c1e4400f800a109c0d581af036a13ac8ab865b126a19348c8865f15d22bbc41e80b305360f1c1df8d7a8017000c0098049090200bc01f86150a3602d4003800f0996479c91085a3002a0014004819f0202006400584f080331d5c3ad87310cd200642ea91df0b162c5a00ad2411d5e009c73b800b9d7e36f47228ec1019600f409b800a801f000c0098049090200bc01f86150a3602d4003800f24820014004819f09da04043ab875b0e6219a400c91df22e2005458c8b13013e20cc78e8ac080332b2c5858b091606047c2c580190ba9005e00b90c1161643ac58440199c5a14dc7274017963243ac58b4015a3be2bd2007c003007e185428d8eaf001e000c2d18f3d004e02d473b80011d7e36f47228ec1053a032c0c283b70a6e208c20d400f80061204017803f000e18542ec800f26e21264762864d1d8d003e0098eaf019a003c09e8e76801f004c001803f1d5e03ac05e82db002a03941368e59008e139c00780a4802b00fc7878307061e17ec17882f3021e3abc0098003017a03ac07880af008e3cf401a82a70041001e0018049024a001c4d6400d8b1614f2003c0030032120400b860500a600b4318802f0696010c0248013000e00145678b29164e2c5400e82e509fe184421981fb0e5a0c3c39b8c92800f006402180490006001c61080311a71001e00c8053005a18c4001834b0902005c01786150a36004c021800718463034006801d1849003600180190696010c5f8861526e212641c48053016a07ec1838d97168a17ec1788efd05960b442cf800d24da0054980401d886643ac01d876905c61cdc8a6401b847e04d40d940078696001c10e8d1d023e35ec7228e3f1c82017c20785268033000c02180b500322bb45ef8c9d043a18ac000401980061564001862b000615540018019005a0dbc31880410732004c30a801d0a36120406e802f002e181400d80231b2e07ec026401b8006004c240801d003200b4020839905b602f407580471066006c5f8404d8002087461281071841008e4e68d3f1846224c68e40198006010c01182ef25ba3c3c02484810c2a013c2fc804d0d66006466b404d809a400434e880d214a02da00cc0230086016402086b3003208745f8404f8006004c17792dd1e1e01242408017005e185402681fb020217fc42684310d66116439a876719b633548758cd68093156400140238c56000a007c00f04160bbc1b58fd5009e004c00186150d6642b40a8802302ee087c04b40418082010c59440418006)) (q (ReplayFast.packedGroup 1 0x1240018481005e002c00286150a364cd405a80011c7e39046bd840f019e090411f8e331c3e0044718806d052a00649b684eb1c8e00240078e490a6e) (ReplayFast.packedGroup 0 0x6120c001862b000615540068007007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30079 : (runProg 6 (evenMask 217) (s30079,get4 s30079 0) p30079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h22 h28 h38 h52 h64 h76 h84 h90 h94 h100 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30079 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4927 u14 14) u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5467,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,(R Z4228 u22 22),Z288,Z288⟩,⟨(R Z1123 u94 94),(R (R Z5027 u14 14) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5602 u38 38),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3376,(R Z7494 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z440,(R Z4535 u38 38),Z440,Z440⟩,⟨(R u90 Z1317 90),(R (R Z5146 u38 38) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2512 57),Z5766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨Z705,(R (R Z4779 u22 22) u76 76),Z705,Z705⟩,⟨Z1582,(R (R Z5261 u22 22) u38 38),Z1582,Z1582⟩,⟨(R Z2770 u125 125),(R Z6758 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4102 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R Z4960 u14 14),Z932,Z932⟩,⟨(R u71 Z2019 71),Z5488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7207 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4335 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5047 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,Z5640,Z2339,Z2339⟩,⟨Z3433,(R (R Z7613 u99 99) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z506,(R Z4604 u107 107),Z506,Z506⟩,⟨Z1368,(R Z5166 u84 84),Z1368,Z1368⟩,⟨Z2566,(R Z5803 u107 107),Z2566,Z2566⟩,Z3670⟩,⟨⟨(R u71 Z745 71),(R Z4823 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5279 u22 22) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2821,(R (R Z6811 u68 68) u99 99),Z2821,Z2821⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4146 u38 38) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z4981 u14 14),Z976,Z976⟩,⟨(R u57 Z2102 57),(R Z5535 u38 38),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7250 u28 28) u99 99),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z334,Z4384,Z334,Z334⟩,⟨Z1202,(R (R Z5069 u22 22) u84 84),Z1202,Z1202⟩,⟨(R u126 Z2390 126),(R (R Z5719 u38 38) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4712,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1392,(R (R Z5213 u22 22) u107 107),Z1392,Z1392⟩,⟨(R u116 Z2643 116),Z5845,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3722⟩,⟨⟨Z787,(R Z4865 u76 76),Z787,Z787⟩,⟨(R u65 Z1704 65),(R Z5301 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2859 127),(R (R Z6847 u28 28) u68 68),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z3879⟩⟩,⟨⟨⟨Z162,(R Z4194 u22 22),Z162,Z162⟩,⟨Z1067,(R (R Z5009 u14 14) u38 38),Z1067,Z1067⟩,⟨(R u108 Z2166 108),Z5560,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3322,Z7412,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u84 84),(R Z5111 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u127 Z2437 127),(R Z5739 u38 38),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3550⟩,⟨⟨Z650,(R (R (R Z4751 u22 22) u76 76) u84 84),Z650,Z650⟩,⟨Z1487,(R Z5231 u22 22),Z1487,Z1487⟩,⟨Z2735,Z6175,Z2735,Z2735⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R (R Z4906 u14 14) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5437,Z1897,Z1897⟩,⟨(R u116 Z2911 116),Z6900,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4062 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R (R Z4931 u14 14) u22 22),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5471,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u57 Z3020 57),(R Z7100 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4242 u22 22),Z293,Z293⟩,⟨(R Z1128 u94 94),(R Z5032 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2302,(R Z5608 u107 107),Z2302,Z2302⟩,⟨Z3384,(R Z7531 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4548 u38 38),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5151 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2522 57),Z5775,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z4800 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),(R (R Z5265 u22 22) u38 38),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2777 62),(R Z6779 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4112 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z4964 u14 14),Z942,Z942⟩,⟨Z2050,Z5495,Z2050,Z2050⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7219 u98 98),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4344,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5052 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u125 125),Z5648,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R (R Z7689 u28 28) u98 98),Z3441,Z3441⟩⟩,⟨⟨Z519,(R Z4614 u107 107),Z519,Z519⟩,⟨Z1375,(R Z5173 u84 84),Z1375,Z1375⟩,⟨(R u116 Z2587 116),(R Z5814 u107 107),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3694⟩,⟨⟨(R u71 Z751 71),(R Z4835 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R Z5285 u22 22),Z1638,Z1638⟩,⟨Z2829,(R Z6817 u68 68),Z2829,Z2829⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4155 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4985 u14 14),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z5539 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3255 127),(R Z7256 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4394,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,(R (R Z5091 u38 38) u84 84),Z1207,Z1207⟩,⟨Z2396,(R Z5725 u38 38),Z2396,Z2396⟩,⟨Z3506,(R (R Z7818 u99 99) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4736 u14 14) u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1427,(R Z5217 u22 22),Z1427,Z1427⟩,⟨Z2652,Z5858,Z2652,Z2652⟩,Z3738⟩,⟨⟨Z799,(R Z4879 u76 76),Z799,Z799⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5307 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2866 127),Z6886,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4204 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R Z5014 u14 14),Z1074,Z1074⟩,⟨Z2200,Z5567,Z2200,Z2200⟩,⟨Z3335,(R Z7418 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z402 1),Z4448,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),(R Z5117 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2454,(R Z5745 u38 38),Z2454,Z2454⟩,Z3575⟩,⟨⟨Z682,(R (R (R Z4757 u38 38) u76 76) u84 84),Z682,Z682⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5237 u22 22),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2743,(R Z6409 u28 28),Z2743,Z2743⟩,Z3782⟩,⟨⟨(R u65 Z843 65),(R (R Z4911 u14 14) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5441,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6912 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4080 u14 14) u38 38),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z4935 u14 14) u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5476 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7183 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,Z4316,Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5037 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2320,(R Z5619 u107 107),Z2320,Z2320⟩,⟨Z3390,Z7587,Z3390,Z3390⟩⟩,⟨⟨(R u90 Z485 90),Z4570,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1341,(R Z5155 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2542 121),Z5786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R u7 Z722 7),(R Z4808 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),(R Z5270 u22 22),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2806 126),(R (R Z6786 u68 68) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z4971 u14 14),Z961,Z961⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5060 u22 22) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2354 62),(R Z5710 u38 38),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,(R (R Z7705 u98 98) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z545 u107 107),Z4658,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5184 u84 84),Z1379,Z1379⟩,⟨(R (R Z2611 u98 98) u122 122),Z5824,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3708⟩,⟨⟨Z775,(R (R Z4854 u38 38) u76 76),Z775,Z775⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5290 u22 22),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2838,(R (R Z6832 u68 68) u99 99),Z2838,Z2838⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u22 22),(R Z4989 u14 14),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2136,Z5545,Z2136,Z2136⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7275 u99 99),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5096 u84 84),Z1222,Z1222⟩,⟨Z2412,(R Z5729 u38 38),Z2412,Z2412⟩,Z3519⟩,⟨⟨Z631,(R (R Z4741 u14 14) u76 76),Z631,Z631⟩,⟨Z1449,(R Z5222 u22 22),Z1449,Z1449⟩,⟨(R u116 (R u100 Z2695 100) 116),Z5869,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3756⟩,⟨⟨(R Z806 u76 76),(R Z4890 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1787 u36 36),Z5421,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2878,Z6890,Z2878,Z2878⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4212 u22 22) u38 38),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5018 u14 14),Z1106,Z1106⟩,⟨Z2208,Z5573,Z2208,Z2208⟩,⟨Z3352,(R (R Z7445 u28 28) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),Z4460,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5124 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5754 u107 107),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3596⟩,⟨⟨Z691,(R (R Z4766 u76 76) u84 84),Z691,Z691⟩,⟨Z1553,(R Z5241 u22 22),Z1553,Z1553⟩,⟨Z2755,(R Z6737 u68 68),Z2755,Z2755⟩,Z3787⟩,⟨⟨(R u65 Z851 65),(R (R Z4915 u14 14) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z5457 u38 38),Z1914,Z1914⟩,⟨(R u57 Z2948 57),Z6968,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z4956 u14 14),Z922,Z922⟩,⟨(R u7 Z1995 7),Z5481,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z7197 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4328 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5042 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2330,Z5626,Z2330,Z2330⟩,⟨Z3425,(R Z7591 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z497,(R Z4590 u107 107),Z497,Z497⟩,⟨(R Z1364 u28 28),(R (R Z5160 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2550 121),(R Z5794 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩,⟨⟨(R u71 Z736 71),(R Z4818 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5274 u22 22),Z1606,Z1606⟩,⟨(R u126 Z2813 126),(R Z6806 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4136 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z4975 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2093 57),Z5513,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3190 62),Z7245,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4360,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R (R Z5065 u22 22) u84 84),Z1189,Z1189⟩,⟨(R u126 Z2382 126),(R Z5714 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R (R Z7734 u28 28) u99 99),Z3472,Z3472⟩⟩,⟨⟨Z557,Z4680,Z557,Z557⟩,⟨Z1388,(R Z5208 u22 22),Z1388,Z1388⟩,⟨(R Z2634 u52 52),Z5838,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3715⟩,⟨⟨(R Z779 u14 14),(R Z4861 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5295 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2851 u63 63),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z5005 u14 14) u38 38),Z1053,Z1053⟩,⟨(R Z2159 u44 44),(R Z5551 u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3317,(R (R Z7357 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),Z4416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R Z5104 u38 38) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2427 u63 63),(R Z5734 u38 38),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3545⟩,⟨⟨Z644,(R (R Z4746 u14 14) u76 76),Z644,Z644⟩,⟨Z1469,(R Z5227 u22 22),Z1469,Z1469⟩,⟨(R u116 (R u100 Z2706 100) 116),(R (R Z6003 u68 68) u99 99),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3760⟩,⟨⟨(R Z810 u76 76),(R Z4898 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R Z5432 u38 38),Z1871,Z1871⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6894 u99 99),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4220 u22 22) u107 107),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1114,(R (R Z5023 u14 14) u107 107),Z1114,Z1114⟩,⟨(R Z2213 u44 44),(R Z5598 u38 38),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3359,(R Z7450 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5141 u38 38) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2493 108),(R Z5759 u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3613⟩,⟨⟨(R Z701 u94 94),(R (R Z4774 u22 22) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1564,(R Z5245 u22 22),Z1564,Z1564⟩,⟨Z2764,(R Z6753 u68 68),Z2764,Z2764⟩,Z3803⟩,⟨⟨Z859,(R (R Z4922 u14 14) u22 22),Z859,Z859⟩,⟨Z1923,(R Z5461 u38 38),Z1923,Z1923⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4050 u14 14) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4928 u14 14) u22 22) u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5468,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7075 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,(R Z4234 u22 22),Z289,Z289⟩,⟨(R Z1124 u94 94),(R Z5029 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5604 u38 38),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3378,(R Z7512 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z444,(R Z4540 u38 38),Z444,Z444⟩,⟨(R u90 Z1322 90),(R (R Z5148 u84 84) u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2515 57),Z5769,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3618⟩,⟨⟨(R u7 Z707 7),(R (R Z4780 u22 22) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1583 127),(R (R Z5262 u22 22) u38 38),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2771 u125 125),(R (R Z6759 u68 68) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4103 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z4961 u14 14),Z935,Z935⟩,⟨(R u71 Z2023 71),Z5489,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7208 u99 99),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4338,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5048 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2342 u125 125),Z5641,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3434,(R Z7615 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z514,(R Z4608 u107 107),Z514,Z514⟩,⟨Z1369,(R Z5169 u84 84),Z1369,Z1369⟩,⟨(R Z2581 u52 52),(R Z5805 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3689⟩,⟨⟨(R u71 Z746 71),(R Z4828 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5281 u22 22) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2825,(R Z6812 u68 68),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R Z4982 u14 14) u107 107),Z982,Z982⟩,⟨Z2105,(R Z5536 u38 38),Z2105,Z2105⟩,⟨(R u126 Z3207 126),(R Z7251 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4386 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u22 22),(R (R Z5070 u22 22) u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u126 Z2391 126),(R (R Z5720 u38 38) u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R (R Z7754 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z599,Z4724,Z599,Z599⟩,⟨Z1393,(R Z5214 u22 22),Z1393,Z1393⟩,⟨(R u116 Z2644 116),Z5848,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3733⟩,⟨⟨Z788,(R (R Z4870 u76 76) u107 107),Z788,Z788⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5303 u22 22),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u127 Z2860 127),(R (R Z6848 u68 68) u98 98),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z3881⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4195 u22 22),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1070,(R (R Z5010 u14 14) u38 38),Z1070,Z1070⟩,⟨Z2169,Z5562,Z2169,Z2169⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z4438,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5112 u84 84),Z1235,Z1235⟩,⟨(R u127 Z2441 127),(R Z5740 u38 38),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3555⟩,⟨⟨Z651,(R (R Z4753 u76 76) u84 84),Z651,Z651⟩,⟨Z1490,(R Z5232 u22 22),Z1490,Z1490⟩,⟨Z2738,(R Z6193 u28 28),Z2738,Z2738⟩,Z3776⟩,⟨⟨(R u1 Z825 1),(R (R Z4907 u14 14) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,Z5438,Z1898,Z1898⟩,⟨(R u116 Z2917 116),Z6903,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4006 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4064 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z907 90),(R (R Z4932 u14 14) u22 22),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1977,(R Z5473 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7104,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R Z4244 u22 22),Z294,Z294⟩,⟨Z1129,(R Z5033 u14 14),Z1129,Z1129⟩,⟨Z2310,Z5611,Z2310,Z2310⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z472 90),(R Z4554 u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5152 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2535 121),Z5776,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R (R Z4802 u38 38) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R (R Z5266 u22 22) u38 38),Z1591,Z1591⟩,⟨(R u62 Z2783 62),(R Z6780 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R (R Z4968 u14 14) u38 38),Z943,Z943⟩,⟨(R (R Z2052 u36 36) u38 38),Z5496,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7220 u99 99),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5054 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u125 125),Z5650,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R (R Z7690 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4642,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1376,(R Z5175 u84 84),Z1376,Z1376⟩,⟨(R u116 Z2590 116),Z5817,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3696⟩,⟨⟨Z758,(R (R Z4849 u38 38) u76 76),Z758,Z758⟩,⟨Z1640,(R Z5286 u22 22),Z1640,Z1640⟩,⟨Z2831,(R Z6818 u68 68),Z2831,Z2831⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4156 u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4986 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z5540 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3256 127),(R Z7258 u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4400,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5092 u84 84),Z1210,Z1210⟩,⟨Z2401,(R Z5726 u38 38),Z2401,Z2401⟩,⟨Z3512,(R Z7820 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z625,(R (R Z4737 u14 14) u76 76),Z625,Z625⟩,⟨(R u90 Z1433 90),(R Z5218 u22 22),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2657,Z5860,Z2657,Z2657⟩,Z3739⟩,⟨⟨Z800,(R Z4883 u76 76),Z800,Z800⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5308 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2868 127),Z6887,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4209 u22 22) u38 38),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5015 u14 14),Z1075,Z1075⟩,⟨Z2204,Z5568,Z2204,Z2204⟩,⟨Z3337,Z7420,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z405 1),Z4450,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1256 u26 26),(R (R Z5118 u84 84) u107 107),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2463,(R Z5747 u38 38),Z2463,Z2463⟩,Z3579⟩,⟨⟨Z683,(R (R Z4762 u76 76) u84 84),Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5238 u22 22) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2744,(R Z6411 u28 28),Z2744,Z2744⟩,Z3783⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R Z5454 u38 38),Z1903,Z1903⟩,⟨(R u57 Z2943 57),(R Z6961 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z4952 u14 14),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z5477 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z7189,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4318,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5038 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2321,(R Z5621 u107 107),Z2321,Z2321⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z486 90),Z4578,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1358,(R (R Z5157 u84 84) u107 107),Z1358,Z1358⟩,⟨(R u121 Z2544 121),(R Z5790 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨(R u7 Z723 7),(R Z4810 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),(R Z5271 u22 22),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2807 126),(R Z6790 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4131 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z4972 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),Z5504,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3182 62),(R Z7238 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4354,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2360 62),(R Z5711 u38 38),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,(R Z7711 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z547,Z4662,Z547,Z547⟩,⟨Z1384,(R Z5185 u84 84),Z1384,Z1384⟩,⟨Z2613,Z5826,Z2613,Z2613⟩,Z3710⟩,⟨⟨Z776,(R (R Z4855 u38 38) u76 76),Z776,Z776⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5292 u22 22),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2848,(R Z6838 u68 68),Z2848,Z2848⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u22 22),(R (R Z5002 u14 14) u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2141,Z5546,Z2141,Z2141⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7284 u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4410,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5097 u84 84),Z1223,Z1223⟩,⟨Z2423,(R Z5730 u38 38),Z2423,Z2423⟩,Z3521⟩,⟨⟨Z632,(R (R Z4743 u14 14) u76 76),Z632,Z632⟩,⟨Z1450,(R (R Z5224 u22 22) u38 38),Z1450,Z1450⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z5963 u68 68),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3757⟩,⟨⟨(R Z807 u76 76),(R Z4891 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1788 u36 36),(R Z5422 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2888,(R Z6891 u28 28),Z2888,Z2888⟩,(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4214 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5019 u14 14),Z1108,Z1108⟩,⟨Z2209,Z5575,Z2209,Z2209⟩,⟨Z3353,(R (R Z7446 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5138 u38 38) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2481 108),(R Z5755 u107 107),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3609⟩,⟨⟨Z693,(R (R Z4769 u22 22) u76 76),Z693,Z693⟩,⟨Z1554,(R Z5242 u22 22),Z1554,Z1554⟩,⟨Z2757,(R (R Z6738 u28 28) u68 68),Z2757,Z2757⟩,Z3789⟩,⟨⟨(R u65 Z853 65),(R (R Z4917 u14 14) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z5458 u38 38),Z1919,Z1919⟩,⟨(R u121 Z2955 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4096 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4957 u14 14) u107 107),Z924,Z924⟩,⟨(R u7 Z1996 7),Z5482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7199,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z312 7),Z4330,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R Z5043 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,Z5629,Z2332,Z2332⟩,⟨Z3427,(R (R Z7592 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z499,(R Z4594 u107 107),Z499,Z499⟩,⟨(R Z1365 u28 28),(R (R Z5162 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2551 121),(R Z5796 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩,⟨⟨(R u71 Z739 71),(R Z4819 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1609,(R Z5275 u22 22),Z1609,Z1609⟩,⟨(R u126 Z2815 126),(R Z6807 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z4976 u14 14),Z969,Z969⟩,⟨(R u57 Z2095 57),(R Z5532 u38 38),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),Z7247,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4362,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R (R Z5066 u22 22) u84 84),Z1191,Z1191⟩,⟨(R u126 Z2384 126),(R Z5715 u38 38),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,(R Z7735 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4684,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1389,(R Z5209 u22 22),Z1389,Z1389⟩,⟨(R Z2635 u52 52),Z5839,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨(R Z780 u14 14),(R Z4862 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1668 1),(R Z5296 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 Z2853 127),(R (R Z6842 u28 28) u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5006 u14 14) u38 38),Z1054,Z1054⟩,⟨(R Z2160 u44 44),(R Z5553 u107 107),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),(R Z4426 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),(R Z5105 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u127 Z2430 127),(R Z5735 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3546⟩,⟨⟨Z646,(R (R Z4747 u14 14) u76 76),Z646,Z646⟩,⟨Z1470,(R Z5228 u22 22),Z1470,Z1470⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6019 u68 68),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3761⟩,⟨⟨Z811,(R Z4899 u76 76),Z811,Z811⟩,⟨(R Z1893 u38 38),Z5433,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6895,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4222 u22 22),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1115,(R (R Z5024 u14 14) u107 107),Z1115,Z1115⟩,⟨(R Z2214 u44 44),(R (R Z5599 u38 38) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3372,(R Z7452 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z4528 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5143 u38 38) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5761,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3614⟩,⟨⟨(R Z702 u94 94),(R (R Z4776 u22 22) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1578 u63 63),(R (R Z5258 u22 22) u38 38),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2766 u125 125),(R (R Z6754 u28 28) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3805⟩,⟨⟨Z864,(R (R Z4923 u14 14) u22 22),Z864,Z864⟩,⟨Z1959,(R Z5462 u38 38),Z1959,Z1959⟩,⟨(R u121 Z2962 121),(R Z7046 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4034 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4054 u14 14) u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),(R (R Z4929 u14 14) u22 22),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1974 u104 104),Z5469,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7079,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,(R Z4235 u22 22),Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z5030 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5605 u38 38),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3380,(R (R Z7526 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z455,(R Z4544 u38 38),Z455,Z455⟩,⟨(R u90 Z1328 90),(R Z5149 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2518 57),Z5770,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),(R (R Z4781 u22 22) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),(R (R Z5263 u22 22) u38 38),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2772,(R Z6761 u68 68),Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4108 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z4962 u14 14),Z938,Z938⟩,⟨(R (R Z2024 u99 99) u104 104),Z5491,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7210 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4340,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5049 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2344 u125 125),Z5644,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3437,(R Z7624 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z515,(R Z4610 u107 107),Z515,Z515⟩,⟨Z1372,(R Z5170 u84 84),Z1372,Z1372⟩,⟨(R Z2582 u52 52),(R Z5808 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R Z4833 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5282 u22 22) u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2826,(R (R Z6813 u68 68) u104 104),Z2826,Z2826⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4152 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4983 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z5537 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7252 u28 28) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u22 22),(R (R Z5071 u22 22) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u126 Z2393 126),(R (R Z5721 u38 38) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R (R Z7760 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z615,(R (R (R Z4733 u14 14) u76 76) u84 84),Z615,Z615⟩,⟨(R u90 Z1421 90),(R Z5215 u22 22),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u116 Z2646 116),Z5850,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3735⟩,⟨⟨Z794,(R Z4877 u76 76),Z794,Z794⟩,⟨Z1720,(R Z5304 u22 22),Z1720,Z1720⟩,⟨(R u127 Z2862 127),Z6884,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4196 u22 22),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1072,(R (R Z5012 u14 14) u107 107),Z1072,Z1072⟩,⟨(R u108 Z2175 108),Z5564,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,(R Z7415 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z395 1),Z4442,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R Z5113 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2443 127),(R Z5741 u38 38),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3572⟩,⟨⟨Z679,(R (R Z4754 u76 76) u84 84),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5233 u22 22),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2740,(R Z6195 u28 28),Z2740,Z2740⟩,Z3778⟩,⟨⟨(R u1 Z827 1),(R (R Z4908 u14 14) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,Z5439,Z1899,Z1899⟩,⟨(R (R Z2928 u104 104) u128 128),Z6906,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4008 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4070 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R (R Z4933 u14 14) u22 22),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1981 7),(R Z5474 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R Z4246 u22 22),Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5034 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2316,Z5612,Z2316,Z2316⟩,⟨Z3386,(R Z7578 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z476 90),Z4558,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5153 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2538 121),Z5777,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩,⟨⟨(R u7 Z719 7),(R (R Z4804 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),(R (R Z5268 u22 22) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2800 126),(R Z6782 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z4969 u14 14),Z956,Z956⟩,⟨(R (R Z2053 u36 36) u38 38),Z5497,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7222 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4348,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5058 u22 22) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2348,(R (R Z5708 u38 38) u107 107),Z2348,Z2348⟩,⟨Z3445,(R Z7691 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4650,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1377,(R Z5178 u84 84),Z1377,Z1377⟩,⟨Z2593,Z5818,Z2593,Z2593⟩,Z3706⟩,⟨⟨Z764,(R (R Z4852 u38 38) u76 76),Z764,Z764⟩,⟨Z1649,(R Z5288 u22 22),Z1649,Z1649⟩,⟨Z2832,(R (R Z6822 u68 68) u99 99),Z2832,Z2832⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4158 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z4987 u14 14),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z5542 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3257 127),(R (R Z7267 u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R (R Z5093 u84 84) u107 107),Z1212,Z1212⟩,⟨Z2402,(R Z5727 u38 38),Z2402,Z2402⟩,⟨Z3515,(R Z7834 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z628,(R (R Z4738 u14 14) u76 76),Z628,Z628⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5219 u22 22),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2665 u99 99),Z5864,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3750⟩,⟨⟨Z804,(R Z4884 u76 76),Z804,Z804⟩,⟨Z1779,(R Z5310 u22 22),Z1779,Z1779⟩,⟨(R u127 Z2869 127),Z6888,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4210 u22 22) u38 38),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5016 u14 14),Z1103,Z1103⟩,⟨Z2206,Z5569,Z2206,Z2206⟩,⟨Z3339,(R Z7437 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),Z4454,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5120 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5748 u38 38),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3589⟩,⟨⟨Z685,(R (R Z4764 u76 76) u84 84),Z685,Z685⟩,⟨(R Z1499 u125 125),(R Z5239 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2748,(R Z6713 u68 68),Z2748,Z2748⟩,Z3784⟩,⟨⟨(R u65 Z847 65),(R (R Z4913 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R (R Z5455 u38 38) u107 107),Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z6962,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4086 u14 14) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z919,(R Z4953 u14 14),Z919,Z919⟩,⟨(R u7 Z1990 7),(R Z5478 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7192 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4326 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5039 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2323,(R Z5622 u107 107),Z2323,Z2323⟩,⟨Z3415,(R (R Z7589 u28 28) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z488 u76 76),Z4580,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1362 u28 28),(R (R Z5158 u84 84) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u7 Z725 7),(R (R Z4815 u38 38) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),(R Z5272 u22 22),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2809 126),(R Z6793 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z4973 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),Z5506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3183 62),(R Z7241 u99 99),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4356,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5063 u22 22) u84 84),Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z5712 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R (R Z7713 u99 99) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨Z1385,(R Z5188 u84 84),Z1385,Z1385⟩,⟨Z2629,Z5830,Z2629,Z2629⟩,Z3712⟩,⟨⟨Z777,(R (R Z4856 u38 38) u76 76),Z777,Z777⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5293 u22 22),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2849 u63 63),(R (R Z6839 u28 28) u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z5003 u14 14) u38 38) u107 107),Z1049,Z1049⟩,⟨Z2154,Z5548,Z2154,Z2154⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7286 u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4412,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5099 u84 84),Z1224,Z1224⟩,⟨(R Z2425 u63 63),(R Z5732 u38 38),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3524⟩,⟨⟨Z635,(R (R Z4744 u14 14) u76 76),Z635,Z635⟩,⟨Z1458,(R Z5225 u22 22),Z1458,Z1458⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z5971 u68 68),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3758⟩,⟨⟨Z808,(R Z4892 u76 76),Z808,Z808⟩,⟨(R Z1790 u36 36),Z5425,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6892,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4216 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z5021 u14 14) u107 107),Z1109,Z1109⟩,⟨(R Z2210 u44 44),Z5577,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,(R Z7447 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R Z4514 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2484,(R Z5756 u107 107),Z2484,Z2484⟩,Z3610⟩,⟨⟨Z696,(R (R Z4770 u22 22) u76 76),Z696,Z696⟩,⟨Z1556,(R Z5243 u22 22),Z1556,Z1556⟩,⟨Z2758,(R Z6745 u68 68),Z2758,Z2758⟩,Z3792⟩,⟨⟨(R u65 Z854 65),(R (R Z4918 u14 14) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,(R Z5459 u38 38),Z1920,Z1920⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z4958 u14 14),Z926,Z926⟩,⟨(R u7 Z1997 7),Z5484,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7202,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4332,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5044 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,Z5633,Z2334,Z2334⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z500,(R Z4598 u107 107),Z500,Z500⟩,⟨(R Z1366 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2556,(R Z5797 u107 107),Z2556,Z2556⟩,Z3663⟩,⟨⟨(R u71 Z740 71),(R Z4820 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5277 u22 22) u107 107),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R (R Z6808 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4139 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z4977 u14 14),Z971,Z971⟩,⟨(R u57 Z2099 57),(R (R Z5533 u38 38) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3192 62),(R Z7248 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,(R (R Z5067 u22 22) u84 84),Z1200,Z1200⟩,⟨(R u126 Z2386 126),(R (R Z5717 u38 38) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4698,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5211 u22 22) u38 38),Z1390,Z1390⟩,⟨(R Z2637 u52 52),Z5841,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3718⟩,⟨⟨(R Z782 u14 14),(R Z4863 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5299 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2854,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2854,Z2854⟩,Z3877⟩⟩,⟨⟨⟨Z155,(R Z4180 u84 84),Z155,Z155⟩,⟨Z1058,(R (R Z5007 u14 14) u38 38),Z1058,Z1058⟩,⟨(R Z2162 u44 44),(R Z5555 u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3319,Z7400,Z3319,Z3319⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4430,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1231 u84 84),(R Z5107 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2431,(R Z5736 u38 38),Z2431,Z2431⟩,Z3547⟩,⟨⟨Z647,(R (R Z4748 u14 14) u76 76),Z647,Z647⟩,⟨Z1484,(R Z5229 u22 22),Z1484,Z1484⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6029,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R Z4901 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u38 38),(R Z5434 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2905 116),(R Z6896 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4224 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1118,(R (R Z5025 u14 14) u107 107),Z1118,Z1118⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5600 u38 38),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4532 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5144 u38 38) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z5762,Z2507,Z2507⟩,Z3615⟩,⟨⟨(R Z703 u94 94),(R (R Z4777 u22 22) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u63 63),(R (R (R Z5259 u22 22) u38 38) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2767 u125 125),(R (R Z6756 u68 68) u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3806⟩,⟨⟨Z868,(R (R Z4924 u14 14) u22 22),Z868,Z868⟩,⟨Z1960,Z5465,Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z7050,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u14 14) u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R Z4930 u14 14) u22 22),Z897,Z897⟩,⟨(R Z1975 u98 98),Z5470,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4238 u22 22),Z292,Z292⟩,⟨(R Z1127 u94 94),(R Z5031 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,(R Z5606 u38 38),Z2295,Z2295⟩,⟨Z3382,(R Z7528 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4546 u38 38),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5150 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2521 57),Z5774,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩,⟨⟨(R u7 Z713 7),(R (R Z4782 u22 22) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),(R (R Z5264 u22 22) u38 38),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2774 62),(R Z6763 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4110 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z4963 u14 14),Z940,Z940⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7217 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5051 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2345 u125 125),Z5645,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3439,(R (R Z7647 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z518,(R Z4612 u107 107),Z518,Z518⟩,⟨Z1373,(R Z5172 u84 84),Z1373,Z1373⟩,⟨(R Z2586 u52 52),(R Z5809 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z4834 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R (R Z5283 u22 22) u107 107),Z1637,Z1637⟩,⟨Z2828,(R Z6815 u68 68),Z2828,Z2828⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4984 u14 14),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z5538 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3254 127),(R Z7254 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u22 22),(R Z5089 u84 84),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u126 Z2394 126),(R (R Z5723 u38 38) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R (R Z7762 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u90 Z1424 90),(R Z5216 u22 22),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 Z2648 116),Z5855,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3737⟩,⟨⟨Z798,(R Z4878 u76 76),Z798,Z798⟩,⟨Z1732,(R Z5305 u22 22),Z1732,Z1732⟩,⟨(R u127 Z2865 127),Z6885,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z3915⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4202 u22 22),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1073,(R Z5013 u14 14),Z1073,Z1073⟩,⟨(R (R Z2187 u98 98) u122 122),Z5566,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3328,(R Z7416 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),Z4446,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5116 u38 38) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2449 u107 107),(R Z5743 u38 38),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3574⟩,⟨⟨Z680,(R (R Z4755 u76 76) u84 84),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5236 u22 22) u38 38),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2741,(R Z6215 u104 104),Z2741,Z2741⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z5440,Z1900,Z1900⟩,⟨(R u57 Z2938 57),(R Z6907 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4078 u14 14) u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R (R Z4934 u14 14) u22 22),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1984 7),(R Z5475 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7134 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R Z4248 u22 22),Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z5036 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2318,(R Z5618 u107 107),Z2318,Z2318⟩,⟨Z3388,(R Z7581 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z483 90),Z4566,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5154 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2541 121),Z5779,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),(R Z5269 u22 22),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2803 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4122 u22 22) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z4970 u14 14) u107 107),Z958,Z958⟩,⟨(R Z2055 u36 36),Z5501,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7224,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5059 u22 22) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2351 62),(R Z5709 u38 38),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,(R (R Z7692 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4654,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1378,(R Z5180 u84 84),Z1378,Z1378⟩,⟨(R u116 Z2599 116),Z5823,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3707⟩,⟨⟨Z765,(R (R Z4853 u38 38) u76 76),Z765,Z765⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5289 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2837,(R (R Z6829 u28 28) u68 68),Z2837,Z2837⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨Z1041,(R Z4988 u14 14),Z1041,Z1041⟩,⟨(R Z2131 u107 107),Z5543,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7273 u99 99) u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4406,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,(R Z5095 u84 84),Z1217,Z1217⟩,⟨Z2408,(R Z5728 u38 38),Z2408,Z2408⟩,Z3517⟩,⟨⟨Z629,(R (R (R Z4740 u14 14) u38 38) u76 76),Z629,Z629⟩,⟨Z1447,(R Z5220 u22 22),Z1447,Z1447⟩,⟨(R u116 Z2693 116),Z5866,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3753⟩,⟨⟨(R Z805 u76 76),(R Z4889 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1782,(R Z5420 u38 38),Z1782,Z1782⟩,⟨Z2874,Z6889,Z2874,Z2874⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4211 u22 22) u38 38),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5017 u14 14),Z1105,Z1105⟩,⟨Z2207,Z5572,Z2207,Z2207⟩,⟨Z3351,(R Z7444 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4458,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5121 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5750 u38 38),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3591⟩,⟨⟨Z689,(R (R Z4765 u76 76) u84 84),Z689,Z689⟩,⟨(R u62 Z1504 62),(R Z5240 u22 22),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2749,(R Z6735 u68 68),Z2749,Z2749⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R (R Z4914 u14 14) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,(R Z5456 u38 38),Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z6964 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4090 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4955 u14 14) u38 38),Z921,Z921⟩,⟨(R u7 Z1992 7),(R Z5479 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7195 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4327 u38 38),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5040 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2325,Z5625,Z2325,Z2325⟩,⟨Z3422,(R (R Z7590 u28 28) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z496,Z4582,Z496,Z496⟩,⟨(R Z1363 u28 28),(R (R Z5159 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),(R Z5793 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R u71 Z733 71),(R Z4816 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5273 u22 22),Z1600,Z1600⟩,⟨(R u126 Z2812 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4134 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z4974 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2091 57),Z5511,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3189 62),(R Z7243 u104 104),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4358,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1187,(R (R (R Z5064 u22 22) u84 84) u107 107),Z1187,Z1187⟩,⟨(R u126 Z2380 126),(R Z5713 u38 38),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z7717 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z551,Z4674,Z551,Z551⟩,⟨Z1387,(R Z5190 u84 84),Z1387,Z1387⟩,⟨Z2632,Z5833,Z2632,Z2632⟩,Z3713⟩,⟨⟨Z778,(R (R Z4857 u38 38) u76 76),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5294 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2850 u63 63),(R (R (R Z6840 u28 28) u68 68) u98 98),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5004 u14 14) u38 38),Z1051,Z1051⟩,⟨(R Z2157 u44 44),Z5549,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7322 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4414,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5100 u84 84),Z1228,Z1228⟩,⟨(R Z2426 u63 63),(R Z5733 u38 38),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3525⟩,⟨⟨Z641,(R (R Z4745 u14 14) u76 76),Z641,Z641⟩,⟨Z1461,(R (R Z5226 u22 22) u107 107),Z1461,Z1461⟩,⟨(R u116 (R u100 Z2704 100) 116),(R (R Z5991 u28 28) u68 68),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3759⟩,⟨⟨(R Z809 u76 76),(R Z4894 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,Z5427,Z1791,Z1791⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6893 u98 98),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4218 u22 22) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z5022 u14 14) u107 107),Z1112,Z1112⟩,⟨(R Z2212 u44 44),Z5582,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,(R (R Z7448 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R Z4522 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5140 u38 38) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2487 108),(R Z5757 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3611⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4773 u22 22) u38 38) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1559,(R Z5244 u22 22),Z1559,Z1559⟩,⟨Z2761,(R Z6751 u68 68),Z2761,Z2761⟩,Z3801⟩,⟨⟨(R u65 Z856 65),(R (R Z4919 u14 14) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R Z5460 u38 38),Z1921,Z1921⟩,⟨(R u121 Z2957 121),Z7042,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R Z4959 u14 14),Z930,Z930⟩,⟨(R u71 Z2018 71),Z5486,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7205 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4334 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5045 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,Z5638,Z2336,Z2336⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z503,(R Z4602 u107 107),Z503,Z503⟩,⟨Z1367,(R Z5165 u84 84),Z1367,Z1367⟩,⟨Z2560,(R Z5802 u107 107),Z2560,Z2560⟩,Z3665⟩,⟨⟨(R u71 Z742 71),(R Z4822 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5278 u22 22) u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2818 126),(R (R Z6810 u68 68) u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4140 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z4980 u14 14) u38 38),Z973,Z973⟩,⟨(R u57 Z2100 57),(R Z5534 u38 38),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3193 62),(R (R Z7249 u28 28) u98 98),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4380 u38 38),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,(R (R Z5068 u22 22) u84 84),Z1201,Z1201⟩,⟨(R u126 Z2388 126),(R (R Z5718 u38 38) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4700,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,(R Z5212 u22 22),Z1391,Z1391⟩,⟨(R u116 Z2640 116),Z5844,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3719⟩,⟨⟨Z783,(R Z4864 u76 76),Z783,Z783⟩,⟨(R u65 Z1703 65),(R Z5300 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2856 127),(R (R Z6845 u28 28) u68 68),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R Z4182 u84 84),Z158,Z158⟩,⟨Z1062,(R (R Z5008 u14 14) u38 38),Z1062,Z1062⟩,⟨(R u108 Z2163 108),Z5559,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3321,(R Z7401 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z387,Z4432,Z387,Z387⟩,⟨(R Z1233 u84 84),(R Z5108 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u127 Z2435 127),(R Z5738 u38 38),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3548⟩,⟨⟨Z649,(R (R Z4749 u14 14) u76 76),Z649,Z649⟩,⟨Z1485,(R Z5230 u22 22),Z1485,Z1485⟩,⟨Z2719,Z6031,Z2719,Z2719⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1895 u38 38),Z5436,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2908,Z6898,Z2908,Z2908⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4226 u22 22),Z287,Z287⟩,⟨Z1121,(R (R Z5026 u14 14) u107 107),Z1121,Z1121⟩,⟨(R u108 Z2280 108),(R Z5601 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,(R Z7493 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z436,(R Z4534 u38 38),Z436,Z436⟩,⟨(R u90 Z1316 90),(R (R Z5145 u38 38) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2509 57),Z5764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R Z704 u94 94),(R (R Z4778 u22 22) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1580,(R (R Z5260 u22 22) u38 38),Z1580,Z1580⟩,⟨(R Z2769 u125 125),(R (R Z6757 u68 68) u99 99),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3808⟩,⟨⟨Z880,(R (R (R Z4926 u14 14) u22 22) u38 38),Z880,Z880⟩,⟨(R (R Z1971 u98 98) u104 104),Z5466,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7069,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4038 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30079 ok30079)
