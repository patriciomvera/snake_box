import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s38753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 828759099599880230) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1117009265149542484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8634103141776224976940) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 101165808132128) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 112162400288792) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 8265006138411358617658) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 8191120055436793167880) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 123154631229480) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 900814488306286632) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916693) (lf 9150539929242110165056) (lf 14295916693) (lf 14295916693)) (node (lf 7986798647) (lf 891813890684928012) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 1116994971229945914) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1080989262411497512) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 1053967670821339236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 8191075027137100775446) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204359) (lf 3260753) (lf 7305703380186586021930) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1080987063388209163) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 7822284278442500816950) (lf 13490495625) (lf 13490495625)) (node (lf 15504023753) (lf 828739306377019400) (lf 15504023753) (lf 15504023753))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416572945) (lf 1053944574500093976) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 1008918479200059450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058031) (lf 7305793433487435923464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704425477) (lf 1008900883859898412) (lf 5704425477) (lf 5704425477)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 122059885166742) (lf 8855473088855513284672) (lf 122059885166742) (lf 122059885166742)) (node (lf 14020074998952721350716) (lf 828747003763834900) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14966579351) (lf 1053947875249963072) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 9150404810258172526636) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7453376400973216923670) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 8781532981377116962864) (lf 9463472261)) (node (lf 26941055131661) (lf 1117019160754192486) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 1026932877441138742) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 8191020976244990836744) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 123154362793995) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 1035937872303685656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724066449) (lf 8634085135074296856634) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 828743704692031500) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143619768329) (lf 981884783653765174) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575931) (lf 1080969471201902632) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961290) (lf 8486457146985404858440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 105563922088080) (lf 1035937874518523976) (lf 105563922088080) (lf 105563922088080)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 8855491117547673960538) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 828759098794573850) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3424615) (lf 8191237178713918963774) (lf 1237127)) (node (lf 3288719403) (lf 125351036780568) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 8634085132875273601078) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 6125039683181291503624) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 123154631229464) (lf 3288604689) (lf 3288604689)) (node (lf 1515699) (lf 1035951066443415576) (lf 1515699) (lf 1515699)) (node (lf 14698586323) (lf 8486403099391829803072) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 828747003226963980) (lf 1007715) (lf 1007715))) (node (node (lf 2214813717) (lf 112162669420602) (lf 2214813717) (lf 2214813717)) (node (lf 11732412989545260630046) (lf 981901273039798312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321755) (lf 8634103157169387765832) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7453376399873705295892) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 131955086647408) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 1053954474534322220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 9150639029324633423974) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 7453277327278972731424) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 882806693175001126) (lf 155659)) (node (lf 127005875298467) (lf 1053962168901124186) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 9150620983040286703660) (lf 13490512069) (lf 13490512069)) (node (lf 15504007367) (lf 101166210834470) (lf 15504007367) (lf 15504007367))) (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1026920777309929496) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 7674638242969750470664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 128652189450280) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1053936877918584872) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295802005) (lf 8855419045659984740416) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161204) (lf 7674737324360576057356) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596059) (lf 954868683179196480) (lf 6375596059) (lf 6375596059)) (node (lf 11806208975238779502624) (lf 1117024657037197352) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321435) (lf 1117019165116268646) (lf 15101321435) (lf 15101321435)) (node (lf 3293467) (lf 7674593214670058078230) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3391829) (lf 909828291207708714) (lf 1335435)) (node (lf 102816082665643) (lf 1035953265466703883) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399305) (lf 8855301946572114755638) (lf 14027399305) (lf 14027399305)) (node (lf 16712081637) (lf 8190984947447971807240) (lf 16712081637) (lf 16712081637))) (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 954868679756480536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 1117004870257147962) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 8781532959386884407304) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558232961156) (lf 1053936880133685292) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 981886979388424232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843401) (lf 9150666030031676768320) (lf 1843401) (lf 1843401)) (node (lf 1949918) (lf 7674539170375017906196) (lf 1949918) (lf 1949918))) (node (node (lf 4362346527) (lf 1116998269764829248) (lf 4362346527) (lf 4362346527)) (node (lf 6644359235) (lf 8043618180232095678508) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457348640) (lf 9150621005030519259220) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375401) (lf 6272613645666841002010) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 936853188446388286) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 1117021359777448042) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8634058124478226456714) (lf 1117004869988712502) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288167125515646877738) (lf 828744803935240200) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 94567328481304) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 123158993305624) (lf 3959873587) (lf 3959873587)) (node (lf 132505178546321) (lf 9150611983537613340730) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507191877809) (lf 7453151215494289850380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261025489527668744) (lf 1026920779927552054) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 532541) (lf 1008916274136809512) (lf 532541) (lf 532541)) (node (lf 122610379350227) (lf 8265123239698251857992) (lf 122610379350227) (lf 122610379350227)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079184) (lf 1080973870792310856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953868501719538221060) (lf 9150449846254446313516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778806339) (lf 8855464099248444571744) (lf 6778806339) (lf 6778806339)) (node (lf 3260721) (lf 7674737332057157451802) (lf 3260721) (lf 3260721)))) (node (node (node (lf 22541666164741) (lf 3391851) (lf 22541666164741) (lf 22541666164741)) (node (lf 3154468903) (lf 819749693805658136) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 8634103147273783115830) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 7231844327605877866504) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 128651921014808) (lf 10805715085) (lf 10805715085)) (node (lf 12349489300) (lf 1035953265466703896) (lf 12349489300) (lf 12349489300)) (node (lf 1728707) (lf 954875284074168384) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 7674539165976971395084) (lf 811059) (lf 811059))) (node (node (lf 1812111373) (lf 1008908580172857402) (lf 1812111373) (lf 1812111373)) (node (lf 12953575607) (lf 1080980466318344232) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 8855473093253559795784) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 1417349) (lf 981901276059746388) (lf 1417349) (lf 1417349)) (node (lf 56630151028807) (lf 8265096202707324796972) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426180) (lf 666607519896076296) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 882806692772347936) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 999900283486847014) (lf 548883)) (node (lf 1035927981531652230) (lf 1117012563684425818) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 7379535399074901999670) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 855780694075883568) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 62125695688745) (lf 864793387331960856) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966989007) (lf 8265042167208377647162) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 882806691161735176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 819749699509993516) (lf 12013723795) (lf 12013723795)) (node (lf 828762948696850582) (lf 112162400288808) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728663) (lf 8634085138372831739968) (lf 1728663) (lf 1728663)) (node (lf 1007707) (lf 828744804740546580) (lf 1007707) (lf 1007707))) (node (node (lf 10805829787) (lf 1008911876090232843) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 918834391084875820) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 8265123246295321624660) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 8781442895090918227990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3539285) (lf 855785096081817648) (lf 1597603)) (node (lf 129205167022243) (lf 1117018060974129252) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175256455500754599946) (lf 8043681236124437119030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355549855972) (lf 6124985639985762959368) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 1053947873035026456) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540187664) (lf 9150539925943575281722) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8855513644349823500462) (lf 8191264170624869285896) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256524826167014998022) (lf 1116987274916986924) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1053944574500093992) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950549) (lf 1026932878649098312) (lf 16711950549) (lf 16711950549)) (node (lf 15973728446) (lf 7010483405318030360596) (lf 15973728446) (lf 15973728446))) (node (node (lf 4362346521) (lf 112163608944712) (lf 4362346521) (lf 4362346521)) (node (lf 14161584323) (lf 8633913990591875072044) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 8412724223781565628506) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 7305631313796454940698) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 1071964475802632260) (lf 13221666949)) (node (lf 11611234445) (lf 100059182333976) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323595) (lf 8486457137089800208438) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962059) (lf 8191029983444245594120) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 105562176487448) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 1008922871206674456) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 8855491099955487916090) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919390896) (lf 5682272791614206427148) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738740763) (lf 1053942375476805643) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 1080973869248479272) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 8855419050058031251528) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 1117002668079775816) (lf 1368227) (lf 1368227)) (node (lf 117111747289283) (lf 8265042159511796252716) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 9150621011627589025888) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7674593220167616217120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3539307) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468967) (lf 112161729118232) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 9150620988537844842550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177963) (lf 828753600028393480) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 136348770959384) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1053968763756265496) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1053954475876499520) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 7231844329804901122060) (lf 1859763) (lf 1859763))) (node (node (lf 6241394701) (lf 1026922976333217803) (lf 6241394701) (lf 6241394701)) (node (lf 105015911309471) (lf 1080983764853276712) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 1008922878454530132) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 1008922871206674443) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 9150539918246993887276) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789637) (lf 936830094205911060) (lf 15369789637) (lf 15369789637)) (node (lf 3506497) (lf 1071957877122252832) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8191237165519779430438) (lf 1138821)) (node (lf 162730472685576) (lf 1035951066443415563) (lf 162730472685576) (lf 162730472685576)) (node (lf 13490512009) (lf 8633913996089433210934) (lf 13490512009) (lf 13490512009)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 981886979388424216) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714443) (lf 8855337977568157040698) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 999900281473581064) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 112161729896492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1026920777309929512) (lf 16711622839) (lf 16711622839)) (node (lf 14967005383) (lf 8634103152771341254720) (lf 14967005383) (lf 14967005383)) (node (lf 1007677) (lf 8191029990041315360788) (lf 1007677) (lf 1007677))) (node (node (lf 10671579287) (lf 1026926277485690944) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272032) (lf 8412535047308448284716) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827035) (lf 8412724220483030745172) (lf 1827035) (lf 1827035)) (node (lf 3244321) (lf 936849887629803542) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 7305766433879904206896) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 1080990363466727526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 8633977046484216512566) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549839560) (lf 7231790284410349322248) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1433745) (lf 100064886702087) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 954873077803057176) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 8855419042361449857082) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662171728) (lf 5903624713299868942348) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282159251) (lf 112162400985142) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454618) (lf 954868679756480552) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 1117004871196672072) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 8191075026037589147668) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 981894679258415176) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 918839888643096620) (lf 15235342531) (lf 15235342531)) (node (lf 15101305041) (lf 9150612001129799385178) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 6494019610548032061466) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3506533) (lf 1071965575314260038) (lf 188423)) (node (lf 130304007577741) (lf 13690535960) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 8634058111277509328950) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458690250) (lf 7010456377123196321800) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 116557292929048) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1008926169741606936) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 7305586270103599759372) (lf 1007735) (lf 1007735))) (node (node (lf 981871590588432522) (lf 1116992772206690358) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148527) (lf 126457528238120) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 8634085142770878251080) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 7453367392674450538516) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 123158993657952) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 8855337969871575646252) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 8855491123045232099428) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 7305676353091263610912) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819243183) (lf 1080958476085461016) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7379562422871689527354) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 8191102041038283653128) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 109960223064104) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1117024657037197336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509879316) (lf 8265096213702441074752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958565) (lf 7305658327697637818380) (lf 958565) (lf 958565))) (node (node (lf 10478164998020239884300) (lf 1035930178205564986) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12819292335) (lf 1053965465221333032) (lf 12819292335) (lf 12819292335)) (node (lf 1008927827197329612) (lf 1026940575498928218) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 56628540153895) (lf 1035944469373550603) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 8634085127377715462188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 765696606900404250) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 8191237162221244547104) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7453277330577507614758) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1008926172358901850) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 8855464070661142249516) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 101165808181280) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3457393) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 954863182198259736) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8412580091001303466042) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 828759097586614280) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 125353386082344) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 112161729118248) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330785941) (lf 8265123235300205346880) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 936849886958714892) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 1116994971498381370) (lf 6375612447) (lf 6375612447)) (node (lf 11806208975238779502624) (lf 1117018059967332392) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12913153249393756454942) (lf 1080989268585611364) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3293521) (lf 8781442906086034505770) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8265006136212335362102) (lf 13490495625) (lf 13490495625)) (node (lf 16712081639) (lf 7231754255613330292744) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446953) (lf 1080966172666970136) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1026932877709574202) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7453367386077380771848) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981044251920580612) (lf 1035922481355735084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 864793387331960872) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843413) (lf 9150620994035402981440) (lf 1843413) (lf 1843413)) (node (lf 1941725) (lf 7010456383720266088468) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 1080969472745799744) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 7084387488397454164012) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 8634103163766457532500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7674737329858134196246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7674737344151785357360) (lf 10000343173)) (node (lf 33538124898317) (lf 1080992562489983082) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314768067) (lf 1035940076695896118) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609034) (lf 8781316786604770230280) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 136348502523915) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 1053952271081603096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353741) (lf 8855446063959214129210) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 7010429357724455305228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 1008906381149601846) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124077) (lf 1116998268757737512) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 8634031099575349706824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 8191102047635353419796) (lf 3482023) (lf 3482023))) (node (node (lf 123156108132496) (lf 1053952273028038728) (lf 123156108132496) (lf 123156108132496)) (node (lf 55531042021443) (lf 8486367059599694495788) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 9150639022727563657306) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 936849887898239002) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3457383) (lf 7674737351848366751806) (lf 1368199)) (node (lf 3288719399) (lf 128649974317080) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 8855446061760190873654) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 6493974564656153624584) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 125353386082328) (lf 5436088337) (lf 5436088337)) (node (lf 12416606357) (lf 1053965465221333016) (lf 12416606357) (lf 12416606357)) (node (lf 14295916739) (lf 8633977051981774651456) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 7010456379322219577356) (lf 1007699) (lf 1007699))) (node (node (lf 2214813709) (lf 954865384644313146) (lf 2214813709) (lf 2214813709)) (node (lf 106115691405495) (lf 1008922871206674472) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241869909) (lf 8855464086054305038408) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7674737328758622568468) (lf 3211535) (lf 3211535))) (node (node (lf 1417379) (lf 131955086680176) (lf 1417379) (lf 1417379)) (node (lf 8412670170696942895236) (lf 1080976072298594348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 9150666050922397696102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 7674638256163890004000) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3424585) (lf 891813892429758502) (lf 286731)) (node (lf 819750800901554310) (lf 1080983766396960858) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 8855491092258906521644) (lf 13490512069) (lf 13490512069)) (node (lf 15504007335) (lf 101166479269930) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155211) (lf 3424627) (lf 1155211) (lf 1155211)) (node (lf 26941189365801) (lf 1053942375476805656) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 918844287629197370) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 8191147077034557440008) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 131950455947304) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1116987273641295912) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 9150566950839874437184) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 25233924212) (lf 5682272796012252938260) (lf 25233924212) (lf 25233924212))) (node (node (lf 4228112407) (lf 981890280943468608) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 6863008545114027376684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195727) (lf 1080992567120494698) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 8191102048734865047574) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3424597) (lf 936849888971980842) (lf 1597579)) (node (lf 102815948431523) (lf 1053967666459263076) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646729) (lf 9150449851752004452406) (lf 1646729) (lf 1646729)) (node (lf 16175112393) (lf 5534689829625983565832) (lf 16175112393) (lf 16175112393))) (node (node (lf 253963) (lf 3441021) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 981890277923356696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750363153) (lf 8265096210403906191418) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 7674737322161552801800) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238247673875) (lf 1080958477629521964) (lf 30238247673875) (lf 30238247673875)) (node (lf 94905178115550791936065562) (lf 1008908577555300392) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2040033) (lf 954875284611039304) (lf 2040033) (lf 2040033)) (node (lf 1949886) (lf 6125039689778361270292) (lf 1949886) (lf 1949886))) (node (node (lf 6509830175) (lf 1116998268757737483) (lf 6509830175) (lf 6509830175)) (node (lf 6644392003) (lf 8264979109117012951084) (lf 6644392003) (lf 6644392003)) (node (lf 12986944728738600452128) (lf 8855491114249139077204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408169) (lf 828750302701420570) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155205) (lf 3440993) (lf 891820490707484740) (lf 1155205)) (node (lf 11068532865974057410572) (lf 1117024658043895920) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8634058124478159274122) (lf 8043735279319965663286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176132714901618730) (lf 7231799291609604079624) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695903) (lf 100064618266648) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 125358016593944) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 8634112156672061128762) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 7674512144379207122956) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 1026930672914726952) (lf 499757) (lf 499757)) (node (lf 122610379350219) (lf 8412697192288196706376) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 7305703368091958116372) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531856) (lf 1080973869248479243) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940559313576148996) (lf 918844286689673260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 828753601639006240) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3441003) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243499) (lf 837764092583575576) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 8855464076158700388406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 7305631303900850290696) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 128652189450264) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1053967664244621336) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 981896881838440512) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 6241345557) (lf 1008908580441292858) (lf 6241345557) (lf 6241345557)) (node (lf 12953575599) (lf 1117009263874179112) (lf 12953575599) (lf 12953575599)) (node (lf 761941) (lf 8855491107652069310536) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223))) (node (node (lf 1876141) (lf 981901276328181844) (lf 1876141) (lf 1876141)) (node (lf 12027628456416746422278) (lf 8412670155297269645356) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603345246266892386) (lf 720650715424620552) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3408193) (lf 891813892027105312) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 1071957877524906022) (lf 548899)) (node (lf 8486322024707295297670) (lf 1026943869403299936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 918836590779252790) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526599) (lf 936845487368699952) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 900822184887795736) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 8412616119798322495546) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 891813890416492552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 837764098019508268) (lf 14161207443) (lf 14161207443)) (node (lf 855785096552431766) (lf 954863182198259752) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1827015) (lf 8855446067257749012544) (lf 1827015) (lf 1827015)) (node (lf 1007675) (lf 7231799298206673846292) (lf 1007675) (lf 1007675))) (node (node (lf 10805829783) (lf 1008911878976176192) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 7822239236948668891180) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 8412697198885266473044) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 855785094336987158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 882806693846089776) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1117018061242564708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328513094792527882) (lf 8265042165009354391606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131956832239816) (lf 6493920521460625080328) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 1080969471201902616) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078771728) (lf 8265123232001670463546) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 8191291192222633558024) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856673923078) (lf 837769595309211702) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911211163) (lf 1080966172666970152) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711852233) (lf 1035940077903855688) (lf 16711852233) (lf 16711852233)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 954873081225707592) (lf 6509830169) (lf 6509830169)) (node (lf 15235326147) (lf 8855274919476792344620) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 8855446081551400173658) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 7674566195271317061658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1613957) (lf 3391845) (lf 909835988728627270) (lf 1613957)) (node (lf 15906218155) (lf 102258474024984) (lf 15906218155) (lf 15906218155)) (node (lf 114912724082829) (lf 8634031089679745056822) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 5903651732698609958920) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 109960223064088) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 1026937269984591896) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 9150639005135377612858) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 5903633720499123699724) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897410068490) (lf 1053942377691824182) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 1117002666804314152) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 9150566955237920948296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 936849887495585812) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 116561923891284) (lf 1400995) (lf 1400995)) (node (lf 125908377182403) (lf 8412616112101741101100) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 8855491120846208843872) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 8191102054232423186464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 1008900880973791256) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 8855491097756464660534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726117) (lf 7231871349203642138632) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 100064618266664) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161703) (lf 1117019159478976536) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 1080976073640771648) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239933460) (lf 1026922978950807610) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12819325111) (lf 1117012562409111592) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1026937276964044884) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 7231817313704694988822) (lf 3211543) (lf 3211543))) (node (node (lf 30239321546787) (lf 1008922874092453972) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106338197510) (lf 8634058105779951190060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876195) (lf 936830094608564244) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 7305766425083811184672) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7674737338654227218470) (lf 1204357)) (node (lf 162730942472200) (lf 1053965467167572064) (lf 162730942472200) (lf 162730942472200)) (node (lf 14027399365) (lf 8855274924974350483510) (lf 14027399365) (lf 14027399365)) (node (lf 1071983720075411622) (lf 5534653800828964536328) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 1008908577555300376) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 9150485882748046737466) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 1071957875511640072) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 954857688331354156) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 8855464081656258527296) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 5903651739295679725588) (lf 893021) (lf 893021))) (node (node (lf 12819095707) (lf 1035933474257109003) (lf 12819095707) (lf 12819095707)) (node (lf 106115624206496) (lf 8486322023603420708908) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070927) (lf 8486511196778003169364) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 1071957876451164182) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 7305793455477668479024) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 1080990361923141643) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509478091) (lf 8855337975369133785142) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 100064618266635) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 981894675969933336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178595529) (lf 9150566947541339553850) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171696) (lf 6124985642184786214924) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 819742003734659206) (lf 954863185621057590) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 1008911876090232872) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133398212635) (lf 8043735289215570313288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 828753600833699860) (lf 3260675) (lf 3260675))) (node (node (lf 87046201075363972919787536) (lf 1008916276754251848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 7822284272944942678060) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 8634112174264247173210) (lf 15101304993) (lf 15101304993)) (node (lf 3326251) (lf 828755800259641370) (lf 3326251) (lf 3326251)))) (node (node (node (lf 319495) (lf 3539301) (lf 936859785516154954) (lf 319495)) (node (lf 15906218125) (lf 116553870016536) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 8855419040162426601526) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690218) (lf 7231817306008113594376) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 119855827861528) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1026940568519524376) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 8043681241621995257920) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 981886983952621706) (lf 1116992772475125814) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96111964126363120197550110) (lf 128656551526440) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 8855446071655795523656) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 125358016913508) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 9150485875051465343020) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 9150639028225121796196) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 828759099197227040) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 1116987273641295896) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 918839889582620730) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 828755799051681800) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252833928) (lf 116557292929064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 819749693805658152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308434414017740820) (lf 8412670166292385923136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 828759097855049740) (lf 958549) (lf 958549))) (node (node (lf 1302559) (lf 1053944576715079738) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1080987063388209192) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1117012568046501978) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7231844335302459260950) (lf 3326231) (lf 3326231))) (node (node (lf 56628540137507) (lf 1053958870366240852) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 101165405528090) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 8191246169420499304480) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8781442903887011250214) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1008926172627337306) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 9150611975841031946284) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400242012120989734) (lf 891800695404544032) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 981884780365135896) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8633941019886220738618) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 126452897726504) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1008900880973791272) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 8412697187890150195264) (lf 14832804037) (lf 14832804037)) (node (lf 206716307161204) (lf 7305793435686459179020) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2080595991) (lf 900825487650652224) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047702576) (lf 1080992560946429992) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1576312652513787934) (lf 1117018065604640868) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244315) (lf 7231871356900223533078) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3342673) (lf 882806693443436586) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 1117015862219309152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712329) (lf 8412580088802280210486) (lf 1712329) (lf 1712329)) (node (lf 16175128777) (lf 7305541231908302716936) (lf 16175128777) (lf 16175128777))) (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (node (lf 62125695639569) (lf 1116994970222805016) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 1053954475473846330) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194287) (lf 7674728314962298044424) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 1035922479140667403) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665770) (lf 900822184887795752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1745097) (lf 8855491103254022799424) (lf 1745097) (lf 1745097)) (node (lf 1933532) (lf 7231817312605183361044) (lf 1933532) (lf 1933532))) (node (node (lf 1318945) (lf 1080969473014235200) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 7379535393577343860780) (lf 5033746499) (lf 5033746499)) (node (lf 53332555735073) (lf 9150611997831264501844) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3342687) (lf 8781541988576371720240) (lf 1122437)) (node (lf 59926403964941) (lf 1080992562758418538) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043708269824413548682) (lf 1053954475205410870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 5903633718300100444168) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 9060024344) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 1080973869248479256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556881) (lf 9150593969139103825978) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 7231790286609372577804) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261025489527685140) (lf 1008906381418037302) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 499771) (lf 954873077803057192) (lf 499771) (lf 499771)) (node (lf 104576584825608357357895706) (lf 8855392028460266979400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 7231889370199221420052) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531870) (lf 1053952273296474184) (lf 123158188531870) (lf 123158188531870)) (node (lf 55531042054213) (lf 8633941012189639344172) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 9150666044325327929434) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7305793443383040573466) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3539303) (lf 8191291225207982391364) (lf 1630343)) (node (lf 4228259887) (lf 131948911853592) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 9150593966940080570422) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194667) (lf 828750301493461000) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436219409) (lf 126452897726488) (lf 5436219409) (lf 5436219409)) (node (lf 1466517) (lf 1080987063388209176) (lf 1466517) (lf 1466517)) (node (lf 14295916691) (lf 8855337980866691924032) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 7231817308207136849932) (lf 1007667) (lf 1007667))) (node (node (lf 4093911067) (lf 954865384912748602) (lf 4093911067) (lf 4093911067)) (node (lf 12953575611) (lf 1026937269984591912) (lf 12953575611) (lf 12953575611)) (node (lf 761947) (lf 9150611991234194735176) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 15369347235) (lf 136353133158520) (lf 15369347235) (lf 15369347235)) (node (lf 8412670172896167501956) (lf 1117004869317623852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 9150666053121420951658) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 8781442900588476366880) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 909828290939273254) (lf 548875)) (node (lf 1035923583015338118) (lf 1080983766665396314) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 9150638997438796218412) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 101166881873968) (lf 16040911047) (lf 16040911047))) (node (node (lf 1269899) (lf 3473779) (lf 1269899) (lf 1269899)) (node (lf 35737416622125) (lf 1080963973643681816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 7822320309438543102010) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 8781442887394336833544) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161191059) (lf 136348502523944) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552530086) (lf 837769590141796392) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1827027) (lf 8412724209487914467392) (lf 1827027) (lf 1827027)) (node (lf 2039993) (lf 5903633724897170210836) (lf 2039993) (lf 2039993))) (node (node (lf 6375596055) (lf 1008911876090232839) (lf 6375596055) (lf 6375596055)) (node (lf 1441187618913386528) (lf 7084369473998944649260) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321435) (lf 1117021364139524202) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 828759098526138390) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3473749) (lf 999900283755282474) (lf 1335443)) (node (lf 129204227498147) (lf 1080989263955099748) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 918844287360761910) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 5682263782215928414216) (lf 16711983305) (lf 16711983305))) (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1008911876090232856) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843385361) (lf 8634031091878768312378) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 8191246156226359771144) (lf 16040911055) (lf 16040911055))) (node (node (lf 30238650343447) (lf 1080958477897957420) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124557991190806554) (lf 1026922976333217832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2040009) (lf 981896882375311432) (lf 2040009) (lf 2040009)) (node (lf 1818814) (lf 6272613642368306118676) (lf 1818814) (lf 1818814))) (node (node (lf 35736342749209) (lf 1116998270033264704) (lf 35736342749209) (lf 35736342749209)) (node (lf 13356277955) (lf 8412553061706957799468) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401323032608) (lf 9150639019429028773972) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457321) (lf 7010483408616565243930) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 936856486981271620) (lf 13221601413)) (node (lf 11879686315) (lf 1117024658312331376) (lf 11879686315) (lf 11879686315)) (node (lf 114912724082885) (lf 8265096208204882935862) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 7305586267904576503816) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 100064886702104) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 131955086458904) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966728) (lf 8855473085556978401338) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177905) (lf 8191020978444014092300) (lf 16175177905) (lf 16175177905))) (node (node (lf 3959676955) (lf 1053942375476805639) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1035937872303685672) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 8486484168583169130568) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 7674638249566820237332) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1080973871060746312) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 7822320301741961707564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024067) (lf 8634112177562782056544) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7231871362397781671968) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3457387) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468971) (lf 864785690750451736) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 9150611981338590085174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 7674566185375712411656) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 131950455947288) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680295) (lf 1080989262411497496) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569923) (lf 1008918479602712640) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 828750301761896460) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214764557) (lf 1026922976333217799) (lf 2214764557) (lf 2214764557)) (node (lf 12953575583) (lf 1008926169741606952) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 9150639012831959007304) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 6272586621870053474326) (lf 3178773) (lf 3178773))) (node (node (lf 1876101) (lf 1008922871206674439) (lf 1876101) (lf 1876101)) (node (lf 98531217785703672605851654) (lf 8634031084182186917932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345245797105732) (lf 666609718516678668) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440961) (lf 936849888300892192) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1026943869671735392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646791) (lf 8264979114614571089974) (lf 1646791) (lf 1646791)) (node (lf 131407143526567) (lf 114361558278224) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3020038157) (lf 3408249) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605737) (lf 112162668757016) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 8486403096093294919738) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143666798638) (lf 909828288926007304) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 981884780365135912) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826967) (lf 9150593972437638709312) (lf 1826967) (lf 1826967)) (node (lf 1007725) (lf 7305586274501646270484) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 1026926274868150279) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 8043600165833586163756) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 8855419056655101018196) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 882806692101259286) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3391835) (lf 891813893100847152) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1053968763756265483) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328519692063694858) (lf 8412616117599299239990) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136354878750920) (lf 828743704423596040) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1187975) (lf 9059893259) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 1116998268757737496) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298454544) (lf 8486484160886587736122) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 837769595577647158) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 1116994970222805032) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950537) (lf 1053954476413370440) (lf 16711950537) (lf 16711950537)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 954873081494143048) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 9150422824656682041388) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 9150593986731289870426) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 6272640667264605274138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3424613) (lf 936857586492899398) (lf 1105927)) (node (lf 11879686285) (lf 105557411561496) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849541) (lf 8855392018564662329398) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411765419) (lf 6272586614173472079880) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 109960491499544) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1035944469373550616) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 9150666026733141884986) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 828744804203675660) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 1080963975187660854) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211759) (lf 123158993305640) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 8412724213885960978504) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7305766418486741418004) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 119860458774618) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 8486403088396713525292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 9150639026026098540640) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 6494019613846566944800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3260783) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 1026915279751708696) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898083468) (lf 9150639002936354357302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 7305658325498614562824) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 100064886702120) (lf 11879587985) (lf 11879587985)) (node (lf 65424633159703) (lf 1080992560946429976) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1117004870659801152) (lf 46734814781461) (lf 46734814781461)) (node (lf 15168323762) (lf 7674566187574735667212) (lf 15168323762) (lf 15168323762))) (node (node (lf 10478164998020239933452) (lf 1035930177937129530) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12819325103) (lf 1026943867054456872) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 1080980472492589140) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 6125039690877872898070) (lf 3227927) (lf 3227927))) (node (node (lf 30239724216359) (lf 1026937272333533268) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 8855419034664868462636) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 101165137092630) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8191291208715307974694) (lf 1335429)) (node (lf 1400875) (lf 1053965467436007520) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9150422830154240180278) (lf 14027399365) (lf 14027399365)) (node (lf 16175128805) (lf 5682227753418909384712) (lf 16175128805) (lf 16175128805))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 1026922976333217816) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 954875283671515194) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 7231979435594699227144) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704425491) (lf 981879286095626284) (lf 5704425491) (lf 5704425491)) (node (lf 16711688377) (lf 1053942375476805672) (lf 16711688377) (lf 16711688377)) (node (lf 14161600663) (lf 9150611986836148224064) (lf 14161600663) (lf 14161600663)) (node (lf 892989) (lf 6125012668180596998164) (lf 892989) (lf 892989))) (node (node (lf 14966579355) (lf 1053947873035026439) (lf 14966579355) (lf 14966579355)) (node (lf 106115221553312) (lf 8633895976193365557292) (lf 106115221553312) (lf 106115221553312)) (node (lf 1827023) (lf 8634085149367948017748) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 1417261) (lf 1080990363735162982) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 9150485880549023481910) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930565173323) (lf 7453151213295266594824) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302667) (lf 109960223064075) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 1008916274136809496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709085556937) (lf 8412724206189379584058) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792661942320) (lf 6272559594774731063308) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619768341) (lf 954863185889493046) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 1026926274868150312) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 8265096218100487585864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 1026930675263766600) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 8043645201829859950636) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 8855473103149164445786) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 7010528444612839030810) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3359079) (lf 999913478834339920) (lf 581639)) (node (lf 1062946280693907596) (lf 119852807553048) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 9150566945342316298294) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 7305604282303086018568) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 119856096296984) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1053962166686400536) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 8265042170506912530496) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 6125012663782550487052) (lf 974931) (lf 974931))) (node (node (lf 981886983751221386) (lf 900822189115768890) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732417495893935505438) (lf 131955086458920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999919527894007962) (lf 9150593976835685220424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 8191237155624174780436) (lf 3293453) (lf 3293453))) (node (node (lf 15235080355) (lf 126457528238091) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 1026932876770050092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7231916398394055458848) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 864791188308672536) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7822284280641524072506) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 7231889363602151653384) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 119855827861544) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 837764092583575592) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 8634031095177303195712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 7231916387398939181068) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 1080966174210916410) (lf 2214846491) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 1117015860944044072) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034767) (lf 1080987069562355808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424537) (lf 7305631311597431685142) (lf 3424537) (lf 3424537))) (node (node (lf 56628540203047) (lf 1080980467862077524) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 792721503199559712) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 6494019617145101828134) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 855785095410728998) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035947767908483083) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 8855473077860397006892) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911075) (lf 792724801734443046) (lf 16040911075) (lf 16040911075))) (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1008906378532012056) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8855301948771138011194) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 7305703361494888349704) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 128651921014824) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1026915279751708712) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803989) (lf 8634058116775067467840) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 7674728317161321299980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4228112411) (lf 900825487919087680) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047702560) (lf 1117021358502264872) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1576312102422429726) (lf 1080990368097239142) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3375445) (lf 891813892698193962) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1035953267681312868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399305) (lf 8633941017687197483062) (lf 14027399305) (lf 14027399305)) (node (lf 16711999689) (lf 7674476113383164837896) (lf 16711999689) (lf 16711999689))) (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 900825483422728216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192783) (lf 1080976073238118458) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943847) (lf 8191237149027105013768) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295408773) (lf 1053936879865249836) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 954865381221548072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2040021) (lf 9150639008433912496192) (lf 2040021) (lf 2040021)) (node (lf 16040845503) (lf 7305604288900155785236) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846489) (lf 1116998268757737479) (lf 2214846489) (lf 2214846489)) (node (lf 5570617411) (lf 918836590108164140) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348688) (lf 8634112170965712289876) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 6125039693076896153626) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 891817192172601406) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 1117021359509012586) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634004080183119200394) (lf 1080976072969682998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261412394) (lf 6493929528659879837704) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695879) (lf 94567060045848) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 1117002666804314136) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8634103149472806371386) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 7305577262904345001996) (lf 16175194289) (lf 16175194289))) (node (node (lf 1261025489527685128) (lf 1026920779659116598) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4362575917) (lf 981894675969933352) (lf 4362575917) (lf 4362575917)) (node (lf 104576584816600607743361050) (lf 9150539933640156676168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 828759098391920660) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 1080973869248479239) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042021381) (lf 8855301941074556616748) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 8634103170363527299168) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7674728324857902694426) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 136347495235608) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 8486529194683838267446) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742821) (lf 7010483398720960593928) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 126450682494987) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 1117015860944044056) (lf 1515669) (lf 1515669)) (node (lf 1794259) (lf 9150485886046581620800) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091))) (node (node (lf 6241394715) (lf 981886982677020730) (lf 6241394715) (lf 6241394715)) (node (lf 106115691372703) (lf 1053958868151468072) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 8634112164368642523208) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 8781541973183208931348) (lf 3260687) (lf 3260687))) (node (node (lf 1876131) (lf 136353133191288) (lf 1876131) (lf 1876131)) (node (lf 1630279) (lf 8043735273822407524396) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 666607519493423112) (lf 59930162520133) (lf 59930162520133)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 936849888703545382) (lf 286739)) (node (lf 1035927981061849222) (lf 1117012563415990362) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 9150666019036560490540) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 101166881923120) (lf 16040911015) (lf 16040911015))) (node (node (lf 1400971) (lf 3539315) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 1116992771199516696) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897071) (lf 855785093397463048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 136348770959400) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552530070) (lf 900819985864507432) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1728711) (lf 8486511185782886891584) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 6493929535256949604372) (lf 1007723) (lf 1007723))) (node (node (lf 6375858207) (lf 1008911878707740736) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 7379517379178834346028) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 1117024662674407536) (lf 15101321423) (lf 15101321423)) (node (lf 3391773) (lf 7305703369191469744150) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490133) (lf 7674737340853250474026) (lf 1597587)) (node (lf 129205167038635) (lf 1080989264223535204) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979607107) (lf 7822320307239519846454) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081609) (lf 5903624711100845686792) (lf 16712081609) (lf 16712081609))) (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 1026926274868150296) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632502259728) (lf 8855392020763685584954) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911023) (lf 8781541966586139164680) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 1116987274648551468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 1035930175722176552) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101239497) (lf 1008918480139583560) (lf 15101239497) (lf 15101239497)) (node (lf 15973728446) (lf 828750302298767380) (lf 15973728446) (lf 15973728446))) (node (node (lf 2214797329) (lf 112163608911944) (lf 2214797329) (lf 2214797329)) (node (lf 13624713411) (lf 8486340038001930223660) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 9150666041026793046100) (lf 15101321437) (lf 15101321437)) (node (lf 3522857) (lf 7231844337501482516506) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1220741) (lf 3514795) (lf 999906881764573252) (lf 1220741)) (node (lf 97318390292621) (lf 94560953106456) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 8412670160794827784246) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245291) (lf 7674521149379438624776) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 102263641554968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 136353133035544) (lf 1499315) (lf 1499315)) (node (lf 8265082710607389065360) (lf 9150620990736868098106) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16174948529) (lf 8781316788803793485836) (lf 16174948529) (lf 16174948529))) (node (node (lf 6107389979) (lf 1053942377423388726) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244535) (lf 1053952271081603112) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 8634058121173113978952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1117002667811340360) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910847266820) (lf 8043681230626878980140) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6913024035) (lf 8855473106447699329120) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7305658338692754096160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3506539) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243495) (lf 900814488306286616) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 8855473083357955145782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 8191075019440519381000) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 136348502523928) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 1117018059967332376) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1026932878112227392) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7010483400919983849484) (lf 1859795) (lf 1859795))) (node (node (lf 6241394709) (lf 1026922978682372154) (lf 6241394709) (lf 6241394709)) (node (lf 105015911309487) (lf 1053962166686400552) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 9150666034429723279432) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 125355869618308) (lf 1008922873824018516) (lf 125355869618308) (lf 125355869618308)) (node (lf 12027736542807803314182) (lf 8855392013067104190508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603345246266892356) (lf 666609718919331852) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3473729) (lf 999900283084193824) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 7674728331454972461094) (lf 1106053)) (node (lf 162730942472230) (lf 1035951068658057312) (lf 162730942472230) (lf 162730942472230)) (node (lf 13490512009) (lf 8486340043499488362550) (lf 13490512009) (lf 13490512009)) (node (lf 127008828350631) (lf 114361558327376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3020005381) (lf 3424633) (lf 3020005381) (lf 3020005381)) (node (lf 26941055115281) (lf 954865381221548056) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966972619) (lf 8633977048683239768122) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143398363182) (lf 936849886690279432) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 900814492534374444) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 1008906378532012072) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 8486529200181396406336) (lf 1630359) (lf 1630359)) (node (lf 1007709) (lf 7674521155976508391444) (lf 1007709) (lf 1007709))) (node (node (lf 14966595743) (lf 1026926274868150283) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272048) (lf 8264961094718503436332) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967070927) (lf 9150566961834990714964) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 936849889374634032) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 1053968765970890854) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 8486403093894271664182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549855944) (lf 7010429355525432049672) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1302673) (lf 9060024331) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 112163608395800) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 8634058113476532584506) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 5682263784414951669772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615985488019) (lf 900819990092513334) (lf 100615985488019) (lf 100615985488019)) (node (lf 104466155454634) (lf 900825483422728232) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354475966664) (lf 1080976074177642568) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 981894678989979720) (lf 6510092321) (lf 6510092321)) (node (lf 14161600707) (lf 7379562415175108132908) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 8634103167064992415834) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 828753601236353050) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3457381) (lf 999907981276201030) (lf 73735)) (node (lf 15906250925) (lf 109955994943512) (lf 15906250925) (lf 15906250925)) (node (lf 112713566560397) (lf 9150539923744552026166) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 828747002958528520) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 13691314200) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 1053958868151468056) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609772716176) (lf 918844288031850560) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958515) (lf 7231799293808627335180) (lf 958515) (lf 958515))) (node (node (lf 837756402512576650) (lf 1080963975456096310) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211743) (lf 125358016593960) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867162) (lf 8486511190180933402696) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))) (node (node (lf 1859747) (lf 123158993625184) (lf 1859747) (lf 1859747)) (node (lf 125908377215173) (lf 8633977040986658373676) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 9150666047623862812768) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 828755800662294560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 1053936877918584856) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 9150666024534118629430) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7674593206973476683784) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027071633) (lf 102263909990440) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 1117021358502264856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879364) (lf 8043735284817523802176) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 828753600296828940) (lf 991349) (lf 991349))) (node (node (lf 10478164998019837231116) (lf 1035930175722176523) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12819325087) (lf 1035951066443415592) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1117009269511618644) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 56628003282983) (lf 1035944471588290644) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503777987) (lf 9150566939844758159404) (lf 15503777987) (lf 15503777987)) (node (lf 1941733) (lf 747682208390889498) (lf 1941733) (lf 1941733)) (node (lf 3178821) (lf 7674728328156437577760) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 828759099868315690) (lf 1597573)) (node (lf 58827831877675) (lf 1080987064931844192) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646789) (lf 7379562420672666271798) (lf 1646789) (lf 1646789)) (node (lf 16711999717) (lf 5903588682303826657288) (lf 16711999717) (lf 16711999717))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672337) (lf 1035930175722176536) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845519) (lf 981896881435787322) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 7305766411889671651336) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704458261) (lf 1008900883591462956) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261814) (lf 1080963973643681832) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 8634112159970596012096) (lf 14966907031) (lf 14966907031)) (node (lf 761917) (lf 6272586620770541846548) (lf 761917) (lf 761917))) (node (node (lf 12819095703) (lf 1053947873035026443) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8855256905078282829868) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 8855446078252865290324) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 8191237171017337569328) (lf 4630683653)) (node (lf 33538393350187) (lf 1117019160485757030) (lf 33538393350187) (lf 33538393350187)) (node (lf 129206375243971) (lf 954875283403079734) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930565173291) (lf 7674512142180183867400) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433739) (lf 116557292929035) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 1026930672914726936) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579145) (lf 8486511182484352008250) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527724592) (lf 6493920523659648335884) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 13745439023113) (lf 981884783385329718) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 1053947873035026472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033349713947) (lf 8412670170690432434248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 1026930675532202056) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 8265006130714777223212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 9150621008329054142554) (lf 15101206689) (lf 15101206689)) (node (lf 3391789) (lf 7453250302382673575962) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3408231) (lf 1071971072872398928) (lf 1122439)) (node (lf 1433647) (lf 123151745089560) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8412724203990356328502) (lf 130306155323589) (lf 130306155323589)) (node (lf 1062978719843958954) (lf 7674539163777948139528) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 123154362794008) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 1026943867054456856) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 8412616123096857378880) (lf 1745107) (lf 1745107)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 900822189384204346) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893667069982) (lf 136353133035560) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810525) (lf 8486529204579442917448) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 8781532965983954173972) (lf 3326221) (lf 3326221))) (node (node (lf 12013887651) (lf 128656551796842) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1035940076024807468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 8855491124144743727206) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 7305703374689027883040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960357789828) (lf 3408241) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 900819985864507416) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 8043645209526441345082) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 7305676339897124077576) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 123154362794024) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 864785690750451752) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509764628) (lf 8855392024062220468288) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 7305703363693911605260) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 1080966174479351866) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1035953265466703912) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 1117015866581385312) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490073) (lf 7674566193072293806102) (lf 3490073) (lf 3490073))) (node (node (lf 88858040197222780681601030) (lf 1117009264881107028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 8486529189186280128556) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 792721503602212896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 828755801064947750) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e48e051c3900220464518810a383023c13a80ce88930244224476180ae02c43b088a10e9601dc002911aa37f0adc06751bd81ea070a401c0b10ec21d9445088910e96200c03a800707d5112e048844aa377018c13b80cea373100c25751b5830e02148da51b785e21e928dac10123670bc48a351b18bca07ba8d7c035013146ae23c8057074a46aa8d6c057235710041f651a7a34e02c28d4c81b0961469e3b2874f00ed1dae3b580b0a34b142429b51a380ae050409851a18c8210da8cfc2eb0415461e2d19186a33b1d3c40f519b8ec202c288dd11b0401222645488890dd9466636782c2a32f050406d821504c61e928cac3810555464e2d184b4a29b05ec05b80c90d2e0d7c359912386fe0b0a3d2c057229a210c3d281ff001e0014891514d80ae1d4c3bc914ca28b451410247e390ee1f8a8c8c6cf057d44b6058912d0375463e11e82baa25f0054058912f0e6d1ee642187b8a267023c89947fb91221fea8c6c6c7213120263f38808a3170e3c36382c2a283450405851898ec602c284bc0b1212e12ba8c3c0b1096a425e84b8760a30b45dc1c6513b83a244ea8c1c101025d08861918220a21b018c8865181810e08828bfc347052a0e323ebc8a90fad45f643b87b6a2f70c5c1875179904a1f9c3af515f811603ac12a915ea2ef225c3f6473d8e7a20928bac27704151c1e38391738e42225445488a68f5b22143d651138162444c03a47098dee136c2b187088e8b1d14417510d84ee443241ac8a910691fa615183848fab1f5445987e8912f226444b47698ed202c28b8c11b05d120a64548828a2df0e143a4c7490fa944fe074913ea2db124c067479d81ce1e72888c0b7017a44428b5c061033e0c0c09d47b3816244bc3d947b191421ec28b4c0452195459e0e785ff040d1e8644887a08e9f22443a7516180b608548b0514780b202c48a38134a2cb22cc3ea516381ee16fc0e45161806e01ca3acc8a30eb1445688a82a8a1131bb43909089110d447e376911f10a1457e025809ca2a3021c02d81cf22a2088c3cf915d91461eca8a2d1450f41456e02d9150a2831d8445087568f3b022c020809c8e7f202439ec0b10e7e1daa39ac79d0f4a1cd439e874b100e45028acc765016145068a08076a2af02c41f6876522ab224440151538f4a210c4035151839e08028a7c3a507e545360398003025d428e02290a2a297024424680cea287450c058514991221dd28a3c775228b22443b251438ece430409747cb8e7a1f2a8a0c00707d944fe04591108ee322843b8512980b244a289ec0730162444e889874aa2770a0c0318301041544e643b8786a26f0614097513591421e723c1c8a30f0544ce0e9823a8fff22843ff473981621d9439c880307d544c60588783225f228c3b1512da2261e5a0adc08d02b544ae05b82baa2530404893c0b10eca1ce43ba8130a24b041c09d47778eee21dc3d15123825e01cc890c77111421d2a3b7c8a30edd447e4598886a233023c88c50b5812242d288ec73d0f4921a64548868a2371e94058873d0ed1446613f8236a22f073c0ff511581621f14889c8a10ec14446024809ca21f018c141910d83a2082a03fc05f00fd442e031828303a20832441c6bb0e871d0c441407b81de01ea0afc08d02bd1f4e34f872a8e8f1d1c3e941dd83b6077437a470989f220bc38487458e8a2272884c569036616a23f4c7e9070d441e1e08474a20b1bf43825103829e05ca3a0c8970e821fb41c25101834a0e7287fc2cf05d143f642687450fe20e1a87dd0b700651d263a487e8a1f3074c02581eea1ef1fa43e6c8b30f9943d641488a9109143ce2b88724a1e307e417b488b91161bb2877c4c70da143b63c8882b913220aa3bfc7450efd43ae41d884f0fb920ce4598832a1d3150c41bc6ed106e226444550e7a1c21bd2872c2b90562033a871c6c10e494386016802f0bc5437e0f082810469437613f8232a1b715dc33f83d908d5436633a8571088211aa86bc7050b4e135e44b88991095133626680bb09ad435600d802f07bd434e19c833d011e074c13f8234a1a30d9419c50cf8a3e146408c50cd80be03c403d50cb80be10ac03f50c98aea07140e18195072d42561da9094a18f024424a83b50895431605d80cb0385430e40290c190ee1dda85fc3f9217b182437a50bb8182031c01950b98e42215444c88aaa16f07540eb86f4a16b125c22550b38e1a14da858c67b0d06300a857c49f019d42b62ba8470a15711e425950a981de064c0e150a780be01ea852c0ef084520fe450883e8397041c09441c5839602dc0e250a380be10a403e50a18d061c9284fc5b7213b124426a509b80be03c403e442380be108c03e509981ea0e5416150979142206a84ac091092a11122dec5bd0e4916c62d88724a12702441d79092880f123c0328407075a0fe2849c44d091a1112848c4e909d64232847c721070a229c45487eaa11b07b40f38032a11715043908833211322cc4525087850208da842c1d90465420e37b87070bd6420644a88539152214a83fc2470e421f0444288aca0fb1a0c83dc5750e4941e62b08542a0ef045c0ac470b8dee1c2a83ac6f70dfe1c22839c349068a321a838c34906962f1a272c4e309ca00ca837c66d053a1afa836c71305920d3c1a08324a0d70a743368246a0d307e410b47058dee1c12833c4a91afd) (ReplayFast.packedGroup 6 0x4a262f186f4a4d303d40e043b787720edc37a4259a27e012412c9268a50f20241f547b3810e09ac19187b2a50b095489f5283891e0fe2940d149026149fe3518728a4fb10ac29f519981f2466293dc40b07f149e623e884ea4ef01840cf80cea4eb16443965273834204ea938c6750cbd49be87b8384a4db1aa4394526b8d661a4a934d22f0e4945ae8b5801b214d499e00c90a6a4cb067c13c838f06060df2931c67124c31a7432e525f84f61b1c15f518388c61c923dac7b52292460a92ec0c90381496e12b8724a41703d41c9920aa4b309b48ac52578b6e071a92ac1a306f9494e2bb8724a4a319ec392524f84f2068c8a050af834642ba926c5d90cbd492e1d083eaa3f3067c03091f8a4930ec41f1524786121bd2857c287215d49162e9865ea48746742575241a462027291fc1ef247b17cc37a523b8d6618ca91cc42100fd48de0988015a18200528cdd233233548d624784cea33703a48cd52338d961c92918c25b0e4948be076922d88c6027a915d165114948a601883e0a44b213c3b5874b10124892913d0b703dd489603b9223800e0faa8d4c84f23511bb63ef86eca443210c34a521f85a20cf23aec7b90eba222a90ec32106f9486e05888410b0948663a78076a42f12741d683f8a407480c09d521586fa0a1c394521384b60282908c3a107d9483e0cf9124a41b1fcc390520b832a0702904c3ad08160f8a903c81b095d481633a8724a407044417452018bf20f8a8ffc5a10a6d47ce07b81c2a3df1c843f98386876715d40e343b187660ec437a51d58312213a8e9c073224244da8e5c70d063d471e1be82872373164439451b581de46be02190a6a35b03dc26751a38f46430409a51a1828244da8cfc70d0c6d466e26a91f309a1465e02491eea32b454c1f6476580c61d928a6c48b22991dd60418774a237016c88d514580b6451285fc065217d464e07291d2a2cf12048e5473580ba1cd2110c0870441454606f91b8a29f11f48c9507984ca4652835c089234122ce04491c6916309bc8da48af80ba459a456c483229d22a603291d4914f01948cf48a382fe468a450c17f232d226623d91ac9117020c8d7488584d2454203bc05700ed01ce02b807280eb015c03a407980ae01e2325c70f0c95191e38786468c931c3c32446458e1e1912321c70f0c85151638885448a831c442a045ed8df217b20ffc05b03fd026604180988447021c1114153810a054a1f7c05d07dd0fb602e83ec8867022421943eb80ba0faa1f9c05d07e50fc602e83f08407016c101420780b6081a100c05b0401081602d8204826b016409a413180b204c2099c059026504be02c812e886302242184435811210d227dc6fb09f513fe37d84fe89fb1bec27e44f98df613e2113c087044d10de0448436864b1c4c19245478e22151a2a1c7110a8521ee3889078865b1c4c196432b8e260caa194c71306510c9e389832689ef1bec27b4225810e089243cc34720d517be37c85ee8bd31be42f445eb8df217aa43bc8991115218644c88609017226440547d191321f423bec8990ef9215644c885490e722a445347bf91521efa3c7c8a90f1d213e450919a8e672284399480f914221ca3fac8a1101d1fce3fa87f28fbf1fd43ef47c38fea1f0a3d7c7f50f5d1e563fa87948f031fd43c0484d909e213241dc84f107520be427882e8f27213c3c9486d910a21b2431c88510c52036442880c90af221442b473b91661cea433c8b310cd2176459885c8fcf1f9c43d48458fce2112412c7e710491ff63f387fc9087210c43c484190ee21023cdc8770f351cde45187368ff3228c3fc472191621c82455c8af0e41229e4538720914b2294390488f915a1c82446c8ab0e411bb644786ec910f2234376473b910e1bb200ac73b00291cde39b80148e671ccc00a51fd8646061c135835aa3f709fc34e83650475445e02d9116a26f040402c9136a2eb018c8ba50df811e437a86ec08f21b942c633f90b0a13f03dc84f444581221112051c08b0145028604580a08417018c10544478122111a109c0630425083e031820e841b018c106421180c6084211dc08f047508ce0478232846b023c11a4237811e08da842c08f210908e6047823887f301941fc413b80c204ea04fc08b013d0276045809c80fb017c03e5077811a41da0acc08d02b1055e046815682bb02340ae509b808a426a851c0f32145429602390a4a3f30a1c8b651f7832644960309124a3eb177c01947c1910a1f028b0c0dd22c147ce23285bca3e319fc39251ef81d2022c04f809d20fa070a8f6c061032604ea8f5c26501c20e04153407b80c2064c03d51e98d0611aa8c1c18700b60bc48c151e78082039c8534787810a1e1a8f2c08b01d202728f1c6c523c316fc26a51df832e16d40e1478782a61e1c11351dd89ce15728edc67704b945f634e872e8f0f45f43c347e590861f9240cc7e71031476602290cca3af02340ce9140a10f07440f747b38f66089a3b3c08f210d14fe02f804500f914ee29f853b211102c63b380b0a3ab106403e519f81f2123c067514181f2224624880ce8eeb450404c407b8276006c03d476580ae02c402b876511221dd48cf812ea3a710048e8c6b50961473e0439146a39b1ffc3a551cb80ae022439f91aaa3931e0c4004763816220443b151c7874a46828a2d1450161445e1349116a38b)) (q (ReplayFast.packedGroup 6 0x66c9b0c33302ad4d7e31d8234a6bb03d49adc195019d4d6607a9357832e033a9aacf5308063d3a9a9c6cf091e13428d8c27526a51d5e3fb8757252a0f2c11e91b0a6a709349a8c1d304654d3e017931509ca04a29a6c66b26154d2e2e39082a103420438253498b8e17a29a3c05324914d1699280cf011a0cf299dd33b063d45ce37b9075068e45ca9a1c347053a423a9a0c6bb267f1d0c44d52b3a5660faa99ec6610cea111299dc1950a56072299cc49d0e514cde07b80e91d954cd628983b90e52184c1fc533388020fc2998c7e70f754cbe30c8212a65b09e41be532b909a22aa994c0df08f2449a993c6410d294c96047827f019d4c8e08a8331264316640af531f81fe040475b531d8fd60e1a893c059224d4c6e1209319839e460298bc05300654c562ed86f4a6270acc341809b04b94bee24a92faa6233c642898f14a61f066c199827f06f94c3619990dc858b148c29483de857b0b1405c82bc86c70d8c16b8336a61717142f5530990ba2142983c5730e494c162738556a60704240ab53018f1e212297fc31d07394bf63388724a5f70ed41fc43e590aa21aa1eec3dd003e0f9297cc88f0e861afa977c0ed01414bb641788aaa5d715842d452e99052214c2f486e709ed4b9e270850aa5cb0f6428552e1911e21b432452d5845e0cf2969c82b0fb14b3e2e98658a37f15c422085549f7f1e4c4554a3b9092169a26bc4d70e0928d6417889d0e09286641584f8940f225438249f99092212c414889709f21b7438249dd837216b22ebc5d70baa00ca437c56925c120e643388a48c8f13842aa42498ada1c920bac24902ea46e450c424990de28ec124883910da1a143238a3513ba05d450c899b8aea4812323c089010e1994323486f82ea2864124883910da21bc83d89dc92ef0abc8df49258ac64b3a473c6a5019d15268bb8386849315240ba8a1904924b4c3924871834a1702437c66325a915260ba8a190b2209242a4886f240a2772437c9dd0e361c7c51a8a3b02ea286404480870e5a1ca41a68685050e191c358887109261fcc3ef85c125d606944cd8389053a428449246d3850e1ac22a4c175143209242a48a070da6277241ec6730e491b4e0ba8a190b1a1ca40ba8a190b1a1b4c2aa844108721e3635882870e591b4e0ba8a190b1a1cb439482870da6110421c86b08da705d450c858d0e5a1ca4143868509b21b5c36989f90112021c9028a350d62191c249886b10da20ac27b83c125ca11aa36bc6630e491b4e0ba8a190b1a13842aa872d0e520a1c24c86b10c9a1c922a4c1751432021404492cf0a4627e2124c0850112157c2b685730da505d6124871b0a921f7438e80830f2602140ba46d3940e4b3c4fc454984921c6c2a4899b25c21e4c3f8878d106606dc38e86d30dab0d341c346d3a5f2092438d808501121cb42bd92ec8a934be4124871b0e3a021404492eb0e5a15ec2a492ef0f19152638d871d010a020c0bac1750366239a196c22f0cb50926124832d0a8b157c392432d84921c9436980850112021c2a4887110de1f7c41d92e9140e15142a3857b0dd61cb41a6832c8a931b4c36b8a35010a022404386470c921a142e186e90e521cac2bd834d0a92281c2a2883d0fbe0cb6196897706ca0d244cd4549810a022404385490a9a152c37a8fbf068a0cbc4bb46d38dae28d43878089010e4be497386d30e4222943ca88670c8e1a1439592eb25c2266a369c0850112021c37d86d30daa27e4324856f10de281c41d8546a5f3092439252f78e421b6438246d784921b5c39252eb810a021c1a6832906ca25da36bc6d713360214044834925c21e343ca883325d2281c38885470daa1c8236bc6d712ee0d94396857b25ee4bac04280890e22151441d88ab0df627742bb89f8a5ef0d2c49292f5845e4bce16883368daf0d1436b52f1856a1b4236bc713010a022404392e706520cac1a686d70e5a22942bd92ef90664bb62a292eb940e4ba62b889dca5cf021404487dd0fbe20ec39086fb0daa27e42a3856f140d09261248a3b25a719ec4ee4a2983a608d2124c6630492277433a867f146a28a4044808725a50926359824910da2774972c6630d0619d433f8925146a28a438786f9111e0d0c1a3897713364b8e16883650e5a1cac19b8281093e1ac2124c6630112020c043871f13ba1a0c33a867f124a28d451485c70c9221c43e18248a5c3021404192df86924b760db8174a5b71f6496cc8970e094b5e24884cb019d4b5604480870cf219c45148a3525a7171c32452d189321ac2967c4db0a8d4b3602d880722aa44748ac800b04014b2e0448485109d4b2604580e9019d4b1e2b8855a910f180c4318886a58b013404f436186460d8292bc0f724ad4b0e1f691cd00ed4b060cb80f711214afe02c88ad218604d295ec7710ead4aee132838106b54ae62ec8658a56f09941c087690fca0d6a95ac03907fe0fb4959d1cd00e94ac613c838f23314abe020809ea55b02342c9858d019e4aae01081588b2f165c2738554a55306640878156a54f1a0c23952a58aa241da951c11505a2055a950c0f10847011c211529f833204ea94ec18b05e204ba94dc5f9083e0f8294cc4e70ada16242aa52978322055a94ac0d9007a0262922c67324894a4e0ab815b022e1552948c5150e594a3e212919ea3eb17848fa528d8c261bd2945c401095d) (q (ReplayFast.packedGroup 6 0x1c8c4eac2c906861c4c4ef86ff0dee0244047865f0b864edc4e9908909b6275250ac55f0e460b2437f83430dee1c4c048808f13e627642b88a0509b6053c51b8a1d248a197c50a85c30cde422251bc2c9068619a49e74a2f905e13da515c6790e49276e44a9074919315a431e83430dee1c4c4a488c913b61bfc382889510e6198c33686690cde28bc9308a2a93b715a437b939912e721cc44a870a91eb17643538660919315a44648091011e49141a186f70e2623d49cc8953114a21cc10f8867112a1c1436d86df0c8a4ee44b5c68512130d3439548f5817e00a41058091011e49141a186f70e26023483a889510e6198c33493af0c3a1c9451b8fbd03f23eda464c56906861bdc38988c910e6225483a88f49193024404792450cd2242231ec9491222232431e491b829e0c9a31ec91b0ad60d1416486ff0e2618f2494cf2f1e42058c7604921868a3b4231ec6f70122023c382889510e6198c48c89211112170c32f89290c7a18fc81449218122023426c84db258e2472464c9491dba24740a78523119202f4059808d1242070c0d98faa92934e5418e8e5912d625cc4a4891113b60d1437f87130dae3bac48d8edd123a15949e44eeb868a3b4e2b58ed18dfe1c4c9e44a358cf64f3225ec47308e212f41f149db8dfe276c48d85771231276e2af8a3511920244046811f09f2136426d891d276615740d9857b13f216a24a4c9db05120e3c7698ed103d61c4c4a4866b068a3bac2b58565127a3b744a04eeb8dee21cc771c87f0d761a143954ed193b602fc014820b1da13b4e05f802904163ed44ab8ed1871e0e541738eeb1dc60c8c76849db8116023c12e86630d0619dc34089db0dfe24e24edc705112a214c4ef93ad13b525ce18e8e59126a1bfc503896b12260b9c9ca831d1cb224d437f80bf0116023c014808d10a6082c47b870511361eb44b9825d05120e3c1ca82171dc63b441788f0b02c205a47694fb58116023c15a93c292e7198c33b868112f64eb44b94e558e4609724b5c31d1cb2395449a92db0dfe1bdc048808f06963ed44b5856920ea2254439870f12f649149c58972a5b7024404786690cde25ec92289729f6b1bfc7da896724cf15b478f4fb59f6a1c942ba89609f6b1594388834b0cc64f227d3c6971e5b210c3b44e55a72a4f4c79680bd01660b9c7d38eeb072a0e440e18e550ada15d49e84fa78166499a796d3d3272a02fc014820b047a024400c808f043e3cb41c793712762254c7de8ed11f4e15dc4ef41778e421e540bb4ed1811602347688ee29e5b087c9e9831d1cb200a41a1823d012200640478fb507360d3479681ef248a254c37f82c925b60c9a796c21f1e5a3ef69da857113bd3ed610f823d017a02cc9e381c30aea277a72ac0bf0052082c047808d1eda3ed47dc8fbd1caa0bc410a88f4a7a71c9400c8029047a17dc0f753d1829e27529e7c21f1bf14f36048808b098611c29e5c6ff27931bdc3834f2d847a4f1a504ca09043e3baa78fc091011a16342ac4eeb811e3c7c775816302d23cb2775cf1f0116023c75e81611dd54f1e0488019011e00a49d853b78122023c334866f276d3b76048808d0ade3b72785cf0b1d6a058c7864fad869a49d272cd395130639640a78a111f5a15c44f34fad93064e5472c814f273628427d3c027003204a27b8c4db09f13b76270855a9cb3024400c808f0052023472c823d1dba0b9c0f792451492087c7de83911e3d3dae10f8fb49cb30d144ad82c91262396476ec0bf0052082c1a6895b011602341738f71072a3b4676e82f11e163dac0b68ed09ee302cc05e839b24ea070a72cc0b301160064047808d064e1f6442a88f11cb2097433186810cee28cc9d68a489cb30e3c1ca8f71214e3eb40a08e589e3b181c37a4edd811602347d38f1d02da3b72915c88f0e861ae26fcc713011e02341958df924554f1633b8724a78719f412e53c18cd2087c1958645277f21b43ed48839106223a7d4c88f10ae17a278fc08b011e023476f8fa902da3c7a9dec86d0c894eee12e80bf01660b0a41cc5cb0cd2087c41c8644a7731c4c1a1937ca76f277c92289daa76b053c5045387812202349c353b38122247494c8920a4c302440479260a76349140f753afa75e29143368928a75f1994334892ca75b171c2f553ab8e264df29d4d3a90cd6199c52253a99456199451753a7870a4e263f68eef912e1c2a771c08b011a3bbc7714f31869a1cb217cc6ff05f13bbe9c48f3102d23bba9d2c7d70f9d3b8e7718faca747022c0468fab1dc205b479042f985f21c149d0c747113d4e7e0a7922b064d4e66048808f0cd219bc9cc8952a73b1354238539b81220234273855aa73349144a453978e8a13e29cac027017a04ea774c16d02c23ba29c9c0bf01660afa9c8c743111d286650c888ca71f4bb427b538d8d3a1b429c5c6f70e0a2254791c85310e61b842f54ee39e4605b4771538982c2058c761538789ce16642ae538584fa07641065383a24204ba9c0c0f526fe074413b81ef0c3a0afa9bfc27726e94df6334821f114a4594192537b83be078437a5379909216a29bbc08704c21da29bac1d104194dce24083a507e6470c21b527b875a49ea9b8c0f5072a0aea9b7c485074a17fc1f9536d8bfe0fc29b5c44708964da62b89304a6cf0224241884ea6cb09bc0c79158814303ac12780a0a6c7) (ReplayFast.packedGroup 6 0x268c67f8bc719e6033c27b809b220d28061be8955173e311c98980ce90e316448dc86fd0dfe21c45008941142331bc3538c72940334843538d2490e349d42b68591260a066c1a6837f10e2471a238d275069a164437e86ff0dbe1b6c38d855f0a46281429c930502960c9c3ed87d710da1fac2388a0110e328344388386941b3c7c2738591260a46e494c84990a5249d40cd8287141a148449e8065076a1a9c06784c5088d28368dc849924ea0a1c1849277098a1bd4504c4990ca20ef42234a058aca15ac6ca49fb8dbe1b6c2ab8555029610b419393bf0c8527d6447886d0c85269693a8591069a26944fa894106ca316c60d856d260a052c19349f5a4ea0d342c88d09185215b4982837302960c9c64349a5a4ea0d344d28c2906e6246c64349a5a4ea0d342c8894106ca246c60d4471a4ea46e42c889fb13ea49d48dc82870d0a268c69089a518521ab4353837b06e6033c6928c870c861914216821f19e62f1c2ba84c501361a0c23849fba3721a1493a8a0106d2348468486a7253227ec6924a01a3721a146378c5b0d4e4a6463989fb885a190a4fac2870d0a25041b6836518de255c4aa8c1b0d5a1a9c067814f18e64f043228b9f043a4c4c62349eb823e27d24ecc063041a00a406749d5912a214c2f4499b8aca1c44164814f21d125e634f872892cf137c37a4965808601fa4a2c3c5269125061b4872c927b139c2aa8939a5f6148249ac66b0ace0f1497444f58dce13d42f449138122023c926490fa0a23a6c1ff90588ebb02040f5875d01023ed446648f79ce240241ff900a91bb216c3d782168ebb02047da870783d618c21eacfff201a1904809424390aa220204ac75d23010206040809513060f544a489350dfe4e5446e834d0e0a1c1c37f86f712264b6c047808d112a224c3e6824310e61c44372870f1c1637d46fd82f704d2073c0c281010f0d090e4bf8913017e02cc045808f11ee0afc14c8efb0486407a46ec08107aa25fc4a4893512264e5405f80b30052237447b47078aca15ac38348dd8532082c15f88b99f1a400417890308e0f259476e89668b5715ec2d5465f8dee15a438343d59292020449a80bf003200a410588f707aa07e44bc861d03dd0f5648980910116006404780291ffe3bdc12090010d9a1b3c0f785f908de258204ac081126a006401488b9127202544bc8913018202fc0598091011e25fc47b82bf13aa0a640fc9003248a3ff44bd86b10c82401204ac0190052187c0f7408187aa14ac1ea80950102279c2ba865f1e3e284232fc93113be293433683430592053c2b2899b279e29221eac08111ba025416483d513ce28942bb865f240a292232fcedd142215844988669043e3b745088343029e37e21eac08111ba24c41a18a25012a0b24389894914021bec2b3894113b2243c526866d111e21b432f8a49043e4ee41a6894514821cac34286450b8e28cc33f8a4d144a030405983d50c4213521eac0910116023c237893d07aa12a44e849458e02172c844465f8122023c33a865f0b86176484487011481243e04088dd140225045128567126202544a48091011619ec48784710ae228440a78a371289243e33d890e93b3024404684d909b64b1c508490f926202fc048808f00521b1432e8a49043e082c047890f13aa187452081f91ffd275600c802903dd251672c8a489283020446e89e6927b087c815491d823613e246ec5271292030405e80b3004e00649c3852d038604a49d1814f140a24744f588dd137239640d9811f141a13542548f36859b15c4166491d817a02cc0138019123a149c0e18129141124e631481ee919b14b431948c98d8a135245cc0bf0c7b00a410542cd8122022c1668425083e11b2166c0c101660244045802b00320b341f1846d08e610be36584d4859b03040598091011619fc314939c848b0afc1ce40958102256c04a8245270e2502165d32b0b5109164a280bd0166009c00c808d029e149c49e88cd038604a40d98097823e3c6a04ac949012a025c2ba8938812f053c4ea8910810325249ca863d119209144a289d9010202569338940810324f42b5939906861bdc389814f09b622944198867124a150c49c8483029e24f42b5939911720d0c0458081011e02344ef857512ae12f44a9821f085e3b7c7b68df9012a025c0c686e9059a0b2c32287370d1646224efc5751469276676e85731282053c4eac08f011a3eec10f8953240a24e2122d395129218f446489d51dba276412293071409091637b80bf0116023c014808d0aca053c16483430e263eec7708f6f048a1c843ef832705e2082c7db49d98c7a4e544a482c906861bdc389808b0032023433189d90aca053c3908df91dc23dbc3ef8241064e3f041a682f107324e047db49d99192275476e85231409275631e88c9142a27544ec89f313f615944ef49fb843e19a416483431dd637e24ecc3430cd23b4a4eac8c9142a275450e920513b1275650a89d513f612f44e94eeb829e277e78f89ea93ab18f450a83430e2615ac4ea89df0dfe1bdc51a93af0e0d275631e8a150ad61bfc1a186f70e2612f44ea86630e0d2756048808f011a197c377855b13a912f6048808f248a022c01580190cea12f2768c6850e5d39663389260942b18f44648a150ada15d472c82c9043e19a42af834327a237e272cc63d119228542ba856d0abe)))) (q (q (ReplayFast.packedGroup 6 0x4ac46989e300c6017c012801712aa39c474883e31b7a289a4aac9e300ca017c4aa5005a34638e633d88d6825743a4095495587fa3a4a4a3c05f1d211d5e03287570802100c7ab475780ca017c71d83fd1c71129e030805f200904ae293870d13c6017c012801724c2289c253852d07c604ac4dd89ef220e284a095c52d004a005c4f18a2707c61c3409588f900be23ec88389028257289c3ab85fb0c4604ac49b84a912a904ae012801707c60194030805f00aa07cc7248e911d2604ac23d83a107fa0fc445e89b3137a20041e387368eaf009400b83e300ca017c3ab894725b607e47488e9307fa270296dc05f126e441e1e28e908eaf441c47d44a793c64984513870d004a005c29683e325b626ec4d989bd126e22f406f80c5016a01940308055002e008c47c81f903ea07cc03482151382188c4e484a70cd64ba41e1912f1f2e3e341f882bf0ffe09543ab8ed4a25f04b4095912ea5d3159c7ca92e902824de296dc06525771004201904a944f289c48588fea4c31c3493080c3016a018c0308f830282070c7e552b58e961ffc1f5526180c6017c738524d804a005c2fa83e2a47319ac16552198d021c928d1c8df095223b2485c62d0c5223e4254890aa1d30c646fc4a3985460e32513c61f0c52289c87484a912aa07e451c4df587424ad2513c61f0c5a37d24a3c94703f2289a883c9f703f224ea874c94303f2285a85dc943142e07e447f4f1f918a3c7c465505d8aee4812802cf11200a38d4030805f206304f4724500580c23c4402f8e649e2340140a081431e214016797813f1ef1400e8d182069ffb031c05a84cf085e43ca7dec13f1f313dbe2838724885f031c05a842e9edb02d406384d5099e1b3c86492329e5b018402f8e511cde04f47204f219376234c0dc898493c71c344f14f1f83f2239278dc24d05753bae031806106e63b4e16b831493c714b429389e29c170194030805f1f2e3a4c0a08fea93c7031c06280c3016a009401080171bf2278c311862907c63bac26788c90d9e1b2c3958ed31c153bae032806300be41548078e97209a0ffc47c8df5926e07e44e049e3818e02d4031806100be135482e8f99201e3a5c77589e320920bc446588f300e224da4f1c05f1d2e018c807806520aa01847cc80c300421c9c82f82710bfe12244f18fc3010a06146fa8393206e037410a8caf22363c2e00983f29beb01847cc8185010a017c74b8df51fda036c8944eeb80be3a5c031900f018a030c05a81c9058637d481b821511893b7e37d93b89da71c94864839c9c170df46fdc2d102520ba26fcc06300c20b3c1884df580c2017c7cc8e9702823fb26efc06500be3a4c10a9034947724d451d48c9818e02d44644dbd80c601841b483129b2b1d44402840107d6001c03a4d8783024aea657c2632599329e131911a98371cd41004a41a1ee0e1a51ec27104010a7e2579219103d0106020829e946f011c91c4a358ff6204a519d0bb07f1289624e83f8942b17643304a118c224dd2506c0cb01760722505c45714030ebc22249fd84ce035c8ac45518aa2057a4f1c365264126960ee820a92ff10cc3498843102d255e29e8152925b06140808134910b01640c68768907713a41de86f48fbb154c84a47bb84d2081a2cbc18b02690a962b884390b2d0a7e073807c852f01742ff80890c82073c14b911b040222143d3829f0fce1a4a14bc29704461eec8ae87e723120a94349429785320a5c79686928c9706e4238c5490e15025e37e86ff0dba49d48dc8591069a0a1c04b84710c96148c41d8ccd12fe25f460d8c87195e1ab41bd80cf20e6329c26285c1034a2a8c2b587dc90771bfc93a80970b2211c41b98c2906921bfc37e92752372025c2c884710c96148c1b98c55050e255c1bb895518de1ab40678c29069a1b742b58c47098a17040d28a8d0fbb047c1c384f910561fb2325c575194e0dcc623447192820d9460d4097868a49d48dc82870dfa269451e86ff012e28441bd8a391bbe1aa4067864b1b7a11c41a685910dbe1b7436c86f7029e0c9c3ee87df10761c842a38663085a278c4968d8693c71bf42ba8d86934b49d437f86fd2372025c508837b0c9611c41a686df0dba1b6437b86ad0d4e37040a783270fba1f7c41d87210a8e26942ba8d8a934b10b4331927523720a1c5218a45019e16446c5892d898a170496490ac812f192c190927523720a1c1a685910dfa1bfc36f809718de255c4aa8c5b0d5a311c496836d18522a340a781b10faa0c9a496c57506fa033c438c1bf098a170204bc471012e15cc2ba89a4812f49d41bd83692372164404b80bb092607042e04097a4ea1b7c37b86d9069a11c49be8097125a42844f14097a4ea16448dc82870c9618ec1bd86b110e2148c1b486df0dee1b641a6847126fa025c4d2cd75159a49d41a686ff0dbe1b7408f89fd09f24b4c4d249fd93fa06c498e49fd8dba20a44d1c11f09f1025e1908a01098a033c00b802113fa268c505815f0b7e04a4476814f0362025a500c6dd0db2170450090ad08da198c34183c1115628bc5f74a0181d20702438c44b218e176c27492470a41192e238832124ea46e41438685069a164437f86df0dba1b6436d86f70ada4e6c98292990a46052c0cd842d09320c9c3ec87db0fbe1f5c415886d0e421fac331887126fa192c10e8a0106d228342e081a5070e) (ReplayFast.packedGroup 6 0xfec8d28f4f05de4f347a283fb018e02d402f93e71d220ff474b84d50c3a284c1e28f5913dd4fa633e8724a7cf0b9c17753cda79a3d96177806500be0b9c74942ef9eca0bbc032805f1c764f367a78f449ecb0bbc03285911ec93ff61fd8025002e38de2fc83e09bcf48cc26842ef85de0ffc1fd8de712fe38da7aec21511fd38de1fd83ff080238dc7ad4f4591be01c447f4e37804a005c6f4c0231ffa40126f3c3fb05de0ffc20085231bce40147ae4de78a4616cc7a242f5a242228a177c2ef0a5604aa177cf4f00be390402f83fb0a1a0bbc29185af0b664f9a177c05f1c6a0fec51193cd1c7e1d5c23d82f51bce0bbc2fd85f90c690bbe46082ef142d379e06180b500be038c0728e2f1c660e540e442f580c2017c71580c3016a062c0bf8e3721c638ba177c05f1c6a462c6f480631c6201847158de700aa0bbc17a8e43058e3c728c5c05f00c638c406280b504e209bc1318e431c6e462c71942f5a2b245541f9801107520e9c8a382f527d10bbe2ff827122b245541f9801107520e9c8a382f505de4fa6382873b11254f9e71f875727c749343924f4f80be16842ad8f4f02564f8c9e68e3ea7cb20148aa90c122b2002409853cd87f6031c05a93cca7c71684173812b0ab63d3c1fd80c7016a017c74b93d709a94f864218696a7bf171c33385eaa7bb1c2c47753db8042005c09446018e4a17f606280b50d9a18e434082be8207098c02a91890ed2329c39b911d0c0217f4081810503fe1cec89788930e0a23ba9ecc0c7016a4f529ebc5371eb3141c9194f4f9eb20b9c7a753d5a46613529e9c5c50bd14f4613791b6a79f3dbc29b53cd899e10bc9e0d2530a6d3d662ad83fb0256031c05a80651eb23d8c9e084d4a78f114c76353c180c6019479f8f630d9e3d2c10a890d0e16227442685a70abe48ca7acc55b07f6009400b802307fe25fc7ad8f591ffb14142fc83e1214207ba7afc0c3016a07227acc3fb07fe25fc7a2d0051eb525fe06380b5099e135436788c900c64efc79e8f5f1e92037410a897f27663d624bfc0631e7a17fc138848900c23c4c06380b509aa1acc06280c300aa00840118089074a25fc31d86411e8a08d411e91151ffa06140ac8f24a767113c9194f4f8ab60fec06380b500ca4ecc7a98f5109aa133c1ff8f4f277f117491953b38ab64ecc1fd812b00ca14dc2848f6d26214ece1fd812b00c24ecc70583ff0a6e14249dccf95276b05047f453b38ab604ac477870b113a21342b485a6a763019403183ff0072402c7f5903504e2036c03987530f9606dc1555311a0aa48061ff904ca00b009400b9200995f32bc00683f29f630194031900b0d9e377a4aac9550e493b9e23487249217242c7d881691de5242e0b681611dcd156e48584030ab60fec095806500c240149889399234a3e740a08ff4a733030c05a81c293c31c9433f867913c14c46802890b0ab6030c05a80612622070c5165311828605049884a2d80ca01847be813f1e69275639283e112ab198c33d8955149628b42e389d50e154016485900527314e8e2b892aaa73722dc4275399880612a41fd812b11de235c385889510a64e64471853725cb137c2bb92e4a73323b49cd88e50d3e4e629cdc5c50bd94e6603280630c36170c2ec85e90cce23a28d1c71b0abe159c2b088d911b6137c28583d911c617a42e185c70b8a23a4472869b08821962802c90b080604ac47788d7200a1c2c44a889d105221348d1937d8ad216a28d1c11b0b4a13fc92988d8921701942ad805f018602d448581c31cd5242e02f855b00ca0184726817f02560fec29b80631cea129425591a326fa38ec07f813d121609c41318eaf0d8e3a1a9bec50724a206cc46b51a38366468a74ec5fb0c6d156e254855b1d3a468a871c39103913a760958a4b1cb71c2c44e884d2211394e99087248ec71d8c218455b87fa100425284ab095204ac061805f0042394c753937d0ab63a740ac8e5a9d3b017c0308e4b00c639cc02a8085030a22c474e87271d5209c42ff8fa68ab7017c75384e10ade438c2ad872525b7031c01292daa1c714e402f80631ce6154c75183a50862204c8aa936f21c63aa29bec3fb0a6d4de61d28430a6e317fc34b4e5387f604ac7298536a253061489452ab81864aaa974c56f0e49394e1fd932125d138b670e8e2f1c32058c7164e1d9c3a387c0b48e529c3b05b40b08e1ca643009400b867b0bea0f8298ec0c3016a072425352db8cf619c4223490b916a449a45ec27104c63a6c3638e828257278c095870d117a4b6c293890aa5d31414392490b87f6031405a806500c6017c012801725d23a4c80592bb07c618a448582c31bbd4ba61fd805f004a005c20083fd24023a4296dc70d00be030c05a898f0392237c705840103623992790d2bb1d2522f645e90e90256234c38680c5016a018c317862711a2231447682c31e3e0a8c80048bda1d214b4061812b016a072438689e300ca018c030805f00aa22f479089371fd63f2c7328f791fde11ec17880df025a3f9c3938ff104e21cfc9b652c38ace16a2521c013000a4b0a4aac67b0cea290a095c31d0256278c4aa853311a6401492988d6a4c300e403a83cb0ff21d32883c2b50739289e2018f9c92ab255409589e30a5a0194012801711a6100420191a30c520f8c825495582562554313806300be39c46de8f1e92ab)) (q (ReplayFast.packedGroup 6 0x20c9e34df19ede4f6a657c4dd08060b8c032905505ce3d8a505c2f11141278601080170a0e04a227dc4dd08060b8c1fd84fb05ce01947b1870d12a913ee26e803908060b8c03582ef07f6031c06280b500ca018402a802326223e5c36591a509f6063426890531fd61a0c33a84650906036c11a8f01204e09a43ba8241057e40d24aac0c7016a1b2c7ac44fb8b7e10ba26ec2e300d6019482582e71ead12b644d870a85c701ac032806107fe100417184dd095a4c444f08f94895b10041ff806b12aa137425684c30aea0fec3868f4f0e491376171840107fe01ac1fd84dd05ce13ea4bfc0c7016a25fc26a44dd87f6019403093111f2a3db49da42e3895a10041ff82ef090e01ac1fd80c7016a0194031805f00aa282c0c682e32622402426e84d511921b3c48790330bfe037410a8caf1d51137624384dc85c70fec03583ff080212b41718df1098625564aa8f5a9be319ec27d870d279d25fe38693d689f725fc7ad42e385de0fec03583ff080212b45058487018e02d426e84d51eb60ffc177857b05c513760c685a10a56148c47788d90e16225441484fb09ba136c280c1310b0221143bd42e380ca018429085010e1a0b8c3a288ee941715ec06380b500c23e547cf8f130e1a23bc50584d50e162254414852305c7236417192db09f6136437a4a0b8e1a130c29b850727b127860a085bf1fd112b620083ff00d60bbc1fd84ad090e031c05a806300c201547ad8f131e7a25fc268818d0b7e16e43678de71e663d24762814101063aa2256c3fb095a25524eac5370a0214824aac40107fe01ac173904c895b031c05a84cf09a216e491942c5858a133a035c3fb002e009471b904f00d507ee030805f03060634722406b85de27547a884ad03f61684243805f00d638fc72984610b7e386471780d5141501ae7a8870d05de275425681fb12aa06342ba848707f6018c30089e11c56118422b8f411be637c47a68f6901120e940354e2b80c601547658ebb1d7e11342df8ec91d7202240a08ea893c30fec243857512aa0634386860113c2130c1fd85f90c7127864f08f4c92ab15d41fd8061255a3c5a0fdc4ad05de27542438f5107f60f04030895512fe3c5c0c68e2b1d96040e2338ee680d7098c10a80dd00aa3aa48ac806b22aa040c1f9800f03f6451a715c3fb078225fc38689e11e9a17f4392850521652786069803500c63d0402a80170046098c3ba823d0bf207ba4aac05f090e018471f8e2b1ca61134230818d1c7a386406380b509aa017c0318e3100aa23243678e431c664dbc8aa89fc895b0bbc4ea84871ea20fec200895507b212b42d090b2895b017c729918b00c238ac0c68055095a1cf406c8e1908ce278239ec73d096512b62568a0a9ca7020c0448e1908ae38f2505c05f23160184715818d00aa486a4aacf510e1a0fec012801707c625549f385051ca6148c50f4955804a005c1fd83e30a0a3d4438683c1095225524eacf5107f60f041778065004a005c7b2904f1ec61c3450585a1095242cc28289e113a9282e032805f1c763d5438680611e2a063423e80df07f601549e68a0b0ed620942fc84b327cf1acc31c53cd8a72019402f8e3b1eaa018478a818d08fa037c02a93cd27c71dac4228580a79b02d40328017010602247638f6108ae027a7aac06300ca3cfc131826f04e23d2c7aa8f67071e1b1c73e4a0b818e019404180891d8e282c7b052ef843e41b23a2c7450e154b6e03280610dde14827a8cf511ecb0fec7b292ad9cbe1c927a8c06500be4ab42848e351ea210047a952ad87f63d949f1524d908a16127b2c3fb1e8b14148024eb18de61482754c0dd042a098c751c84f224e1d2c00180729d17073c88d4e8184d2456a72fc0c7016a117c99084d09c5315d41ef4de7802e4fa497749ef8f420802177c9ef05de0fec02f8f451cbe16cc2df85b91d3239bc02f870d1bce18047454de780c2017c728817f01c2031c05a8de700be413c753872500be018c73c826300ca3ab4062805500464694341867508ca3ac411a8e2909023a0401e82410ee9397e7a282ef00be3d9472f8eb307fa413c7534e7d818a02d41614e5f85de27bc7a28f6507f616d42d78e5f07fa017c7518e7d209e3a42751c06300be413c7394e7d80c2017c392924d1c9639a40bf870d052f11ec02f92ad1cfa09a42fb86390d824b6c3668ea91d460a5c74252ad818a008c95682350ce219cc31c52ad8d0219f431c524d8a12493272fc9ef0b5e1c947a2805f1d2e1c341fd8e5f1ff719fc7fd4e5f9e8a017c4f785b51cda031406180b500be005c956809f1cbe058c7134ffb8cf618e27b2cf451ec93dc62b18f709e8b27bc1778f450a463fea8d2c0c7016a1b2c22884d09ff70ffc20183c107f6031c05a806500c246942d985bf0b723e947fd814111b21c9491983c509a219fc47151a580ca0b9c9884f4593de0bbc7a285b300ca4f9c82792bb20993fde7f684011fd53fd67fa84011fed418683285bf1ff1413e28493da9e8b01947a282e720ad3d161fd84011e8a16e4291904ea07f4184958903ea09f031c05a93e3209e1c3491987251eb313447a7c67f0c713d168328509200927be7a78f4505de0b9c7a7812b14463d6450b86fd0e0a225441493cd05de0fec031805f1ce23a642ff8e9b11923a5c1fe8e910a1227bc27f85630b32280a7acc12b05de) (q (ReplayFast.packedGroup 6 0x1840328f97027e03fc1fd8037012a289c82a80df0ab6415c0c6847d0626030c05a8393038d0c4e03080651f2e018c80580550626411c13782f11176450a2adc68100ca0fec171803d006e02540308f97027e289c82a8063201615ec095855b1446377c6f8834d05e20c4c4a14df180ca40d40d290470726263c9c4838a9bbf0b8c01e806100ca1a047cb813f07f600dc04a8a2720aa15ec2ad80631eba402a513c06100ca3e5c06380c3016a01542df8a27099e13544648f01089a1acc7d886cf20b2020c069905300e640d413384850e961d4c42787cb031a0aac82b837f24ad28b680284f10245289e06380b5002e48b48cd468187f61a044bfc70d004a005c80285f90a0a0f8492886388d03025406180b5038602542dd8725012a1a04463c39124e91a0604a82e3007a1d5c386897f027e23bc0d288d10d02148c46c46819c7223b43858895113e214c3f98681118e23a614e834707191a0633186810cee238c4a288e892ff01940308a271f451d5e06180b5076716fc0e142c1818a02d4012801726420b04341868107c106a606180b507650256171803d00ca06a47f587571fbe025412a80b5002e02721adc7250d9a0afa04ac0651de601847be80ff00c63f3c08d8a2d018a030c05a80211216055c190897f1fe6062c13782f1253a1de43f2835b06fe0aec11e824d012a3f624bfc0210186055c19080c5016a01941c793631fb2463c04ac06300ca3f3c0e7826901a602523abc03d00ca01840d48f7d01fe018c7e7811b05c628b4061802122c2098c3a587b10ee24a747f987571de6242c9b181571fb20c8498d4757807a0b8c0d480651fd6046c51680631f9e45843a587530f9644d4131821501ba0fec05a8017013a08f415486b300c601947e782511fb2456c3868e9c8c030bd48b0446980ca018c6ef900a85eb03fc17a41a98eae0b8c01e814301b602d40328061002e05b40b081a91f463c247e4817f013a08f48af80210186055c190806100ca3e8c031901b208637c48b08215236e1d2c83187b126c64c6481741a9807a05b4171814301b601941fd80b500c6018402a8017080625fc2348f971f0e3b647ce809f013a119c3868457047a18047d08f8f1be2022423c9161042a1d2c3a9884f0f9606a415344698042030c01e82e3080625fc0ac816d00ca0fec05a8063002e388c77c9015013e11a471387249c4700f407f80c300420b8c201897f02b205b40a1806507f6388c7808f050e1a389c3008eff05ea4582713c025002e15c4712c50507bd388e05a8017013e027434180c3004243cc0ac4df180ca0084131826f04d240e49b1902092ff058403280b5002e242c7e28103013d25569d192328eaf00f41fd80c7018602d403280210eae133c26a842f246615c40ac890a885f031c05a83fb085e460c26744658b7211923abc0c30042019401e8757121605642b6816d1e020fec39285b30e1a25523abc0b5002e027c2ba83fb08c90b8e02f8065007a3a4c1718e6b02da389402f8065016a005c04e823d12fe1d5c73f497f80be01940308e4d02fe03fc09e81310ee645740318e750186008413481cf23020c840ab81611cb91d5e05a801704a2027239bc087039e1cda171c06500be018472680ff00c6019402f8e7500c2393406180b50042477c0e081c31d5a0e541c885bf031a3a1c74f8eab04c60394178847d1162451c72e88bb1da6055a035c025002e15cc714403d80d600f43ab82e307f6031c05a84cf0e1a25fc657c53705df15dc26f850a85c7031c01e80b507f61d5c26a82e300d60bbc032806300c2017c02a80171d2639c47248e91090e06341d088c90d9e243c74185ff07e6202471e8e2113ab48bc919475785c601ac032805f0eae3a4c74883fd1d2d1d5e03582e30eae00f4177857b07f60194030870d13a91dd6032805f1cd239b41fe8e6a8e7b0ff473b44fb9c4e0ff471142979d0a0ff4744403d85c601ac17780c501860194030805f00aa008c2d084fb1be238c465782971d4239ac7268e3b0b7e1c940c68eab232e11f47128083007a03647218e8704c61cf43ba86b5047a09047578e7f0c9e08d214bccaf07f6018402f8f131c9639a40c685bf0e4a3a9429582969e273c4c2df870d195e0fec78ac7250af62552789c3fd090e32bc2d080c50186017c02a875713c239b40c68725232e389c7218e891ca7493471e4e438d9a426271ec08304c6035c3b54e319be20b8c035806500be3a4c7488e6507fa16fc74b4e2ba6c6395a6f3c05f00ca3a4c243924c88cb1c9406380b508ca379c2684df185de15ec0d2806b05c632bc39283fb0a562552657c021002e16e42b981290ead2786030805f1c960ff4727475780be1d5c71f49558e4625542e044dd87f6018402f8e4b07fa137472744fb85c601ac1fd806500c6017c73a8e711ce60ff473b84dd8b721c3465742e387f6019403182e309ba100c27d900b1e7e406c38689e1195f255439244fb89f632bc6f88df38b721c926f8ccaf05c60fec6f88df300ca4e644bf8f349be70b8c1fd80651eda3faa6f8c0c7195e02d41fd84d50d6613ec26e803905c60bbc0328055034a036c0c18df11f62382c46486cf00e641649d8874b091609c4460884e9be3060c06d80c7016a1354267806500c201546f88f1502823d5446486cf1ece3d2c245821500e61d2c9b3884f1ec2) (ReplayFast.packedGroup 6 0xb0226ec3fb018e02d4012801708cb133c71b82c0885f0a5c01e806100be10bc0b68e1a885f0a5c0358095058b0fec21782c10d023b9c7fe406b852e025401e83fb00d60b141ff85b90b7e018439284651cbe3dec0b68ed6858b01ac14b81a9012a37cc1fd8e5f09b901ae14b81a9012a0fec160870d0bea025414b806b058301844f083ff08023e7a14bc09500ca0b1414b83ff08020b0439b85fd1fea16d4830818d09f517f639b81a9012a0a5c1ff8401058a0b0438683fb00c6405c01e813f02fe180427d903d20ca17f42d787248e6f06a404a829708020b14160870d007a04fc08d83fb0a6e4f7426f889d0a16213439b88de85831d5c01e82c50352046c1fd80c7016a0b0426782ef216514062bb850a858300f414b813f116a02541ff82c503520fec06280630b4216cc2dc82c102fe036c27d90190c0222f445d44fb8b4200f414b813f012a0ffc07f848705c6148c3bd852b11b2211447785810eda1c2a160c06300aa3fe47e6818d090e0b047548fdc852f0b1401e81a907f6017c280813d0e1a203414b85bf0b6616e446b429780be0254162803d0352140409e880d0eea16d414b8ea707fa3aca14bc03d03520b142808de7027a20343ba85bb0e4a0254243818d007a140409e82c50eea1cf40d4880d0b42031402f80551c860a5c6f48e5309f537a605a80172425379e09e880d0eea16ec38683fb1ff61c9246bcf151cdd203608d83fb018e030c05a870d0a6e137c28585770386133c3ba4501858a06a401e83fb0a0242cc08d80c3016a017c010801709be142c2bb856f0386056404f8e1c8a03140429588ee8a030b1401e80ff012a148c46c870b112a20a440683fd08f6377c2d0805f11b61624753818d0a012036385889b101a101429188d911ae0f14471876f8cfe41ea091c1310ee61dbc0914ddf8ac6136c27b48df91be15a42d6476d912a158c26d876c8beb4c842fa863880d70fec0354a2d8e1a18e2513d32b0b59278e2a9815892ab05fc0709126928f0bac987473d80c6017c39e8e72921f16e485042c1818e02d416048c98b721352160c70d0d9e17f416048bb82fe03fc45d91490f3206ec0b6837f23323bf245ec0b5002e490245dc2e3253a40fa39bc3fb1e8a025420083ff007a030c01087370ae205640b08fc68edb20a427b4737812a0ffc200803d016a005c04f816d1e0d156e42687f0835300f408d81a9094e017c04a83fb00c21cdc72483ff08023e542ad8fbc8e6f00f40d4813f058a017c01e811b0352129c04a83fb128e0ff474b85bf1ed90b1600b83fb004a37a20d4c05f03520fec1628e97012a0ff47488737200a030c05a852303851cde0d4805f058a3a5c04a847b007a018472480ff1cca22d40bf80e32502017c0308e4902fe018c738805500424564137826902c23a3c7158e7a858b017c03081a91c920b1439b87790ef64304421876d1cca22d40bf88bb0b4216cc6f38e989177017c0308e4902fe02540318e7107f6031c05a806500aa135446488bd0d9e243c741848901c202c23b6c09500be018c73883fb018e02d403285bf09aa232435988bd121e12249b8473787f6031c05a88bb0b7e133c02f81a907f622ec2df80c7016a13543b68e2127661cda3b6c4630ed922ee02f81a9007a018472480ff1cca05fc098476d818e466a39bc09500be06a474a8481011200f41628e91007e0e840308e4901fe018c73883fb018e02d402a816d0e6e39942df84d5117a1b3c4aa8e831cae035c0c29188858b0fec06380b5058a11743b693d48e6f018c02f8e71018a015401188110eb21cdc2198e7b0c7608d411e824d0132035c741476d807a017c0d483fb0eda38842df816d1cc90b161fd80c7016a009400b82c48edb397c06380b508c2133c035c06b0e4906a60d4806f11891a06012801708ce38920d4c095080200f41fd806500c6005c01181a90d024c448079161206e40142fc850524b607ba340c03d035202541ff83fb018e031405a80631eca40248b0903323221b3c12b82c19be613520d4c1a9058200f404a840100c23e6407f874d0ede00dc1fd8a2c858306a416083fb0ab7031c05a85bf08d3133c9df84d485830b0401e80610e961dc404a84011fda3e64189c17f05eb03fc09842c1807a046c03083fb012a10041ff80c7016a397c6f984cf09aa237c23082f5058215ec4f193dd112a2274429884d2346169a17acf7902da3b52160c03d0e961dc407f82c11fde0b8e0c6813085830bd401e41a98e961dc404a840107fe00f4030904d1f2a03fc0d485bf11463fa20d4c09507fe018c8048401209a1d4c3e5874b101e44d41fd80c7018a02d4032805f0046135446486b30d9e243c81984890bfe099c10a82a922b61a4c11e935f2049025601e83fb018e02d4032806300c20b8c04a868120163e5c09f82c1257641542df84cf09aa23243598fb10d9e416481a826701ba45843a987cb05560dfc0d49232858300f403080650d023e5c07f82e3027e00dc1fd82c10eda28b2160c68105c600f403080651f2e04fc07f83fb006e0254513905501be11a42da9057031a11f418985bb0ab640d41c982c10e49156e03280632016015410a8263273511a6171868100ca0fec01e8037012a01847cb813f144e415406f8063201601542ad9057031a11f445d903508d2098c8b0939b0e9522ee34082e3007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c85c9348a73b1f0c42d539b8ace158469d5399a65e0e129c7c29d1dc74d0c439834d1dc528ee2548a3a8d7324d435c53898a32186a9b8c88f0b8e4ef29b6c5cb0e021a1c9b2c1f90c054d7e395935d893e1cb221cc59b087215629a9c4991e914cfe1ba872b05024bca7ecc3b107c136067ec8d80a67b1be47ca533ba636169a4b9c6f712e54cbe3a187eea657032c2675329869a4bca990c29520d14c6e34292a498370a8c60d5015868e06e480a8720a6330a6435d531189d21bd2980c29918354bde274908c91070a7444152f1863243fa976c8330a854b862bd8f30a5bb0a7435d487d90ba21f2967c29d05322cea95fc497088d4abe3428728a55b1ccc3fb83caa55715ec39652a58af61ca294fc57b12f14a6e26d887aa503174437a476d8eda19943348beea4bb0a6497c52578532091a926c295070949066da84db1b4148ce0458091016603049ce48d3807a234a917c2dd066d409e24b9026a45b172c343864486770ce419d808f05b9486e046808f06750b7616e82df0065484e0449328a41b0d941cc51b7913e4bda7bdcf7b08e5469623980ed09a9468e13a8234a3370cdc71b86f4a32f0ebc2234be197c219a43328be2a327464c6e0866917e9464e332866d17e5362e6c586690cca303a8c8cd8d0cd22f928c6c6650cd22fea8c5c2d706e60ce28c2c2d706e60cda81cc7112071376643987eb0719362e6f2866d18192f866c5866d17c130066ec866d0cd630026eccdd90cde302a8c1c13b0a413b5e2b48ed6a2d70a547ed4ed58ad23b528b3c5dd0de9456e2b485651b69453e44b9104a20701c40a450df867a0ce413f8234a16719ec92950858ad23452840c9791aad40be333902ea0f315a46bf4ced8ad233b2835c295211d41966cc8e2317d1418e33e92f0a0c315942b48d90a0b3069477c47418e821c1282bc2890da1414e33390812691413e3378872a0970f149a48a2f945e216241bc701106d411e1e284f6a07f21543f6503d80a60f8a81cc4db1ff940be3348bc0a04f1264394502590ba224a810c5c50dfa420a80dc7010e75405e44a9104a02b1fcc8bf500581ea497415d4ffd8df64e3a7fdc09302f13fe626185c08f0320c43c081489feb06c48bf4ff3836e4b7412083889fdf012c0514fdd8296155a7ecc6671fb136066c0866f17c13f663348bdc9ae315ac2b48d709f9b012c04f4fc9836e47ba7e3c7950fe606dc1a4833d066e052c1a692dd0712024c144825c9f8b199c6c24fbd905e13fa397c34d0e5d3ec60db8f5c9f530dcc3964fa1a5da13fa7cfc3b5092a111a7cec03d13753e5638785c70cce3dfe85c85ea93eb1c3c2e3866713e93df60db81b115bd3dee225848d08e9135e26b85a89ee70d3c77c4f6d807a273a4c2c03d13093da601e89c28ab7156c1c64f6781e601f27b2c66b12e53d8e0d283869ec313a40194f5da30a1c127adc86710f93d661de844a9eaf25dc3684f558ba2186a7a8c82f10b13d3e0cc810f02b13d3607b84d49e970d943964f499076112a7a2c5c50cd63ea235cc87f0d713cfe3868e649e7b03e41614f1780660b7c78ac4eb0de93c4e27581390a413c1e07291a89e0b199c68648479066211a780c11f0e113bfe661934d197d3bf690683889df3152483a4ef38322033a773c1b7144d0f961f285ea9dbb19946ee4edb83662aba76cc03d13653abe37c8eae9daf06dc0b94ed5836e16b498081729da7076413e823a9d6706dc6944eaf8e1e199c2e392e09d4f37943358dda853f037c14f4ea580a64a6a3d9c1870f65365606f8d94859b3b7416649fd810627f2750c05b26c93a7e0c692be86c309ac1b04e9d88fe464a74ac0df22cd13ee1a284fa9c7b016c71e49578312255a4a2c66712893a26244936c9d0b03e49a94e7f84f24d7273dc0f92321088613582209cef038c8a74e7581c241e2739c48520d522ce24088b2915f09b445748ad80ba22b2300c0530c0110c623c84309cd306744f14e5f84f6463225ec5750979397633393489ca70a149974e4b821e4a7a721c0f122d5222e069888a9c7719cc9674551833a15420d4c60b035138e60ce92a49c6f194c86f4e3184fa4212715c5ff117538a6144839a9c4f07441054e2586d21caa711c66f2615387613b82109007200c000800d2565386e0e8820e9be7213c6f8c00d07d537a633585e89bcf4cf432d4c1b8d7e4cfc3854a3d81ba22ea4f0c6f3062125fe890807491bf0e4499d48d785a20ce245ec4990502195435848bb9486306a3ddc1cf0f7520362cc93048eeb1dd4406866b1b0120366c587758cca199c6c1476d97da19b46d5475781e20b0a39ec33d049a434a121c2430d75154608b85508e6f109c020468181ce4aba300c24d0bfb17e42fac1d303dd16e6270855689f7159488144dd8dea0ec4232c5dd006510c61d18430885f183451242c58bf2014c0f782531be61c9422e84cc858303bc93e42978cea177c21f865883531bbc0ee809584ee0832035c5ff147900f6030805f052e06a404a83fb00d600f41628e450eae0b02162c3fb018e02d4012801708ca0ffc20082c5018602d4030842f03863dfa217c0610eae11747bd42c587f6031c05a93d507f60b064bf82c0807b01ac0308297012a00f41fd842f07fe100426e82c509f64f640b68eda89f701842b892ab09f6117476b81631ee513ee2bb83fb200a) (ReplayFast.packedGroup 6 0x135a4ddc06500c2263e27389698b3214824a1c66f27dd247e2b593c891ff39c42ff8e929183037406d838a8c0b23fc30288c08d1b4e5c38246058d1a285c37e86051406263c382889b0f5a247c14486c712d241a44a149698dfa1c1444f87f312d1247e302891f140e19f4368803d1376275c3024a1385920d3c17b4a07807a26ec302862b14261a345038a1694071814501868d142e00f44dd862b1426281e37e869d1436281c33388532615280e48f8605007a26ec83189d7897e275a48fc68d142e00f44dd86050c56284c2e286fd123e19bc84149699dd61cac4b4834d290d1a36302803d0c4a26ea302ca03142618143468685143e00f44dd862714463a34a4189429d1b181401e89bb0c4e288c5018a130d1a1bfc382889510a63a327afc81f095d3a369ef86a71435280e30286211f39181630288c1944600f429689ba8c0b287c50b868d0d0a1bf4382889b0e8618144c782a30d7619b4335891f03d6284a302c68d018e03143588a170dfa1c1444d88630d0a22546de90bb0c061714509867311261f344a186e905ee17343738605106a00f431d834d0e4a157c396857b0b32280c2a0848107d6200435ec81108651a3635e868d1182285c37e870511261f3471289432176242417b82c912d20d943954e878a961c92196c6770659230650f803d1376018c0328621142619ac346861b1c4a170c9ee89428d1b018c032868d1eaa284c50f803d1376189c511934b290a250a346c68d0d7b288c952812a8d1b287c4c78a170dfa1c1444f87f311361d0c3d6803d137602d406282c305462304a448217007a0a8c032806100be01540fb86bd1d0e3e3c82284251ebe107c34690431fbe40ec06f817f028200e488946bd807a018402f85ff0d761af47c88e8d0e3a107c06f838d208205041d09260a9131c0c2f28630a697287c2f287032696286c318806500c6176430d534b8dfe19ac9a5548580ca018c03094850c361bc418a834d0e16227c7758e250fe625a44c782a3290f0d041c254858d0a520ea41898f1b7b0c5c6de54838cd61c2c1519340a8bb1864a134ed786923b5a6cac47b1b290d860c38360862704f418954138ce251729f2c667282510e62b88438a747199c9d150618ad64182742c4111d093c462b68f10a69f00c49a742c5883a0b12897c059225d14ee388853aa29b09cc8a652398df248e28a1c05922854ade0c092b688df01649f2446d88de1c8c23651538bfe4dbc8a98204a8f3100c01c8074a8eb1e8c3a88073000a0802959c1411b2a100486088a30022000c959546d810a44a286ac04521f5413e37c904e9e471be47914c5385660ab406749538b22170225bcc53096e16444a94c458ada51b24a9d4750b81253e02890d5025113160d890ec896f311426184c5096e15d42518953129e49d4a37852b184e31d4385889b0e8651e2a40c04300f951fe3f38698a8fb1abc395547b8546423aa3ccc7320de42845ce54758aea3112629d4750b6a1cb4629834d184e0d24a3bc1a508e1314e2da8c530e5951d62958c7498b30d1c14e838891cf1a8c4734c5386ca30644a78953037e51bc2c98a8b037a069439484990b764a4c2ac8c5921da148c62950ed8aca136c08f84f921da13eaa39c39728e309ec9ac546f86da0dac067546d8b1a17029bec1b726f951ae6c686651b1d51a6023807ea8cf196ca32ce310c3511ce045809108e5518e09c8310a8c314f49bc545f85b23c5281cc5632071391e0a1813d1c8d4c5669585671a5d0efe27483bea0630b3c98a4247843e091a788c5892609138e7888e65206238d226ec4df09b90f4e1e984e30a15517634d865aa89b0244a26545b83460ce2a2cc5670b59515e13a8236a8ab139c37a5453819a514a995c0b7265544ae064912aa8a702ec15d545183a608e2a27c2d105d151361d78032a8972d8c0fc8d9aa89309fc11d54478c82088aa22c3bb08894bdea1e8f1525ed510e1a3924ca8830a0c106543f89360fe2a1ec2cf0de950ee21e846a9fef3fdc732543985b21bd2a1bd42d0de950d601b8074a867219c3225431875a50b616982d500650b6616c942ca85f144437a542d85b600caa15c491099d50a601e88f8a84f0a141064ea980b63aa2a12c34f06823be2a11c4eb05b61bd2401c05d10055086085810d0de9507e0e787b29c27384c97c541d84f60b0aa0dc4ed088d50662288724a82f136c2b192eca82b00f448b54138b8e190aa08c365066d502ea0586baa81f25ac1c2540d8df23d92a05c685237150262c88978a80f0d9493a53c7a78e377a976d2ed1149501618e8398a8070f1469c540186ea4ffe352872aa7fb131425b80cea7f714841fa8536a7f3466c39853f78dea11962ed8464a2cf459c01953f58dfe4fb21e8c3d10a154fce26f850b0a4a014c1f093f1806207ba9f7c4ad0bd54fb6333934aa7d713a498a53e78cde199c60653dd8dfe420a9ecc667279d12b642b84ac89431ab42504f95a72e1c2a11fc66f0df23e5411f93ad10fd4f3e9e7870aa7af19bc3338beca79f22549d6c85327594f361e28d368f5f216c3d79068a78f3d4472e42438cce0a8c12193aca77b4eb49dac85b10a61fcc43f838512d61aea9d9c85526993d6e7ad93a2a763013c8434c03a1ea377a1f2c2a30d7508fe2e386bb047e0f949d14c0198021994334866718054e8e2e38644a693)) (q (ReplayFast.packedGroup 6 0x4f0456f8a5f277a53343958729069a2b6453982991f220d945568347249a1fac392855f1e453e465398a9b1f222b8c123939d27bd3e462ec94670cb63a1e28c949a95b31cac1a6843b15ca4f0456f8a5f277a533437c8ad9155a0a8c392855f15ce2a6c50b8ae30e1e0d248474ae78e260d048474ad995b212b62568a8727822b7c28193bd299a1be4573831f20ea1c9444a889b0abe3a1c395836515363d6638990ba9d0f53349e08adf0d4e41a45714ad9863a140a256d3c115be297c28194cd06320c5c5738aad279e10ec57282a327822b7ca6685fb095a17bc2f586db0e0a226c3d687430436085c35d86bf01be51e4138847f0e96203c34c486b9d0e186a281d3bd0e4a140c2bb8ac88a074f0456f94cd27ba2b9c3138abd1eb2181c3538ae3277a1c9428182d10de6157c306886b15a2412c26d8ad90b323e062ae92a90a41140e2af86f505d21364281904b15a13d6643593dd15ce189c55e93bd27822b7c95c8ae31eb21bc4392855f05d2046c28393df15a221641e28fbc9eb31ca47c8872b0e523a1e88782cf0a1a1bd2435d3bd085a3a1c43587290a263d642ec865b291e186a7acc42d10d61ca4289872b1d0e409c9de94d327ca186c2ed8f811eb14f9614189a490d74f745738627157a4ef49e08adf0d0a1a9c57193e510d621544a28ad124a62b22743c2cf1d0e1a9c303945526a53a1e30288e1298e2ab481393bd0e561ca41b98a9b068252b4a6990311d0e112aa69c3bb0a9e112a9eed3bd11c218149ee8ae30bb21a9c32d92b929a62a1c16786f5077643fc02781d3284200caa56c7130bb20b3c37a93bd0d4e4ae4a6693c115be1be4394857b0a9e2b644b394ad15a1534e9de93dd15c61a9c95c85d90cb64f0456f843b15ca533437c94d3155a1ca4392872b0a960d9456c8a9b13b6535638890eaa9a71bfc10e8705112a1efc3eb906d153608bc43c8a72a7bb4f049ee8adea9a30d941cb53bda77a2b243418a730cea2b8c21d8ae5299a4f0456f88e10c0a297c14c93df10b61f0c1238a9b267e53441a593b51559534690683651e9643149ac8396848f0d0c12354cfa6f608d29decac90d0629cc33a8ae308762b94a6693c115be533c573831d155a4b3c1a393bca99f4f0456f8ac90cea2b8c9eec5c7299a4fba914c6f50c360c1e0ee8306a0c71c4c1a293c89cbb0074914430785060c1c105443b9cba0f0421d85d90bba176c377897927822b7c47086050c4a2af41e28ac915a219ec2bb85010b323dec02481250065397621d85d915c64f0456f8e5d10ae226c311870b15cd10ee21d862315cd10ee21d867b159110ee9e08adf0d3e4f645718a1f12f210eca478f918a26186a21dc7d3143e09fc21d869f12f20dcca338f91046510ee564860511c219f43118ae70fa625e40d1869f299a4f0456f843b15c61c3c2e3906312ee1b4426380cf06f24f7454350638cfa1f4c1a6869f12f253349e08adf0df212442cd86d120c62b641448aad06921594847443b8cfa10eaa66d3c115be238430286630cde199c3358a7315922b8c57285d908771a9c34d8a1f12f21f4c21d81a3264a25dc87754cb83d60af2a64c0ef03854f0630f862129924f0456454c98cfe2b22a2fd45f0065531e1b489411c4a0e641cb9471893e51c2a62c6a70e51530e2cf872ca983127c24b92b8a8b70674a2d54bf89ce51124ebc1f913ad393602b8e4ca97b037407080e51cd9393602c805d1c9952e602b80dd04c202c2a57c56d02b128d61d18433146a0f2aa09c5d928253b86a5c94af1dc122f636388bca977042408685568d371a6c95c54b982da3b82715c4891c5552de0698076a96b0604071876aa6bb4d7435854b3850208eaa58c70103f2284a8b7d06d069e45ba7d7d46f0e593bc637d856b10e53b96772816902c23bc2772cee502da3eba776ceed1d8d3c9e00f807c9ddb3cd40b18f269dc33bb40b08ee0a95f05a47d554ad829e505aa55c641138918f631e80cea9530b9c1ce54a7842a51d2a52c1dd0419528e0808130a9434dec1194a01892e2802a4fc1d9293b183c106549ba6f64372896c2652259526630586f4a92f00d403a54958cda19ac5e95493816e032c2685197891a465aa48c01b29213a3616483269c8f06740ab4e339d1a391c7194f0988fe12247845491805e0f8209ec13d1d81523e0ec827d0415421e843948d859e0c5c02782e8a6e30034009911a944719cc51142fb89161a6200ac2fb26e2016400a548b88824b1aa44c56d0b1a155aa43c285042152162b7880ca90711e4258544d8ad20b2a9cbce4b0a414dc617b82fb031604c23c0c78109fd4d2e394859924c3125c22251a7869a07c41865113862e43fa875c56521770d1443950698b8e411642b85eaa087014ca265041a1d6150a798c87305961fac2bd8f31070d40ee37c93709fbf1c4c0d98345144d2d365a68b4f0d0e2d4251ec26314793e7607291d09f2314649bd4f8f80ae469a7c0d0f3088d3ce60ee820e912303cc02f81a31121196624083a507d508de11b823303c21962796c10f1cd13c660c681349e1f03b42468453013e007c2224e8d828605047874a238ba6196a50fc69d0cb516e62b785b88d7312a433586b89437037403b4a178bb20cb2503c0611e5a281c79c81411e31281e09f81431f01280e32a8446820b041407f84f893af0b2417b44d78ace) (q (ReplayFast.packedGroup 6 0x15c0bd80b7019217ec30786111d9e3b1c244806f1d6a067c0cc81931d863adc75c8273010a036c6fa91890ed23b148ae88430d2e1acc09b820b291e073475e8221047a0a6415f8ebe826f030c05e8209061604dc98b406f8c1e3b3c3088ec709123864ab98ec71d9e17ec0bd82eb02661dec40483f107e601bc0068011228609cc13695291d854f76064949c9da34f747688eb8a7bb03240a08eb51d824f7475d81dd860a082c28881dca7bb55ec0a08eb50a2e3b1c06d817b00ae067c761827303323adc04291590f424554abf8e8907e601c49ee557f8bfe55f628b8ec69da3064c7688eb4aaf712242458ec72af3144c766514da29a3afa768c1411d7206540cb8ed0aaef10948f0557585d655ce0648e26aae30afc83e84d4aadf003475e83f30bf64e12ab6ce1901b63b0c06481d114224dd4763860f1d9e09cc24481011d6e0674398556ba3423ada3b2c24d057d0406080808502f603243b2556985d6082a8d8d10d06e246c2ab3d0a71c3154a6a948ebcaacb09941398ebf1d9e03e424991baaac7125c766556188f20e8c219555f801204ba7d3c5fb1f4e3b2c13e8ebd04ee3afc1428ecf00b2097c06680b926ee54e442191550d2e1a6435986411d92184476383f107e60fec1d092a109a13e9e13e8ebd010e09dc75f82851d9e016412f80e508fe1ad47d3555d8646054aaadcecf0d6a11fc07285fb04be145c75a80590316556475d827d1d7a4f849bb555983160164178900322b2451c3d0800f040d400e004800b2005555e14195151d75329e04381cf194e085429f8e18925b097c13b82791d763b0c0e782f1040e1ddc4964f078d6a3c1aaaacecf019a02e423f8489091612147658ec71d9a3b241fb83f52aaa1764a098de70b121352aaac599218d554e3938eccaaa303e4765847b08fa552c763554f8282553609d8eb4aa97147c766518788fa461aaa4c4111d95551e89d8ec0aa8b18ec11d5543801e0802214c019012202cc764807d08523b2c20c951f1d8d550602f80f1019d54fe20085b31d9554f61908156aa770604132884eaa73021c1359158a38b098c1348ebf238a3af298bc3b1262d54de76083051d69547e02380e300ba11e404491d91d7e527ca9a951f22b154d68aa8658a93f097c130826304ce3af475d949f1d9d011e1fe8ec5008e0fec03f5533871e3b02a98d15507e1224624388911d99426684c8ec0aa5f0e54760552d81be01da852c40107fa38648528ec4aa570c14760480f8802203a998c26d04464cc43494f1b84ea3c6aa94d48f2a4f0c04760440d874a0e8c7638ec5081a2802745c0871d15549617595239d7a54869878eb6aa3f060c0bf8ecd2a3b145475a551b842a3864a8cd5152a2f428c7655515a61a45a470c530d81ca09c410a84011c55465e22691969123120423d8ec91d96024444852a1889a3b1290fc26300b6446c3b49115039a073c421823d1d7a1a4c98690dd0c760cbc86f480f88f6487c407881b1f39487e13386b508f61a5a784cf091d7247b48cac10f1d6e062484dc5151d993c260be8e4b1d6d390e3938ece80f7426c1fd92a11d8a10642148ec71e1217fc1d0919525423b14078808704e2016c2ff88af09120e84175807b1d723b047218ec30a7e0fec21483ed243e3b2aa89c5ff074212241f955118b6a1482a87c40b085d543606788e724fe124436855098e1e54226bcd0ff1947013c0944acb959635e46b98cef098a328a770c21f207524a67708928aa17143c37a55098e221c4c65b5507a7723a42a82c1410265540e30d8634aa03007c1fc54ff8b2649faa41c48b109d1af6a4186410d7a2072993c26d264d3b9e1a48ee6a9fb449c237801107d553ee19e819b066d53e60ce854d02b553dea7b81b303622ceaa7bca5f036e2952a7ac11502ad53ce0799480a9e319bc847455b8372156c2d44a01808e01f222ac4550a962802a77c1b709f553b637b908ea7570d04164834f275511ce33f8472a9d722ac3c98172a9d3136c4d154e78cf24c1a4e9c56b0ad2274c4ef89f2a753198c48993a888e715dc1ec84729dfb0d0477e54e58af62502a19c677122527d637c89f4a047087c3439022942b02440478a148f7b091c10f94330f794d0e3369342a78745948364fe78116023c9e14f939fce05047c954e38ad20d1438981b71bb13bb68e4875c9217242c7764ee78ad23b9aa70c0bf017a02041be54df8a120f8a90fc80929694726047808d243d22b645691c912ad53762b4856b19554b1e01784ed258e391c2aa54db8ad233e2917c5650ad232ca681c5690aca340a19dc33b045648ba19dc03302aa0ceaa6cc08f01224912a6bc70f0cca4f22a69c5990e5108c6a27804f046153361a5856910e552b633586baa8e73ed4040486581fe0b8a3a3c74710c91fde8e68658879b1fdc1e65177a2ee4412a33c1a326494f760098200a7831ffc3fb446188c24b129dec18b05e94e7606f9478a6cb074c82153498cce4d229afc59d24fd00562e78014a49b1f3445250bb8c360fd431c4231845e08c40f7504b8e024d92573c31d15cd3ef60cb8f4a95cf0d949af872d15ce1caa7c8c3351c72466a573d47324192b662ec85038d4e196a256c34f15cd10ee9e08adf15b21a9c571870f0d0a12b421d8ae514be140c9de94cd0df21c942af831d155a0a8c35d887f069221ca56cc43b15ca) (ReplayFast.packedGroup 6 0x98c75f825f005a1aa4a2ec24d046947161388ecf00de124c8e254478ca61bd29eec8410b0d4f4624c865126d54c7e0c78f0906063b0a94ec183230d49f63208ebca33f11fc24484851d963b1c7648091114d45b6142860f26e944860c58141224245b43a587712a0945b60ee807508023b1c0d4950aa243062c02c81dd0002001c001812f0ef645249bf88090bf6226476386191d9e3c9e23f827322b10bfe761818f03023b3475c80f505fd162602d8ebd010e3b0c3a5874f109e3a847668ec105ff3b0c0c58eb5030e3adc08781811d7201bc784839505fe072419b858902bd286e10a8a1a9da311ec0ee8df502825472351d0991d7110a614382c11d72017c03780f1071e10a416186a3019d39ee13d916c92ff25fc0c781831d863ae4a99806f24d125fe244826d010e39ec76885ff12fd3b46043826d091201740ee876b10124cca73dc05d03ba1dac40484010bf60fc273ac277057e11ec24b87e11d9246ac4038843049a3af41368e5f8c821a62516c26d288d1f862fd87e112ff4dfc75d47e192fe38642fd847b03ba017403785ff1d9e127c13d86b10e4e18ec761835f2382033c75e808d039e1ecc75b435f84de018475a818b05e23b0472f8e7d1d720dfc0a0835f0fc21f8c8a4955f016125fe03782c11d7210a4a8f8ec9092e46ecaa08ebb04f617fc767446f88de0faa0edc6111d7506863938ec2826744743dd406f9cf6076c1fd81331d9607740d08ec700de3aec06584031d8a49ec28985fb0c1a145c7668ecf1d6a243c76882712ab251b4761819b1d6d076e0998ecb03b611f476681a103ef144c76341db9cf607dc75c81331d9607740378ebb03b6021400080091d6e06640cd8eb51d8605044bf929c83b707dc75c81331d9607740d08ec700de3aec0658a2d1d9e183493d8ec503b609bc76181a324fa3b34a3c85a32485076e0d08ec7145a3b3c30681331d9607740ed806f1d7605ec3b082151d7e3b043638415233d28b60998ecb03ba0684763806f1d76016c0bd8ed104e245643a780750006449c0fec5171d6907de0998ecb03ba076c0378ebb02f60b040c98191032a386475a8eb7263e3b0c042826f05e21d848a182151d823b4475f8e5f1d9d077606f80e303b9076e2fd81a11d8e076c70c841903423b1c06580b71e4e0fe20edc5fb03423b1c0998ecb00de3aec02d817b0196076c73a83f925f60e7c1d68ec91d8a022401c915923521fec35983cb1d82179451641db80de3aec13781fd03ee3b0c93e912103b54a2e93d8ec49ceb0684104c4151d8d06860998ecb00de3aec02d817b08f639d475a819f033206840c98ec31d6e3b3475c826f010a168c071884f103608249458e18a3d700e476251e38b4616128d8c3fd249539d60998ecb1cea3ae423d80e3256639ee1048e189ceb04cc765847b00de3aec1608191032a386475b8ec301be22c2487c4871cea3b1a099c13302cb428c70c413382663b0c0ca819f03363ae475a931f02ca1e5e86088a282cb04cc76181a31d9a49f40cf8eb503364c7c0ca8eb901b605943cb8ec71cea3adc042806f1d76016c0bd890f016139d624584831d9e478c764490f80de3aec064826904c64f723cbc1331d86066c75b8085032a3ae406d81a31d9a067c75a927d00de3aec0bd80c9090e3aa48948ebf04d239ec75e416587f61074762803912fe0b8a099c06f1d7605ec06580b7019209bc0998eb5033206840c98eb71d9a3ae404280db02ca243c75f86cf1cea47ac3cb81bb0b4246c28f5c06f1d76016c0bd9367109e3b2424584871d9e3b1c20891e3876a10ba73ac37f2331243e0b281331d6a064c75c80db03323adc04281a11d9a01bc75d817b019602dc10a8381121e06ec2d08e752363109426a4e7580de3aec137805b02f61acc3628e751d9e520c3e2490f82ca04cc75a81931d72036c0cc8eb7010a0684766806f1d7609bc02d817b0f2e1e6c4279475090e17ec8d88ec682cb04cc75a81931d72036c0cc8eb7010a0684766806f1d7609bc251805b02f637b46f78ed11d9e145c7638487109e1f144878ebf042a47ac73a866d02ce0594915490f8d8a1094a4980cb016e1354487925e8267032c05b81331da20504767842523c63ae2099c06f1d760bc40bd813300de3aec178826f02f603243bc87e5223a4f4410a8ebf23320dfc1af53d180de3aec178817b01924f4488b80dd27bb3af475f8e7b849a39ea890d12100f149f60ca819f1d72050475a516f868245ba8e9d37b047546c62418ec9229b103c97d513781c203740eeceb9058238620edc195033e066c75c956b1d6901be0ee820900dd065ea938ec282031844106406fa3a63b3c75a8e191da246c475c81951d86065c76681911d6e0324037820d04164f742fd82eb1d9e44dc24582730ef204043f2884301ba4532037ceb9032a3b0c0c88eb700de076c0ec8ebd067e0c8c52951b1a3623b3c8e9c1d127b946c670c814101b605ecabd957523a60004001914304ce09b4ab68ebf23623af28e9c14100de55d406d817b23a601cc0049382a3a73b4402b806f02f6036caba91d3227a3adc139819b1d8501be0378eb503bb03240ee8ec080df0324ab982eb041238640378ed1028201c47678eb90322065c0e89375263e3b34a2e85fb1d8e3c64243830b8ef620241f84209816e49f209bc4891d9d01be06493751c32)))) (q (q (ReplayFast.packedGroup 6 0xbc2ff8489081a3ae40be87690a2a210c2ab863b0d310bce0da8ecf06c2009c010806f05da033c06881971d76016c0878eb7010a02bc07e802d090a0bcc76385ff081a3ae40be80b10ed21454745913910863b3475e895721ba1a62206c0d105824cdc8528e2b1c310bce0da8ecf090a009c010806f05da033c06881971d76016c0878eb7010a044405790cf1d9a062420641b5804e008403782ed019e03440da8ec3032e3aec02d810f1d6e02140898111015e00bc39386f51d9a06241798ec90906103629e93dd01610d861768113022200bc1b08ec7082a42fa1b0c027004201bc17680cf01a206d476181971d76016c0878eb7010a02bc07e802f06c23b3c2ff951b09123afcaa08e7f01f2386475c8ecb02fa3b0405887691d2a499489c88431d920c840a985390d3218ec2254361805e043c088811305da009c010806f019e065c75d8f1d0f4603440da8ec300b63adc04280af0dea1c9c76681890ed62064a308ec905e719442ab42ed836a3b0c0cb8ebb00b6043c75b8085022202bc23b843705da0bcc1b08ec70b06546c75f8ec1067a49921b0c2f3032e3aec21b82ed1d7a073c23b80bb036a3b0c02d810f1d6e021405780fd0936125424e8ecd1d923b3c0c4853d0c821dac3c38819064239cc2068e19042a3b049328ebe85e7065c75d843705da3af40878eb702260d84763849b092a1274766855d1d923b3c0c4853d0c820bcc5b743618a763b2c0cb8ebb086e0bb475e847700b6043c75b8085015e0d842c1cecf093e12647668ec9031214f41d2876286c3073c23b810f1d6e02bc00d806b0bfe1e9c745880903120d8476683a5092e3b2229dc43705da3af423b80bb036a3b0c0cb8ebb021e3adc0578027091e47e42488ec71d9e3b342ff81891d1510de0da8ec300de077476584371c32037406d8ebf1d720e4c8b1443783ba545a1d4d2b11d810bb60da8ec305da3b041818f0885db11dc05d81b51d86065c75d805b021e3adc04280af003602c43b491590ed644e488e884322aa20641768ecf075212542468ec71d9617fc1b0801300d6546c75f84370c761a4c3599533058510de016945c86c311dc05d83ed11320d821d4c10f1d6e02140578477032e3aec02d80b122721dac40c82ed1d9e45648aa80bb01fa006c0168ec905e608ec19089571d9a126c2488ec71d9617fc1d291ab07da0d8670c83fb00f90bce7648477010a02bc02d876b103218ec179853d1d9a126c76383a508650bce23b843485db11dc07e802d093a127c24c8ec71d9a3b2429e8957074a508a0dac1971d76016c0878eb7010a044405780fd005a0d340c381b505f60ea489c82ed08ee127424f84990ed63b1c7668ec9103214f44ab83a50646160c21b42ed836a044c0888f1d004e008403780cf075244e40da82fb021e3adc0c3834d032e3aec089811101fa00bc01687a322360bb47648875292642d475e85392ab90bb601781b505f6043c75b8085015e061c0cb8ebb00b604440898027004201bc06787a30ed21ee41d487e322720d3407e802d1bda1f24a498ebd039e0c8c1b082210dea1ecc0a9834b05e60bb42e186690a751f2602d863b0dea194c3e4511b836a0bec0878eb7032e3aec01781110226009c010806f019e1e8c1d49139069a03f40168ecd22363b244ab83231d7a511ca49511b9d6e21d42abc44b088e15c42ab487580b618ec32a87c9a83e3af23d1c7a31d9a120c76487b7a7a21bd23d1c51f1d8e11ec76587a309023b223d1c875098e1a7495f43a9836a0bec0878eb7030e065c75d805b010a044c08880af005e02c43db8ecd075211ec28f8ec6875300bc0888113036a043c75b8187010a02bc0cb8ebb00b60bec0588027004201bc23b80cf0f6e3b343e487a3069a00b47659337228203cc75c8ebf1c320e0410a82ab0d660ea476384811d9221d42fd8e811d7a1954a4948758d62205632886f48f6f11f42438ec707534a34aa48a2485f70084013806f01a2077406784931d9506d60878eb7030e0d340cb8ebb022202bc0108027005a01bc76783a901a207740678ecb091e12442468ec71d9a3b242ff853d036a21d440a82fb1166160e31d94931d7906d60ee8ecb09223b342468ec90a7a02a442085830b4206d48628eb887533b3c0878eb7030e065c75d805b010a02bc6f68def0f6e52743b49159223a455428b8ec70bfe544c74483f31d8a0fec00983a9074e446c10382f305da51a4760873b1c32224c03887050e1a2bca3dbcecf021e3adc0c3834d032e3aec02d80850226044405780fd005e00b437a85d929263af40e783230f6e089c3208ec9293a02c489c81530a7242d4398549d8222043c24584891d9a433c76347b7810a02bc07e87b722ba44e48c481530912121429c8ec7218e3b22a49c3390475065ea958196a907185c37a5423886e43761909544832f00b410540af815e097c016820b015e43747678273032d011e20080471c314376057825f005a52723c5c6150de902be017801b0042009c75d826f04c609a47618ebf1d7a437416e83330e7a3aec1378ec304e23b3caa98ebb04d23af41388ecf0caa3b2431d826f1d8643741998eb7064202bc07e853d12ae1e2c40c8434a1bb3aec1318ebf00de009c12f948304de3b0c01080cf04d23af41388ecf005a08ec86e86530566508c1be54839d7609c476782691d7a) (q (ReplayFast.packedGroup 6 0x1acc31d85390eae38641618f3d01763b2c22582dba3563b220edc07d03b63b1a054c07d1d8e122403d8ebb0bfe016c75a8185010a02bc07e82eb228e025603e8ec700b63ad407e8021004e01bc06881dd019e3b2c248848d1d9a3a7c764407b805a02a403d9137012a3afa03dc0a905b600b403d811285b701f4763848922da3b3a054c02d01520a0ca93820a8153016c01680a903ba44dc7658ebf22ea09dc851919905b60c3c70c839501b63ae2054c5fb1d86182c30780a900fa3b1c76781db8912044e02d8eb5010a061407e80af228d02a603e8ec71d9e122402d8eb5030a021402c80af01fa00bc01682eb032e3afc89b820b291e46243b480cd1d7a1e0c421832302a614e46f3844b1cbe3b2203ec1db1c3201f42fd811305d6016c75a80af005e0084013840d1d760bc47618ec1015202940c6817f030a04b47668eb91d6e126c1c88115022e4c3c73f8ebd1d7e073c10a8201226a1d2c17680788153016c75a8113081a3aec76082f11d86076c70c80a900fa17ec1758059015e00bc00d8021004e01bc20c83a91d7e229c1c78ecb06fa077416e86090c1a1bd476781171d6e02143b488430d3218ec39e43a980b63ad40898ec105e23b0c0ed8e1900fa17ec05780fd226e08541d483911d720504a3a90c102610ea603e84370c2602bc05485fb03b6386402d8eb502260bc4761841905d600bc00d8021004e00b403783a8886f02bc89b80a900fa17ec0ed8e19042a3a2c75e805b1d6a044c1788ec308320bac767853b243e10dc042837f2a4114ee03e86091d9e00bc00d8021004e00b435986b51d9610442758f17293608ec8dc86770e4a133422792b8886f44dc90f82ab001627bc3e3441984f209fc75f8ebd226e0854745440d8c2201f20edc419003601fa054c01b0152386420b807e815301f408982eb00b63ad4017801b0042009c016806f03b602a40a0957b1d823ae47678e530c263aec1788ec3050e0e441d4cf1706f9076e03e811300b63ad4308860d1d763b3c178821508fe3b0c75f83a91d9502a605480ad00fa17ec02d8eb5015e03f409890c128ea076a1d9cec3264a3af2109c05b1d6a0084013806f249e03e476191bb05e23aea03ec02f00fa10541fc407d82260bac02d8eb5015e03f400d802d019a02ec23b849b092a123c1098ecd1d923b2c75d818d011207741788ec31d82449c20a807d11be38640a08eb88227016c75a80af01fa044c23b849b092a123c7668ec91d96063404481dd228d044e00d8415081a3b2c0898f671c31044e0898ebf081a3b2c017841509d60fe402d8eb501fa01bc2898ecd031a04d4860843702823ae499b83b2886f44dc2fd805b1d6a02bca538ebb2906186408a8ecf1d6e122ca364113881a3b2c017841507f20084013806f022603e44538e7b23825552206d57903ba00bc20a83f90bf613ac02d8eb5015e03f40c6847d228e02148018eb71d760454a41433f867e01da1f4c21514360cfe00281fe8227016c75a8059015e03f4017833f04ee09e413a8ebb1d863af40c58087022645640ee8ecb08220fe42fd85970eee1eea19fc05b1d6a02bc07e802f0042009c03780cf2a82034407a8e191d7205040bf812f2286430404280010ea23adc03a8115022e0bb20cbc277005a55a2089d149026904468a3807b85d6083a035c7890fca1ee43c287a1039e0bc411081ff052a47f202dc0af01fa00bc087811102263adc0428197232a01ac767827b050e0a041428ebf1d863af475d91370646016c03d8ec70a3e3b343db8ec912ae120c89841b583923ae203dc19700d63b3c1428ebb05023af40e7801b021e3adc1438ec3064604448ca811301fa00b403d81530f121ee4110823d247d01ee00d8197017201ac76782851d7609ec75f81b505023af403d81cf015e08048538e1900b644dc8ca810f1d6e021429c833f0e9a4624240847b07d23b247658a1b212647aa19fc539032e01ac7678287021e0a0475b8ec31d7a0c8c00d80b9050a3aec0e780af214e3864066802f005a45743fc8221044e08f431d81ef089617942fc8ec91d8a0e941ff8039079506d610a956680f7065c0358ecf050a3aec02d810f1d6e0a1c76182811d7a0c8c0e7827b1d7e44dc8ca80cd010a02bc07e802f0f3e1e848ae878322b2089c0a984810c761032035d195032e043c75b80850226044405781b51d7e09d413b8ebd1d7610dc035807b1c323b0419f90bd1d8d0cfe75d805b00de12248c481dd01b63b2c75c839522c501ae21b879f032e06d475f82771d76016c0878eb704f23b0c13a8ebd0646073c088833f232a0214057949d231214ec76385ff00d601ec70c806d153d14ee0cb81b51d7e043c13c81110d0a433c3984437821e3adc0cb81b51d7e09e476182751d7a0c8c13b8ebb039e465406680af01fa00bc8ae8783044e054c31d8641081b14e42258ec8836b06d475d802d0222044c76083052932083a0dac1970172006c0da82152a3638644548ec6836b44dc0cb85151d9a122c0da8e192a323b1c05c8361883214fa0dad19500b6043c75b8085015e45648aa8769223a06d476385ff05e73c2c03541b5a32a043c75b8085015e065c0668113022200bc0da82ed87f642fa0dac7611f1e17ec01c928a832f55f41798ec9036a3b3c1b08027004201bc17680cf01a2065c75d805b021e3adc0428113015e) (ReplayFast.packedGroup 6 0x44e1d6950e82231b1424980f904f61094ab884d0815f03e43928683057d02a60af8eb6812b060c9b3407d890e3b1c208890e80533ae470c802900fa3afc36480651d8e120476480c5016a11dc15f82570e4a16c422784d2805300a4037809504f64502014c05b0052006401580911d921204763860d082228ca03ec06300fa3aea04aceb91c323afc03e916d1d7501f650581a080d70a141438ebb14163b0a02dc02f00fa3b1c0358eb7022a045c02d84770912121c2408ecf1d9a3b242a988150895016e0358eb700b63ad405780fd0042009c03780951d9a04cc09a8ecf0226127c06780a91d964cdc8eb80f31d723afc70c814112a902a605481971d7102a603e8ec7214a04d476780951d9a04441608e1900b63ad40578059026602a408982f32449044609a8ecf02223aec04a8ecd0042009c0cb8eb9058251c470c82151d7d065e09980951d9a02a403e8ec700b63ad400d92b305d904d604a8ecd026602a40358eb700fa3b1c02d8eb50036008409a8ebf23ae3b2c0cb8eb92566433470c419782660254766802100d63adc09a8ebf23ae3b2c02d8eb502223aec05480af00fa3b1c2ff95591d86009c9ac839301ea429424b945305863a2476486b3100e210c126927d0d2504d603e8ec702223aec2ff80951d9a04cc054805b1d6a02bc01080272a3601ec0bf8eb905824b0470c930d1d9504ce0888ebb00fa3b1c02d8eb5015e065c09982fb1d9e17fcaac8ec304f209fc75f8ebd2a36555c7408ecb0f4e20249b795131d92424c7624133819a044475d80951d9a01f4763805b1d6a03f405281dd226e3b2c75f821304f609d409a8ecf1d7a1de42ff813285f7044475d805b1d6a02bc07e828705023b0c75e818b05e2473a0cbc1111d760254766806b1d6e016c75a80af01fa154c7648089032e0bec76782871d86062c8d942fb832e01ac75b80951d9a154c764853902223aec03e8ec700b63ad405785ff2ab24dcc761864104fe3af20cbc0cd012a3b3402d8eb501fa02940ee91371d963afc109827b04ea04d47678ebd0ee6204417d4111832e044413b8ebf226e016c75a82831d86062c7d342fb80d63adc03e8ec70a72154c4598ec88223065c13b8ebf226e016c75a82831d86062c13e8ebd010e02bc07e802d02210bce0c581a0832f01ac75b8117005e006c0108027005a082c106860b287104f62d084ae81530084013806f01a2077406784911d95025601680a91d7604f4141956901523aec09e828300b63ad40c6806b1d6e045c08a80af01fa02548a3808701123af476483331da6195c37a4095805a02542fd820c827b3b0c03e8ec701fa016c75a813d1e321dec404914901523aec0c68059015e065c8a395392add065e0358eb7022e44dc75f8277294a17ec04a413d81523aec0cb8ebf226e0bac02d8eb5031a00b41078fa7041502a695280a91d7e016c75a818d015e03f4037827b05f6044c8a3813d05e23ae4761839324d1044e0358eb7005e00b404380891d7a044c764413d81523afc13d82fb00b63ad40c680af01fa449c8a38141027a0bc470c84291d8502a600d80a905db432c70c42dd8caa52ca0edc5ff2a3601ea054d13700b63ad40c6807d1d8e01ac75b80af005e00b410a807b0bfe3b3c054808701123af476482810227126432a823b02aa112a054c05b1d6a02bc0c68ec101fa449c8a3814105d60bc475c8ec30722472a03dd2cd26e20fca035c06b01523b3c02d8eb5010a01f476380af0042009c037827b05f601ec067954101ea03e470c8eb91d96050423d912880f702a4767805b1d6a0614042807d1d8e016405784770932124c3b58ec91d96202403d406b81523b3c02d8eb5030a021403e8ec700b202bc75f913703b61dac404806b0932124c7648ecb00f70e9402383ea80d73afc89b805b1d6a0614057808500b2076c3b588452312457403d8ebb02263b041788ec305d601ac0548ecf0e4e3b3416e8ebd00f63aec0e7805b1d6a02a47678185015e00bc03785870b0a14e429e8ec90896111431d864d044e0c841be83911d721c942d1844f1d950b7602d8eb501523b3c75f811300f63aec1788ec30e4e3b3489b8185015e021402c81db0ed6211401785870a7214f476486550895076e02d8eb500f63aec08982f11d8602a4767807d1d8e121caa941139d7e01ac03d8ebb00fa3b1c02d8eb50042009c03781db1d86044c23b847b1122033c99b8e1911423ae2089cebf226e044a0edc06b226e01ec75d805b1d6a22c403e8ec700b63ad4010802700de11dc23d80cf1d9603cc99b8e1914163ae2035d13701523b3c03d8ebb00b63ad40c2807d1d8e02bc07e802f019a0a1c1408ec31d7a0bc4191806b0226054c24085391d921aac22540a980f63aec02d8eb5030a01f476380af0bfe122405482dd1d7e44dca8c81db1c320bc420c8ec285bb02a403e8ec700f63aec2ff805b1d6a09d44968ebc815301f4763807b1d7617fc02d8eb501fa0084013806f01520b7406881dd226e02540678ecb1d7e0bc4248848d1d863b047668ec9071e487445642dd80fa3b1c244807b1d7617fc02d8eb5030a021402c80af0ed21dac88e880905ba3afca8d82f285bb016c75a807b1d76076c76082f11d8601f47638489030a02bc04280590ed620243b4884323121e0c05485ff01fa00bc037838f06fa0c8434b869902a6))) (q (ReplayFast.packedGroup 6 0x45a470c8ec102663b2c0ee8ebf015e01940fe805700de45643d087bb05d60bec767827b055a033c4a4838f24350bee75f81fd04123af413481331d9607748b48e1900ae0b6c04391590f421eec17582c1015e019402d806f05f63b2404880cf04f20cfe76182ff85e2553217dcebf03fa082475e826902663b2c0ee91691c32015c16d80870ed61f9c72f42db8582082475e81cf1d823afc057806503fa01bc05682ff04f20e3c06782ad05860aec0488ecf0d6608f4764864126610b061048ebd039e09a48b48e191d8204cc76581dd1d7e02bc0fe8057019a11dc24d8495093a3b347648ecf05824c7c0c68eb485831904043876b0ed21f9c3dc8693145a1acc11e82be841345a470c8ec102663b2c0ee8ebf015e019402b806f23820b6c78d86010936125424e86b3072a0e3c7628ecd1d923b3c75c8ec3080602241388181230d04ce75f86cf015e123c208807d1d9e01bc03291c11d7a09b44648e8503fa1c94228845f1d923b142428641074610cc40b88430d3102be0fe8ec7058204cc03e86cf1d9e109426888c9041202bc24491691c3209d475e872508a2117c7648ec50c820ffc21991c307d908261d283a11d923b140dac41d089a1342099c2c11d8e07f48b48e1900de3b2c0ee840108f606d476491ab22aa207c0998ebd011e47048dd8ebb04120d6c35984b08413018475a91691c32082474a826f075108260bf818b041104ce76381fd22d2386476581b51d9246ac403911d05f604cc75d82690f760cfc74a81a985d63c2475a413385f6087476381fd22d2386476581b51d9246ac4008811058201bc03181a904ee18f409991bb0cc20d8c767808d04da19044598eb71d2a05444bd42fb843a06d47648ec722d238647658401058201bc17d8ebb035209dc4ec813323761984161862529563b3a17dc21d03fa45a470c91ab100245740e782691d2a0ab47608ecf05fe28b413c918e836b3b1c765847b22d2386420081dd058207f402b81b505f60d6c75e82c31d8209e476182ff2a6254e21adc06f1cfa470217dc2c100de02448dd8ebb1d8e11ec0ee81fd22d2386402b82fb1d9e09ec067802300c23ad419f8ebd0caa08ec1b2835f1d850cfe23d91691c32077402b821d1d820e3c76182ff05e254e43d087ba85f711ec8b48e19080207740fe805700b601bc1388ec1072a0e3c75c8ec303020b6c75e85892a7245543d083ed115e001c175954f00e90b6e13a8764836b0b04037809123763aec76381fd1d8206d415a90e5071e008c00b80611d8607bc75a82f10c3a0c5c4a541b58d8e3b3c76586cd0e4a45a470c8f1b1d7a25fc76681fd00de115476285af1da206d2160cec703fa45a470c80cd08ee0bec16082ad23320b0c7678ecb0d660b6c76484971d9a25fc78d8ebc85b745a470c840103ba46ac8aa881f09610b0619f847703fa45a470c835b1d7654bc75c80db06ba3b2c1608ecf093e126416d8ecd1d9245540448ea1075354cc76142c1a2d238641388ec1049a0e3c75e82ff12fe3a54160435da2d23864a978eb901b611dc06680c70182015c037807d228212348e28ecf1d9a3b240c1808922b245549b742dba2d2386403e849905b63b2a1adc33f056a07f423b80cd26fe183c767835b1d96443435191691c32036c0cb8df51d8a107422e84cd0ae617e41ee435b819a45a470c8e751d9a25fc75e948f213204d475c433f83fa033492f82bf1d9e1b3c76586b328a60d6c19f8eba86b745a470c840108ee09c47608395071e3ae476181811d2a3b2424b8ecd1cee4f84411433fa6fe443430e908685f70334179d25b06b50bb6200952c84130bb476141fd85e63aec2fd8209055a3b3c2ff8ec7082a4bec0fe8ecb0d9e3a14203848f057a232495341fd84123c6c0fe42b1aa9e3ae20fec1dd04120ab476782f31d7617fc76385fb082a4bec7648485011209c48b48e191d7a073c1588ec5075a49eca1f94531d9a08f451687b9110a07f2158c641090a00e420183a3146a1af42f2923a855b1b1ca0e420985e63aec2fd82090d661b1c36782b1056a3b3c76582710bfe3b1c20a81dd00de467c1bf91691c32015c17d92fb09363b2476680892a663b0c0c780b10ed61f8c3f3835d0d2a4c9c190863b28ae3af2104c20924be0afc13c872a84130ea410482f31d760ab419f840d1d950ea61798ebb055a0cfc76583a91d8e10363f095330e590ea62fd806f05f6126c957849d1d9d0bee03282fb019d0cfe2fd806f00fa3b3c2ff8ec7091e229c20882fb80560fe2179c5fb26fd0bb61c98eb88583558c76441a18342055a088c47b07fa4842023cec71d76098c02e81dd08ee54547678499093e3b247668089074a011c39c805b00de060c0c68eb91d6a0b0470c8659100e202488e875502220cfa109c1831d7106861908d86832f0504a9b415f82be38720b2d2731d99057e07a8eb901f23b2c09acec105d60c1418082fd1d6a4484761411185d604ea03ec13501e638640888ebf0d8a3b0408b916d1d760854131913702be17ec3068ec7084a1c3431c807d11760ffc2fc8ec480fb01f476680292a39057e362928f1d8104d6249806f026a044475f826302be3b0408b8eb9226e1b1424984250e1a135431b85b30bf618347668ec700fa060c03d415f892601bc0998ebb042a059209acebb02670a1430789d8822f03dc36284932aed) (q (ReplayFast.packedGroup 6 0x45a470c808700123af4097860121823b143a8947880f7001c0f88013859e0c52003c04701a245a470c805700b601bc00380f901ea3b2c75c807b0ffe04cc009954f032e3b0475d83030a2e3b0c763818104de10046f94013815e3aec03e813300f6011c00380f51d7203448b48e1900ae3b041818ec3030209bc427808700263af2099c0472aa2001a009d1691c32011c00380f91d9603443008ec528f21d544128012815f54ac03ec0af00fa3aea057d57d00f61ffc023800701ea3ae407c8ecb01a245a470c805b080211ec744865907e23b3c76485fb117a3af413488030306059203ec07b0ffe011c00380f91d9602e48b48e1902be17ec4d2851d1d8e5544999407b9036004e023800701ea3ae407c8ecb01a245a470c85170a2a3b1c766840108f6168c2574007aafa3afc0998ebb04c645a470c8215000e1d2c3ff913500f601f416d820100260fba03ec0070e961ffc03d8ebf02663aec13191691c32011c10a913500b63b2c07d847b07d6004c0ff82eb23d901ee003874b1d7e04cc75d826322d238642008ecb05b6145403e8ecc800f016c037813b1d7e04cc75d82eb2136098c8b48e19042a011c243807b03063ae499b90a505da0fa400392870f4d01ee02380d122d2386402b807b05b63b2c20080ae8267016c037952b027502be912800105d901f624387ff008e03448b48e1900ae0fc41f98401001a4cdc109884e80d717e420f8632808f01ac0238ec70352011cabe406b80fa3b2c03580471d8e019405781331d76098c8b48e19042a44dc02d806f03b63af40a88ec50072100c0548f8f0e96022400591351d9207fc24a82eb264a0cfa0a8c1db1d7a023c03e8ecb00d6011c7638065015e04cc75d826322d2386489b805700de0eb40a8915901123b2424a9325019e3b0c140955b008e3b1c0448ec9092a49ea0a8c1db1d7a023c03e8ecb008e3b1c03280af00de05440ee83f9264a033c76182812ab5077605781331d76098c89b91691c32015c03580471d8e125476480890ed61f9c10a807d1d96127476786b5222a08f406681db1d7a1a5431d850f299d076e03e8ecb00d6011c76380af02663aec13191691c32085489b8057010e3a2c9bb91590bf6210c3a780a91d8a0eb40a892fb144a3b2476786410d6a1a520a8d1691c3202bc0998ebb042a01f4765874f01523b1402384091d8d02a601c84032a5901f603e80471d8e123c03291691c3202bc0998ebb042a44dc03781dd04124c9475e80a90bf6101c762803902a2204c3a787a100e6081488b415183fa011c763848f015217ec1fc839f03b63b24767806f00ca077410493251d7a190403584328153076c7648ecf008e3b1c247806f00ca077410493251d7a19040998ebb039e01ac057826322d2386410a805b1d021e7c8ae8811044e0c8421a853902a202a20eec1db1d9202240238ec7091e01ac03280af02663aec13191691c32085489b806f03ba3a2c16083b283bb02bc0998ebb04c644dc0ed8ec9011245a470c805700d61dac40c8ecf25961f140238ec7091e08540fe806f0bf6101c1fc8ec5073e00e428b913d1d6a05040ee8eb8858301ac05781331d76098c8b48e19042a44dc02d806f228a0bac17f42099d86062c0c7954b1d6907f602381fc83b7011c763914d0bf604cc0238ec7015e076c761806b1d76098c89b95591d6a147c39841db808e3b1c247806b00ca02bc0998ebb226e01bc9928ebd08224bec2fd8ca7036b145c0d4c5131d6a0634766406b83523ad423b80471d8e019405791691c3201bcabd8ecf036a3b3423e84831d963b24207914b25f601ac35091e11d7106d602381f68353011c763851f1d9a11f424582091d95011e160805b00de06d4175954d03b606d40d48ec322d2386405781331d76085413180471d960b6c89b88bb00de06340bf8ecd1d723b04a9f90e2840b0bac02d806f025a55320dac0471d9645a470c80af226e04cc75d8263042a0b6c03e8ecf11760ffc76282050f4e1f9c8a98ec9091a465c0da863b24d50b6e2ff8208858312042438ec91d9a011c765849122d2386416083fb07fe54fc95084ce8583011c76580af02663aec13191691c32085489b8e2b041301f476741db815e04cc75d8263226e0824767848903b50826023807d1d95011e1f380af02663aec13191691c32085489b806f261a011c200847b1d9e082475e808f0502033c0308eb5058222dc13b42c183160b6c761420982663aec8b48e19015e08549868ecf07ce011c1048ec3050e0b0416d8eb524ee023475b81892aa50b6e0c69552858304cc75d808708f645a470c8401015e098c10a913704ef015c912420982663aec0e7808708f645a470c8401015e098c10a913700ae489423d91691c32100405781331d76098c10a81a903fe1e9c89a874b1436001c94341a9831606a2099c133050a0a0c39541fd88223b1a099c063015e44dc8b48e1900ae01bc0998ecb22963b2404481fd1d8e12041d2807d1d823b3c9ba913b1c4e0c1413385fb1d863ad40c5915922aa0fca0fec1331d96018c037848f019e00ac308841125050776133916306fe0aac3438432826702bc5088ec726ea17ec3078ecf22d2203c70c40af9d7e02bc0998ebb04ee2842099c1331d963afc057806500de0b040ee847f08f23b3c764827b0122033a0eec2db0582082475e8269010e) (ReplayFast.packedGroup 6 0x109426643e788f64aca1edc6c30e490ecea3794c311cd0ea630794868747164c1cac6ad0e510d8e1cc839728e21caa1afc34b068a2ed21aec065286100b637d8fa0803b0074016812886b70a0c92a433f80a24922182c4750ae2112c23642ff8d3a389217ed2150e590bb6176847b256908860e787b50441071e0ca81c701720df217dc0b3017a071a16dc21f00f50b060868f608563275c3a3904a85570b3c818916684e319f4974426981d208e6024809e844f16a4423854084270d3c836874907110836018823304720a0414b42098882498a103ce83206e100c819420586661542100c02d003607ba022c04500fd07fea57872483fb19ec83d41f78cce40ea0eec69d0e55076e1a781b11df107661ed8500836b1b8484141a9859e0c3c0f48139006506860d88470832f1b7436c856b1431051638581450efe22720c8d3990d7505de167831722260e5c1cc830d009e4e020afc56b02bd059614e8c59265e1aea0afc11f14310546048849726ad04de7cc8f53027e3a5a09ac191299104ce15a8396825f06440e1410183724baa057c67d0d061342055c0f9213901ee332922c80df1104938405b83620a747f08fe50c823f52023c56b0ad23682021c6fb282d00a633686870b961ef2007c47d031e213a005c28726b500260848158800f010c454400581c649e2001c003000a3aec131827104de09a475f8ecf1d863af4760838f0d8e093415e4005800a3ae40018047016645a470c806f2a8e3b0c13295651d7e3b2c09a910c800b000c02380f5293e3afa001c047000a003c7638007000600a499b400781563afc8b48e19042a002475d4003800a45a4055804701f6002c7648eb9001e3b1c0038eb51c32002475d80030e961dc489a841125f617ecaa188a28017001c75a9169090a120c00540039d72002475d80071d6a45a470c81410156011c07d8ebf00b600140078ec701a201cc03d80031d8a101c2fd8797294d00260048004815700140078ec7008e02e403780f9233e3b2c76784791d920ed403ec415085d016e00282eb00123aec02d80071d6a011c8b48e191d964cdc07c8eb911423afa02dc00f1d8e00a623e9578801f001c75a804722d211ec24484871d964cdc005cecf00523b32004c1d1008e02e41068a110c1e04dc763400580120014aa38eba800b003c0038eb5008e02d48b48e1900b601f40a08eb9266e002c3a580a91d8a00143d3911d101202ac04380891d7a4d9476440aba2d2386402380071d6a050475c933701a2221476685131d8e100491182ec800b003c02380071d6a45a470c807d02823ae499b800b0e9602a47628053000a0024760839103fe0bac8e54005a2d238640548ec5008e02d4059805b039a001401982ed075a3b1a005c00922d238640038eb500fa3b040a08eb90722003c02380d100ae016c89a800b109e08140c291171d6e4d8c75e400b810e02140058ebd1d6e251c0ff407d801e00240038eb5008e03448b48e1900ae37b46f7807d1d7e02ac1bf80af0e961d443a9812f0f361f2c75c82a7055605fc0dd866d109e15a41a5808502ed02be007804701a245a470c807302020004057412f87223b02055c07d1d7e003c00480071d6a011c8b48e19015602bc0c6817f1d9a3ae499b81b51d8e4c347214101808e001c75a817f1d724cdc0c68ecd01a245a470c8079214a07da057c07d1d7e001c75a91691d523862055c0071d6a011c06891691c32021c04280ab1d7a3adc4a387a480fb003c00480071d6a011c06891691c3203d475c817f0f4a3b04175838f00fa021c042952280fb001c75a804701ea3ae40bf80d122d2386402b8ea2801f00240038eb5008e03448b48e1900ae085475f8ec101f203d41c78ecb1d7205040bf807d109e1d2c0078003224d01f60038eb5008e03d475c817f22d238640a08087010a549403e400f808e034405d80b5016645a470c805b28f201d476284010bf2014c76392090e1a49ec1d6831f05b21372004c0071d6a011c06880bb22d2386402b8ec30316002475f80f901ea3b2c75c814102a23aec17880ae801300248b48e19001e085408081d11d75003e02380d122d2386402b80071d6a3b0c0c5813322b21e848a481511d760bc4097800f0b2d054600480470172389a03dd1691c3200e403d413380123b0c0038eb5008e02e405a805b010e0224000800b1d7a3b240e990431d8a040403d874b226a04bc7138eba825f0bc40ff4101808e02e48b48e19042a082c75d407b808e03448b48e1900b601bc0548073266e0ac2004cec3008e02d402d807b1d7604cc04380891d7a3b240ec800920863b12004c1330012000417580071d6a062c02380d122d238640808ebf01f203d47658eb9080605049c18074820304cc0428eb7010e3af400482eb000e3ad40c5804722d2386402d806f02024cdc75c8141025e1de43f281a0820305443ff81d9008e02e49c2810102bd05468b48e190806206c9c2860f1f3a3b3a099c2eb000e3ad40c5804701a202e48b48e1900ae45648aa914902a204cc7628a1126ea057e76385fb022105460038eb5008e03448b48e1900ae016c0378ecb266e03e475c8ebf23424adca9e8eb68267011c05a80b300b63b0417e81d1262d02be03e884f22b2450c3a587a10006003ca3c8075040e3b1420085fb24f63b1a03ec04701f23b2c0038eb501a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18142b3852109b23e52460ce7d094e046c030805f1c16018c22f8dfb13520fec29a874513fe0b9473d86050ace06e47bc8e651cfe15ec243818d25b61bd4461806300c213644f084f912b220c417887f307162304131c263042a09da73fc4a702361a5c42488291ee226ec5074557869e155a73ec0c3016a072473dc529135137ee29289a98a6a1d14031806100be00f47b689a911a60d240d8845f1ef237e449b82f11df126a606180b50381262e0fe89ae8a6b43a429a88d313164c7429393da931714d446980c3016a14c49ed81c1094d14d60618021002e14d4299857b1bf60bf24c4c2f11ef1261637f863c91a345c47b84745930a14b429289a911a226243a289bb101e262a73ac667275914d629a812a8b9f019403185d90d4e186a2e6c5cd0b9d004e031806100260c7a739c6f91e890cd637a83352941397ea378450903309fc40c4e5386962e2a43ec87d0d7524e609d89389c870deca6143b3876651bc39549d7869e275c9d091049c630dcc0ee4e2b83461ca2713ce2702d2058c79b4e278006058477a4e19811a3bca123c7c3048d385e24a94be88df0e8408893c107950036a7e800d08dd153e2a7849728890c2e18581308447168c1114e1589120fc2320c6412ac137d637c86fb1b4937ce23c84af22f2026230ac6150e5537be272850a94170e845054d7da622517a505c05d0912455a501c44f28310f3642783cc8f970d1450544ed89de13b401946a38d463f6a3d8cc771a520d3c66a43bb877640c23c1cb8916160a745a144b588fe1ad425a47539e7a03346f345e189961b42198cce5036e356a116c6770bc208b432d430d845e476a154ce3122320c32153c5691af90a1624c8a02844b02148ea422388f2038c04a92068443066c19894f4841702dc06584d4839f15ac6bb418588fe3c1a0b5c56d0b1615620aec19f03260e648954153833e04ea09bc2e905aa43fca278def289e3d4c7cc80ff1be60694713808b01d238ac81b90ff05d2012c70c8fcd0de2075416a823d04a2096c0ae902b1f8609840c291e71d2e04dc06e816b04420c8c80780631c36082c2fd828520be196c0a987730261054e8ae8783044a054c320853920b6431c8219055209a12246fa416b81ba098470a8e172092443c80781cf22c208543a587530f621f2c8c0822305520a9c1a2866502d647ba715d15f1c4f3c0c7a98df3289e05a47e19297022a0ba270cc04b1c3202726f9cf531fda513c174816d1e06022c0258e19013e05746f94e1981d23fb405b8f5305d24a8c6f9c1611f850576a7a815d018615c421e942c80e700dc06d814300e537be9548fc31bde05847a94def8276064c7f64ded810e09848ac4de781f213521b1c94106d20c5c1b14d879dae15a47df4d75869253aa602d3e7180a19a46ed4ca78b1a1cb2635c34d23dd10a6214838695db06cc8764ae7836e29060a787d494771be43358f5894670d3c93794b0945b0d3c512ca412961287e45993a52961286e37c9348942306740ad4a0b89b61c4c50c47d5869e1f5445949ef8df222f24ecc3ad102e0fe24d2c84d0f2315ec9be44fb836613ec777879092ff1a9c95c4847a536211c9be497b832a530a4abc0930fc1252e1a68470928f172c825492d834a47ba487c19505f9046637886ef02720462473c56b029e136c8208e8c91bf014c2fc9208917b15a47e448bb8ad23d6245bc569198922ce1a78e8c915f1bc424e48ada9ea439c0ab48a98ad6536a453cad30cce2b5a450cf051a212266635866718e522464488aed0cce2bd2448c66b0cca2baa135c26f04d63ffa3b2c7651a2206c4571488595ca06dc55948759d66375a438c93d108b1454954930490871a74a6948198de6474a40bc59d2671057608a815c902b19b496e480f8ac653a2403c3bd27a1200e2b39046887b10f496342478cd2091a3f3d1c915cd1f9604394b88fc711fc7ce47e18ad24b7a3e4c48126f11f1e23d91b08f8b1a0c87947bd84a243e21e8c57707a11eee06994968f7300d4a5b47b78ce2287a3dac57510e1191e2b786468f67109ca79469b8ce21a6a3d3c0ed08c11e961a58ff28f4700ac9a742c583a60b123d0c05f21a91e7e37b91b68f2f0d2476a47898cda4c023c3c57128751e1602790fa8ef30614a5147778502195451447699e4241523b2c1b3036e2ac23b1c7131df91bae37583268ec31be41518dd88eaf21cc2548849267648aa2e7c5c50b9e4ab23a4c70113ad1d1e33786cda172388a364c69f1c491b0e37e866f27911af62cd927e8d471ad47f846a18e1a3fb234cce23207e45fa34bc1b925851a562b38a3a8d271bec50c46578aca053c976463da6821c120afc6fb02bd186608f868c8c231714825460f869619b4446460185924e7a2d8c34928f516be1a4888c8b1315d47fc45878b1a1ca22c2c66d24ad160e1ee83e3009a42b22abcf931d1d15467f88f9b02823a6a29dc30d0275147e333866f1789140637c86fb1a7d1376a5f86f489a716fc8d644d180a2537a24fc0f50391127618783110506529223ac55f24a1117e7e58f83028239c222ac67f24a505de1b4817688a30d8c3964437859e4bda21ac5670df61c4c77e92e1059510a687b82f6883b1c4c164888888330a8c58044118b32139c8df440d9eb2217a203c06f0dde522a0a3c05900ae051a1f7d17f16590fb69e68d7487d3) (ReplayFast.packedGroup 6 0x39140328e6b0026005c01182f103f2399c1f8838f10121c947318e3d0bee387c12d81ee8357232c0fc830a818b0194031806100be168c0718a071d5a394473c88b5119611ec0bf80ff03ea449a02ac697018e019403084d70a5218141fd803706b2037c02a85a30286169447788d9119601d40d590750e9622543ff877110520bd41d38fa480ab031c26b869706b202d429480c30386018c02a87451fa50156063806109ae1a5c1ac80df016a14a406181c3018a085402a813f05e63dda02ac03707f6015447788b511b2232c78f80750e1604740f986210e962254399820310a60f0c2e485ec8e8b019403180611eea3f3c0c680ff027e04c48608d9486b302d429480c303860d643a280c5016a085421282f31fc51d1603184251fa10d6601b806500c214a430283fb00c6036c0a188ef119601d42b481ab0dfe1d2c3a790d70ffe1dc417a874506b23e1c20d848724963e123a2c8cb116a0194030805503ea456421284871f451a5e06384d70042005c09480b50a52030c0e1860500c6017c21287450d2e3d0c79585a31e811d167178e410b4638fa34bc5290c0a0194030852109ce15a426c8021002e04a405a80c30386107c34b8a0700da01a40c788c312b2283c0d981f503e615f479a8f0d1e660e84897418f89ce15a426c870b112a2274414884d09f227a40d984fb031e258a34bc8ef1f2a236227bc06500c23ac226bd2db09ed031e0098021002e1a5c26b4025818e009433b8683088d135e2bd85290a92135a35bc3450cad135e4dd8605018602d40e18745069a135c46c88cf11961adc46d44d78e4a198c45f84d713fe260450786b7868a239a26bc5690dfe1adc0d984d6917f24cc49d8959127e047c27d47459376004c06280b50e561a14392839b0cc60a241ed82bf24321d1472d856913fe26045078df5023e1f2a3a2c8ef119626144764549818600844dd81590a92004a27bc01300c6018418b89e12879063e009836509ed04b6096818f05f113de4dd872d13d215ec975435980c601847c585a31f110bde16481f506b20bda1d3c7c704ee0e9c27b46b7a0c6258a34bc129222515fe37e8f008a930d9446b44a79ea237a21e3cdbd0025080e4f588e282030b44a0840138e8a080c080870d094e0f1c7b6862514960a8c3108a310cd6019403180130fd61fbc42987430d761a1430d85c30bd5004e3a2820302021c3425383c71eda189452582a300260d342a481b10715129e080870d00260d3418f803d0e8a1c2c44f87f30afe11c41c58341094e3bac4ae44a78e8a080c15181010e1a0f1c18f86251dd625f21e3c5490e8a06c4080870d094e1adc51886f90d2e0f1c18f82cf0a921d1403180611dd60c544c093e9069a1c4c1a0855f070e47bc3f88667109a291c4f2869d0aea1ca430288b18af6442239ac56f25cd1ade080870d094e018c18f82cf0e8a018418a834d08e21c741a08eeb12de40844ba4697894e196e00b802303dd129e1e3810104061c342a4803d0e8a18ac4e7870b113e1fcc0f58ff528290f1e080870d0c62129c1e381eb12450f1e3a284a702021c3451f870b113e1fcc101831f059e018c03083c6894f080c080870d0c6e18c406280b5058615243a2806100be1adc15181eb05ce17dc2f98e330d2e0e2c3f587ed0fde1efc44b8743220a24bc43c8815043a1a1432d84a68d2f04043868061063e0b3c0318696894f031401182350e8a080c15181010e1a0c7c77584a7125e291c8118980894f1d1410182a30e16129c44f89270fe6510a35bc10105ce1d14080870d14961c2c44f87f3018a080c05a82c30a92018402f86b703d638cc8bf892a8d6f080c3a28295054618ac0f5892a8aff1d140d885498a9214b4469454982020c7c0318061059e0c541a687451dd6233c1a088ef11a614a430281b708e10f1e34b944284ef11ec1f54203a85200f43a280c3016a019402f8021002e070429685250a5204a430281b7040623bc4ff811f1c5e3cd42a48425083e28c479b8f3307860f1c1764203a85214a430285690e8a06dc1a48525018602d40e0857f007a015410187350dfa3d743828895113a227c3c7884d0fe621bc9be85ad070e11f40728265031e09dc9e486b723511cd6472811f13ed080ea1485290c0a15a43a281b70692008400b85250252030c05a81c1007a0194031806100be3c347178f2b1e6a22fc4fc937d0b5a121c06f88b1147a1cd45218f5d0dfe080a458c1b706921bf43828471112a22c43c78ed6917f50a429288fa8d2f0d3418a427780ca017c70282771bd515fe01e88f90afe14b4486457f8bf600f42bf870b112a173c4818e75120d15fe482862111f11526316890c894f1bf433286870c7902960528074820304042538dfb11b114d61a088b2894f040429a88ef094e39ec30244a79bf2129c2d087450202030c05a806500c6018402f88b50392232c7bc8feb1f96399437f907505e2135c44f8487031a1fcc754838a894f06dc3a24263869a1522080c9a90e8a37ec73e88c1094e04046fc893a820322fc030805f1c16018c22f83fb20ea227444f884d0fe604042438529137618144f481b90ac215fc7bc8e650b5a0bc406f82630715040683a889d109a14a44dd8605020227a2253c745118239f4253811b135239fc29486050ace27e434b4e7f8af6230473e84a7023601844d480650a52)) (q (ReplayFast.packedGroup 6 0x14040638191085a42548138445077a1bd416383071a5a322c69b8d2b1a6234cc26d85630cd617149e28bcb068610a466b87250c9a1ca4712857b185a20dc2a0442991064c6c03043078dea1a9c30d83070e550f0e06393c88323064447a93c51a5a322c69b8d2b179634cc2b183431a6219b428080c70d9907d61a18341176d06460c8872b0c9e1c920d5c6a70e55064613f87250cee5282063c0c703ea06440d5872b0e5a4bcc46b854d27d23e420d5c7190e1e06ac1e18ce3069a135c6ac81b7070e1fc442684290f221ca2214c0c70e1e0f0c26b8d5906e630e41a681910356338c37286d90e321a7c6b381b7085207e45a744d78a56135a0c8c1f50322146e2cc872c89ef531431942318e1a08c226bc70f078607d426b84f71ace1a7ca6944f78e1e0f0c6b681ab19c607d436c84f70af616346ac92d910964df227bc70f078635b40d58ce3018e3ea461c907511361eb427b8d6103d62f5c9908b4e89ef1c5481044d783ea0f0c26b84f70ba2031c27382d10de913de1e1870f1ada06ac67181f51ace441444e884d09ee15ec2c6937d1ab113de1e181f509ae031c27382d103d606449fc44d78e1e35b438b86d90e2a1c649c58d60878f351ca018d64878707d42cc81f51086064439643a7836e2af21acc01323e90646063837303ea0b440c884e706b2534c725944706790d66273859929a6148437a86a926690c2e3538a16832307d4a69870f1ad606ac671834d0d0a1c3c38a8719169e0a8c0c842d7a1ea4df20fac7110e1e353c1858d510ce20b5c0fa8d490356336c38b83a70fda212c1ac82890da2128c1e1834d070216ac8be43c3874e1fb438881f51a9206ac66d8719036e0e1a1d3c7110616354416b80c70dca1b6444b87d10e0a354c3958623069a0dcc5a38d4d21e230c21acc7110e1e353c1858d510356336c38c8385065b0d340ee430b8e2206ac66d82d70e520c2c388870f1a9e031c144829d179e19dc117832d0e4a0c3432e85df08b24982185c71105ae1cac1a687290af607d46a481ab19b61c641c282f38fe221349be42d78e2206ac66d870f1a9e031c34286a70d3a35346a882d706e60bca16bc2d70e221c3c6a780c70ca64bca16bc72d0e221c3c6a7869d1aa21a9c6a686850356336c06386d90dc20c2c1178bcf102a2204430860303e20b5c37a851b062a0bca16bc71105ae031a185c7110e1e353c34e8d510d4e353434281ab19b6031c19b82d785ae0bca0fac7110e1e353c063830b03ea164c936430b86ea1aac39541f58e2207d42958d528187030c47442f398622d1c12dc7150dc20a8c43e904a84071c3470141f580261c440d58cdb0e1e353c4dc80c70db21c640fa8d510d3a19c40ee834d06ee033c2f082890e8107d600987110356336c3878d4f1372031c36c87190e0a227c3f981f50d0a1ca439581a3069a033c1c28289053a2f3c33b822f061a0cb432e809b03f7177c93041f58db21c440d58cdb0e2a18f41518b468357004c063870f0db21c543888365243606ac0fa858d0b2a164c6a781fb1aa61cac0ee86850d563544067863d037e38a20fac71103ea07ec6a9870f1a9e35240d5857b018e0d9438b86d90e2a1cac0ee86851aa218f43828289113a0e6c42681a50b5107ee00987e7018d07d62cc81aa83e7004c3f341ab9e96031a0c7d3051c9624f2095c9791929031e389870f192e1c4464784110e26322a062c7f30f3d030e3f78743102902d687e85ac80cb1cb4394834d0d0a0c94374864480c70d242b292ec80c31c44845403d8666056a00bc5d90cee519433040138026005c18e80170a5600f400b812b0af618141e380630026019403089370a4e148427b89b309b20ba42b3811b09f220b441388570f9a1cb47a5834d12ba02d44e0874911f102d600b861f0b9e26f49ef89c280c714b400b405f8e26171437b910527922254429841d09e64f4a02ac3a10791008e36c86e30d19005e0118525002d00960e1839c802f005c47d8025002e26ec1e388f3118a23f437f8f00804b005c4864023a852005e00b8f6d002e008c01e83c7126e1bfc02a8ed920ea225444b882900be181403189c90dee047c407856b0d1a26dc37192990ada183c3928025122d018e01e898a80bf005c8ff8055807a005c02f805500c5017e00b803d00be018e92989ae80bf00f400b8683135d0156331803d002e0f1c49b86ff00ca018ca0a8055139241d414c889b0c7a218c342865b0ce63da49b68f551381015601e86790ce226f49fa8f688047234c00bc01711de14a43028525137627fc507854915da260200bc3c7002e14a401188cb20ea225429288d91376236c30288291ee20fec6ef803f106a1f5c26d88cb0dfe1bdc2af8549119e0b241a29063029e10742f3929b065624942be863f1469008e29289bb0a5218141e38549117e41d444e884d112a1f5c0328061221215ec290872d069a063c08f896313d20b241a2891a802f149400b40219cca3a642d18e96802f14a430283fb018602d4032806100be008400b80c7038604a426b84f705d21a5c02a8023018a07cc0d988ef11b21bfc83a811d11361eb421282191d56393c0d5856921ad06ae0c18487035507ce0d988ca818b017c2128e6c8047008400b812900ca018c030805f018a39bc7358e451cc211f40fd80ff0356008c08f893a8047018c02f8e6100c2) (q (ReplayFast.packedGroup 6 0x533432b8601912a15ec3004043808619bc2358bd10d3a053c95288468bcf031c4bc872917aa359c3428ee08b9307d40638cdf17a635540a788470af625e46af87290d0a1a7441c8d6084c713dc030830f04c6005a2d4c8951052179c444423b847652cc13f872a84c7152428080c727d20d142af850304c6354c66d8d491a9e06dc333888d0596225c2a3c57b220a25e46a642638a020d1402186671ab235b467181b7029e211c2bd89791ace4414131872c8087136c1a280c70086339c6ae814f1dce40e4452872109460f0441987950a8e17243f04043868a031c2d4814f008622342bd88970c0325e48828ce08b53136c0639039111a0f0444b91050b52128c32b8ee70af642022d4c0c70e421e544528833029e195c2a3857b085a25e423689571aad140e9f4867b0d3a140c368844f0d3618d2281c013056e18d44bc87d30d36504c24b946689ef0c3c0fe801688d719bc3338bd680c3005c18785011926323c64d8c790ac613dc5d283470cde018464881b7025501866498017061e13dc5d28c8f0ac6136c261857500c2323c2b180c7068e413c44a866f09b619ec8b98ffd220a30441e08c9508d625e41dd90b480c3324c3378347191e0c3c00b8501018e1a740309173182113de64784bd192213dc549412b818e2234a2688970af6441409544f7836e158c780811f0dfa27e464a929f258512f62ba93e8861f140431c84bd061e32346a28d3f002619ac1a289b51a76031c18e836308a230bc1a6852b1a7a4e6c300430f897a18e400b830f00262b1464c8d5109ee2f641a189cd063a05dc2288c3b069a181227bc68320f61982250c6750a050c3e28080170c7212f418784a1292a05dc04084f700260c740bb808108a20d3406383450b522f3c6188abb0592194c6a792050abe047c322c88f0d26215c3224653843e0c943ec885527bd16a60bb85630b5118f643b87d91d1918160a7880f25a63a3227bc013063a11441a681771a960d1461a82c9029e0c9c8b28827101e2afa250d495191e2e941a58a9309b6031c0af430f8026140400b8639097a13dc34187250abe41ec063831d0a9219ac18789b906c611441a28c31069a22941649165064a0874989946f204e004c4dc8451069a0d141b18c310592140406388a522ca0c9410e931328de352455d8fdf0b3a205c31984a309410c3e33586830e4a157c280831d0b520da44a082cf0a2a0c3a2d4c34509b6031c0af863d14fd152632d8d4a89ef2a4c341907b1922324c64787250abe203c0d9882d105221242d4857b0b5613dc64b44bd8c7212f46a28cd91a7e19ac00b8c8d068a34ec2808593179a15242b0852b1a7915262a48cd88b270d1406386830e4a157c2ba88a5115634f40a791650f2653bc459811b25e230ba25ec639002e140425e86528a93031c9c744bd868a181425e8d4b1aa2336c5e7829d0cd6031c2b588830d0a1cac1a6876303622aea123c24727bd12f61a280c709b6158c32e84bd19ca2f64337859318760b241a793ab1ad6053c47388b30af61f64a628d690b8a15222c9c3190ac6136c06385930d2512f6335856309b60d14063888f114a215c8b2814f0cae15ec396834d097a0c9a32ec563068a031c6b18cdf17a652549c74605868a1a0c83d86051a96354466d8d490cd606dc32e8b468c0b1a0c83d865b0c0a19866ad8aed1589181626d86830e4a157c1a280c70cd6229433091650c09198626d86830e4a157c83d8345018e22ac417864f183e30cc58781b70cbb0a8c21a465b9aaa2bb455f46539926323c64c8c790cd6158c063834910e61fac329938f1749194e1a4868320f632440db8a391649193e48e92f08c9b2154322c6e70bd518fe37f83c28c7b1c843ef8605829e195c9708e8c8bcf179c6ef4603a7ea325a2bec57d1469173e4df80c706c64f2c61a45c9812610b423645ab8cd641a22d2c341018e19944b98d648b071aec1518b4a897b1ba42f543bd818e25ca17fc0c71ec9018600982970cea15d425e872b0e520de41bd857b27fa0184216858308d5005e0098501002e0bfc1de85c91a6a34b44d88c8b1a5634c42d285cf1859169626d85a50c4634ca2d2c5ab0b8e1c042d245cf8636531a2e4c69d0ce239640ee872906da0dac0fd8307278a17242bc43bd802e34b46458d2b1a62335c2e783bd1a6917867118295048f091c42d45cf8026322c66b83411a5a158c4d8869d0ce20774394834d034607ec13f83070b9234bc9af8977156e1b440dc84a30169172600994ff25ae3d5a183c27f046e0c1ca4d4593823643fa0fdd26303f61eda17fc0170a0234b469c8c8b1a5634c426d859319ae16ac17f869f0852389469a8c2d0dfe171c2d242ff8b56136c6988d391a66171437e82ff0b4a34d22d5c9b105920d8c61645a5818e1cec42893de85ff34e469986fd1a62171426d82ff185a107480b45939a5a136c6988c8b018e0d0431a89790af610a469a86670cad10a63e9869f0bb210a434d454d85921bfc43b45498e0221da2a0c0c70682453c4464429a12a0c1c9144017802e34b469a8d2b1a62158c214933c89af047c2e38f71208a20b2214c34519150ef61a0856326790d8e009836283571cbc1934191a0ea30d200bc191060e18cca6286a712fe06ac47a80170cee3a1a183d4450a9e49b20c8c1910e4618cc2ec86a712fe1cac84a92288323) (ReplayFast.packedGroup 6 0xa5c36f84e7082220342aa8d6b029610b433389f5114a1a148b281aa852f017c6a28501002e01840c8823f03ea356c2b38ce50682031c9e48667082235aa0fac01319ca0d044e681f5065a30ea0fac097068241d444a87d7116641b40a5821d2912101c26c8d6b0b8e107202fc23f0322018400b8501052e07d42cc89410cd60d1402f8c2f0dfe1c1444a87d710d21f142088bcd1a86087c032405f8cd60e0c2b38c330dfe017c3828d57112a53146ac85c720a613cc20e41f5802e166414b8017047e01840fa8190861f11f425741f583ea0c3c66c8d3d0e5a0d343258ab8861f07d43358571061e1bf4394872d0d0a0d341c185671aae531427389fb1ab10e0e33583bc861f19ac06393c90e0a159c44d8cdd0e861ca434294ad05462d2214bc017047e15c42c692670562005c0c8866b047e15c4030850103ea0a5c66c82ff061e163437e85870e5a3504342834d0d4e139c4fd8d42861f004c933858d0e0a225444f87d70fe60c3c617832d8b0e1cb41a6828706f64ff4a3b8c44861f22cc1a78167070d0a5e00b8061047e07d40c880c70ad650320fac7c503e908fe6958d39061e08fc0c88061002e34dc98a866b068a0a5c196430f9a6e005c11f858d128206441878d390cd615ac196c0c727921bfc616430f868a018211fcd2b1a6e06440308501047e34e42b582fe847f0d0466b419180c2005c2808d3f1a6215c411f830f1aaa159c36b8d65018e0d144468897137e0d8c0c8430f8ae226fc2c682b192821ed40c7801307463eba11fccdf002e34c469f8061047e35546b185670b4a10446b0423f802e34c469f80610a0215ac6b187c5292a337c1a080c7111e1d0c2c386850b05018600b82b11926005c64c806112be3234645816b1922159c87987c50cea2e9464b830f047d05ae00985710b1a1cb43da836d1f5e409c949816a80c3324c64c8061002e140463c8c8b0a560d2433580c7191a32442b387c5174a0c6e441830f8d0a534a030c01700c20ac664582638cf643ca030cc9b1926005c0308c8b04c6304414bc5991281098e208860280c331e46498c990cd6326c64680170a02031c64580611822098c648856706923d92131c01312be16342c3872d0f8a1a14143834d06f62e940b293fd034a3112030c66b191a1bfc3828061112907de1a493c880c3031c021c3491de1005e0098501018e0c3c02181f7052e51cc3118061002e34ec69f8b45185e35040a781f90786136479c935f076602dc0ad831d1f6d005e0308017061e010c0fb850104c501860308c8c852f0c6c14b4263863a07f42a48263052f0da4099817684c7004c18e86230cf61d74228834d06da098c6188b471a9a1c042e2935f0766439426386d10d0a0ac2131c62303fa140c26d81fd018e17141a2814f065a0b24380863c80c30c3c02181f7002e14046498c8f12be188c64a85c509b6031c18e836318221c040308ba51c46214442c873b105e0b1c46840618026257c228836b06da19ec15a84b900c254320fbc043002e0c3c28081f71a76323469f8cd90aca188c6a08345018e098c3a38bcc84c7004c1a2814f0cf626d43118d41168a287c61782631a7a164c97886670236350c3cb869d03ba128c368837b26be25da131cb450c4635041a2857527d22ae45e681b1052a388c2f0885b1a861fcc0ee834d070507de27b90610086005c187850103ee0d1413184bd1a96336c6a48b47036e0a5c5e7866f052a10d214bc0131372188c167831925e2013c0f1933d052e353a25ec65b097a33745768aa68a07355c5768ac0897b41840a784db0c9e4bc441688271062046c42b88330f2a4f7c2a194ef0a9a356214bc69d052e0774019944128c5098e311826319b635246a68b47186206dc5164263818e136c32d826319c2307c59b83c38b8a0b2438081f913364c6c443426384c6355c5738c3684c7136c06385c5029e098c196cc3315da29fa131c2c90e021bb445941f79926323c63c8c9106922a4c0db84db018e047c4078a191062199c3f98c97065a0e1a021c013002e0c3c33d80c70086098c1e18c8d136a34fc5e6834503fa34f49cd935f0766131c15c86d10d0a1a746a1821f03ed0f0e1318043061e14040638541068a13dc83083c31a96354c5e7866f111a225c8828d4d0d3e389483a8c30878713dc8308501061e010c13185410a0605dc1a2854709b612f416486ff09b6031c1e185a90e0912f60638b8f0cde12f432b854d8d3a4a922a3c4db068a26fc5e98d5506c6053c61a86ff0b9e19a43828895105220d47b88ddf10f62494090857c8a83031c4af8c93191e326c5d285630cde0d2c1b193cb1821140e5638aed1ab912f606384bd29ca1ada25cc0131f6a0ad433d869d0da2131c25c946f03b912f6063888d0d6e225c2bd910512f230dc6b385c70a99098e00b830f0086004c7da850326be0ecc031c0b900c344cc9894043861e140406380431a76323469f8d4719b20d140308bcd0cde159403185411a81018e2b288a522ca053c4bc87d30af60d34375806280c3010c66c8c8d002e0c3c69d85651a8e0d1469f8501097a34f40db80610cce140c6a14061818e223416588970af644144bc8d4080870c3c00b806109ee098c83081f50a02031c0218d4b1aa6336c5e78d490cde53340db88950a8e0b2a021c1f50a02031c26d85c90086339c5db8cdd0cde)))) (q (q (ReplayFast.packedGroup 6 0x19a46ec42b1836e1a741588729134a1fc2186c4c70cf6472416883c301361b44186935303d24924236454da616355a02fc09700de090c00b85011a6215340c4828d262a031c02f8d2e8a9b0cb416893e90c4615e42cc884309ce3ea437a90e103c6178c1db91828027004c6f74549802638622a3c0131cbd13b600984ec8a87004c6be454180261e12228c01308a1054600981508353004c0d442c180260b02232c01308c9140e00993f689fb004ca1b42ab80260aaa1d9c013076513de009931689e7004c821400b8026002a277c0132a190cee009833a89cb004c2eb44dd80263c5a25ec0131f5d12e60098c528883004ca374439802651c221bc013086d10d6009942c85b3004c16c441d80261e8a20cc01326b10fb60099324878f004c9a243c3802625da1dec01325910e2600990ae86ef004c872437580264232198c0132121033e00980ce8067004c0194327802613920b5c69d045e05aa158c0130cf6500434e81dd069a0ddc9a28389098e415a14dc9791f5230da121c537012f14ac037809703fa335a0b5c1fb0e51025e03781fd156e025c037834902d6018434e91b882d715ac28080c711561e4c417816b078e047c0d884fd02e6136426d814b2912354a0b5c56b018e4f2436e815e812f005c6b28abf069206c42c892751f520d340b5406f8a02025c6a28d3f00de34f42b4866b19b2090c55c406f812e34fc66c85011572351433582430abe15943928d3b1a5619d42c38d430d0a01ba121c349018e21cc3f5831b1689025e00b85010486337c672809719ba2a9c0d9811f0ace19ac0638cd705360a340af88ab2472136426d87930af6336c0b985711fb90a6e5538cd7023e1f1466d8f71105a215c2d58ce306164d346704243812e15ac00b8501064e358c6ad8331158a0d24168811f05620dd4331824305361f141178d511f8e20c44074375823e0d2416880c71b0e51340af814b0af6136426d833d0e521bd46a887c51c6d0ac606382b107da00b2193c3270cd6025c2b580170a020dd21c1c1b711d10dd6063834910e61fac1ba8abd14ae06dc51c43758692031c0d8811f1aea052c63588d6865b0b44194c37728b61cb2193c0970ad6005c6aa8d31157e0b44193811f0cc6525433287c51ac2352c1178f711f8e20c2193c349018e3bc43f58b4b06370a8c184c34903620e3217fc5df2621025e295809683ef15c440640978a6e005c06385911f52025c2ba81f719be33946738c1f0cd615ac37f82ff279107de00980970aea005c93a837706ea0d342c891b90a02031c17f81f713a235bc6b293fd0cd615ac49685c083ef004c2ba8685002e3ea428081f70612273418d8c3a861315d42b5866b018e220c9e590a1171d0bfe850828c83ef004c2ba89bf186a4ff41a48308812f335c69c856b0a02031c69882b105fe025c0fb42ff8ad60d2417f431ba7fa0c2682c85c0859b0c7ca2742b18cd634da14dc6670cd635aa146c34906962eda121c66f0cd62f6211fcf9f088e0596290802f0275017e0db8f30802f017c00b86bd02ca15c427385991086534c3968979047e15744038f9f088e1374290802f0612054a0b2c05f02ca005a11fc19b02ae13bc45642378b1a5224a0d855882cb16640b242098cf61a742208209046e07d613f81dc832f3e7c2ae41898cde2f2a0b5cef9186905964bc887080c3199c69a405f80c2005c0fa805f1a7e0d140b2816b0311059602f8d3f03ea01841a2801702ca062669e856903124cf46a141899a7a15a46a28571018e110433a897f1a8239cc1e090d9047e082c2cd92930871059602f8d4519b234fc33581f5002e16342c3872d0d0a0d3455c81b10f8a05945e6406f84862d1202fc01700be07d4037816b032e104400982cd0ae242840bb845106d6062211fc675088215c48d290d8832f017c18e806e831315c42738599054a534c40686b10c1a4e5a0b5d26702d501be0fa8061002e14040638345032e15ac03789cb138e358c6728d5b06621f145ec866f299a229439087eb22ca1e54513843505960a6c146857b08fa1cb48d4834d03121e94194406f8ad607d40308345002e1404063823f19be19ac390888f0f86215c3e28bb7166e19ac2c2933d0bd6087467185c300dd08fe2b58061068a005c28080c7047e525418d8501002e01841a28197047e525415881b7083210d2158c56b018e0c6c5e8423f802e1f140facd2b032e4c540308501018e34c469b8ab7068a047c3358644832f14ac02f4191a526156202fc061002e14040c8823f00be065c2cc8d4703ea35742b383450ae242841938bda83eb27440fa41979ade339c0cb85990cd60ac46ae43278ae2139c20885551ada10b410f8eae8563351c2b38341018e2294433857109ce10442aa8d6d085a171c32186850e620a5e063834d117906ae0a5880c832f339c1a0866b1a8e031c2c6856b147622940d587eb22ca1b7c396834d064e065c3e2816118b22f6a0d5c0130b1a339c1a0866b13a2031c439888d114a1fac8b281ab187a161c396834d050e0dec9fe8f63188906ae1a080c7059222cc836814b043a522420384d91ada171c43b405f802e16640d5805f1a8a08fc0308017018e250461d86ff052e356c2b38345279215c436b4297939a07d62b882b08357005c2cc806100be33941a08d45002e08fc2b881910a02031c0fa8d5b0ace) (q (ReplayFast.packedGroup 6 0x10d239dd2f311ae1cb4399cf910e551b361fa84e70d991cc67788b928e5f1c4c36c86e30e1e32b430c8aa08b3b0d141a58afc88831cac2ce84408e3b0d141a58bac8e330d141a48c828e2f0d141a58bb28ddb15a456f46eb8ad232f2374c56b15a51b962b28c5a8dbf0fd427382df101a16642b8852123ba1b7609d802f088d1b4e71c86f48d9b16649cb93048d7b15a462f46b78cca2d6a357c3f5272e4772355c56b0ad2367a354d2750da646e234dc6ff0dfa319a34cd20d29a23ef48de46978e261c3c5984693a7921bfc37e8c428b9f0d242e7468d86960d145d746618442066c98182e88cbb05741cc81a30a41196e2b58a828caf15ac61046538ad22d52327c64f1732199c5ce464f8cd219bc634433785a228a419b451f8a3e40bc68c464b809e00ca322c2e90402328a321d3d717d619a46d1463f8ad630fa31ec5690ad63662303c56b0ad22d8a301c1b722fd18060f580168bcf2f2c3348d34812f067404b45d79782346410f8c828b9f0d2c5e045c98cfe43ca2d4c4eb06e91696389870f19a1166e2cd8d6b0cd22f622cdc6650cda2f5a032c58d00c91656a10812886070c0c39645938e261c3c642437986f24ffa2adc66d17bd153633493c889f72bd43348a7889d3042486944bb851a142a235cfcd04b910a61ba85d5086d10768709420861b0dec18643c786920d141a58ba2806300c400f81ee86e3137c290436f859e45ea193c3270de90da625d84c9019d0c1e1b78371019d0b2e00f841c8557397427b428d824e0a3214dc6ef0c2e1482146c125006509c635786ad019d0826789846483f713a42814189821204a20b5c3b7217d04ae34e867103f6077202fc7af1c45005e00b852700bd018615c90ee80bf017c2ca8017216634e202fc59502d6017c1b282aa80bf165400b828d00be19bc030812b031211ac1048bce825709c48598d2c80c314e42ca828d00be005c859842900c1017e0b5859505960a3402f829b06d2165400b90b30a9a04ac4908345216615340638c3318622e3c53f856f209e4bf4424889522124414183412b8dee32445d28a93069606cc09543698b2a1bdc00b827127d2323c618855f1eb2276a14dc16b0b2a0a6c165c36905571f4c31a429b8b2a0a6c02f83450556159431f42ab8dee031c6198a7f036643aca2688950af644144bc8c36853705ac4af83631822017c6488595152641d444e884d221215ec4bc8634851b0aac649816b0b261bfc1468d550ad2418a146c59503fa34c20b5c16b05362b1a0b5c16b05362a9a0b5c3c7051a198c2ca801724a64ba4155818902d60182155c0170cc61692146c05f05360aac14686f70b2a031c53782cb15790aae2ca82ab002d0f1e02f80170b2a0f1c37b829b018e2a9c55f8abd055629bc33782cba99a225437b80c7117a44141a687d315810aae33e9253156d0a6e2ca801700be0a6c6b28ce71aba15a437c80c709f616a214dc05f0b2a0a6c2af92510a990a6e155805f0b2a005c1658cdf19ba06cc2cd855b0535166e331925319ad0a6e37b80c7289a4f242bd86fd0dfe0a6a2adc4df05a21bd42e1871d27dd0b2e155805f0b2a005c0d883490596166c2ad867d0cce4ba4929816b1a690b2e1a481b10dee017c2ca80c71aaa17245e982cb1ac219a479845c98b2a005c33e85a5a4a634c2155c05f055635742b48ce71aca1be406385a50b532f6c337901516a516961558595002e13ee9f485771a710aae02f8595002e0aac859854c8597252c0ee42ab8dee0f1c02f8595002e031c15584fb0b4a2edc66e866f209e06cc30082ca8b4b06c42cdc55b08d606242bb92fc8ab71bdc063887323de22541a691050fa61cb46ab857b059513ee2ca801727d215dc66b80170b2a4fa42bb856f05561bdc1e3805f018e06c42148061115621cc8f7884d112a0d3488287d30e5a22c46ab4429885218d2155c3c700be337c6aa81b10b3630d41558bd309f60a545a544fb8b2a3d742ad86fd0af625e46af42ab992635544df8595002e4fa40f4856f1a9613ec08d84df1c8650f40ad8119055618d22cdccdf1aca355464981b91ee50c1e2bd85e683f70c1c0fd4595802e149c31c4593937e0d8c61a4583a6ba1caa2bec85110ce4e8a2acc6a71211155626f85028a9b15a469745018b3221c21e3c349068a31e21e1c60712cd0ece3538730872b02ec06581c086bb1674067430d8b2a1cb216fc59d07290ac61bc947c852f067c290406f80a60d7202fc523002f005c02f81f300dd090e9af83b280df01bc29b40979c72056416f919a80df005ca03805f80be336404b8d3d048634fc03780170a02031c5a28d2b0c4635041a481b70d322f341868d430cce513497088bc848714dc04bc06f00be07f4695405f8486025c02f8cdd0ace337c03780170a02031c14b862319c20ac499e8ce3061a1d1c5db430da4a215c419682d1280207749af830d078d0ac602f829700de005c9288571065a50044c3828d26be0c34067429799ae017e00b806f0486500404b91c9065a017c928857126be033c186828d002e0cb4928857123925004067830d098e15ac31182d10a02031c1e182b108d622344398855109215349be857b052e1cb2158c67b0d3a0774368834d05120ac406394f117a10f0e00b832d24a215c48e49401019e0c342b582d10a02031c6aa8b4b17a606dc14a82b11ac2) (ReplayFast.packedGroup 6 0x8c2b28c7d10ce019467b43558dfe22a445994d6834f1c0c18f8523034d092e1a581af82e2092a0d3c2bd0cca1bfc382889b0e86218c44b88950e1e1c0c37b81c510b64db41aa86370ba222843c48299299a183c25186bb1fb626444c6899319ba33b468185650d161a240d381af0b3201c433f83d925ca1e1c27093e328421e8474c43558c420d521abc1b3177d0d5668794cd1785051e0a384f900420fbc03486ff0e0a227c3f98355036245fc3b78be286ab1dbc5ae414789f20fbc03480210dfe1c1444f87f30e060c7c0d89425079a173c37f8705113e1fcc0d89425079a22543c786e920e23be41aa8357071a22743bf81470e060c7c0e283a10c6e0b441ebc5d112cd0f362eb917f17650e8627885e507f60f5c212842b082a3fa47f694bd1cca3fac01c847b07420f32374c86f144113e601083ef20e21bfc38784930e82344c29187a289b34a34290406d8c6e05d41fd842b082a107c7419035206601b450541ad86ae06b41c5446f8ede2c0a1f7c1eb00d3008437f8705112e1c3c381831f0dee01a49fa83ef08de224455786e90b5d11be37f870511361d0c44a870f09b211bc332858900862d9226cc6ff0e0a2254414870f19f6346c4cc811f101e15ac33284f91a0a4f2426c8f1125321c64168944f02aa20ec2a0446f8dfe1c1444f87f3170206c48bf846f1b05175e0ed8b328b130a8ca05446fa16241ea1f7c52300d3008437f8705112a214c44b870f0dee01a444883ef27be1bb42d740698e060c7c01080a9038a4fd441c86390c6210ac2128415083e0fec2fd8e651fda3fac7f4806908dd04461a4874081530714a7b86390c6210ac212841f082a17ec7328fed1fd23fac05491cd02210fbe9ef8aae80431bfc382889f0fe622543eb870f0e060c7c1f781eb0bae00841a486eb0f2222ec423866922fe4bbc9e581a5152a15942c4858d153122ee1a48fad03411e4633c93070b9d1bae1a4870f0f2207f458140218bae1bac38183ef03d614dc37f87050692071444e884d0e1e1c0c18f861d0f2229cc5388a6f036e4df42b483d90af616b40228fe90946100c010461d86921c0c18f81b10342187426f834d0e5a3ce428a89891f95175e381831f07de07ac37f870f117622cc2eb8a6d155219a448f45d791760fbc0f586eb0dfe1c142eb889510521dbc515856d19d2203c67548bb87de1bac0f594e70bad22ce1e385cf83ce0b44a2785cf21bd175e37f870f0e060c7c2eb86ff0e0a225442d81c511361eb438788a10cd20d2c3a08cdd00e2187410c81f91a1d22865df8bb7036601c48b48e6490b71c3c37b8b3b10b22bfa3c8c6692796157c51546eb8c560fba2ebc80714da19a432f45cf83da06221f7c6ff0e060c7c9fa8705112a227c3eb87f30dd622843c885cf10b6076c0d883ef1759173e2e78c830bae0b24192832b069a053c6538d048f23173c37f8705113e1fcca2781fd009e17d4979834d19de1e44a218b5691434fd437585cf0dfe1c1444f87f3112a1bdc41c88a1116650941c68bad052a2cb2459c51f1a1a22ec64148a19072173c381831f289e22840278ef90bea4ca2375c6ff0e064fd4382889510520c7c33e88b30dd64c1c45f93e90ada15d456548bfa89e4fa40fe81e9023615b4094810911ae0d346b98f7115b61cf61a481a08dd74fd445986ff0e061c1444f87f3113a2134359831f038a20e4a1282ed0e3225b43758b2d12e232f41c3838d26fa0a3c2d6834d06ae0a8423e87d323520fec31a42ed8cfa0b44a2781e922d2399445a8fcb1ede14dc094841f082a10940848fe91fd63fb439e803907420bb410a8fda916b443ca4792f2916719f437f8705112a20a455788a1260e33ec4078d05116315b49f448a1932a265c4cc8aaf167a1bfc3818705113a21343bf88930f9a1acc18f81c51072343472d85690b5a11f44508c8305920bdc677812d1156046c08f82e907a233ea455c1492206037c8d448a1967a513c08d910319be189468b8e1b113307e47e548878aee4fa23a0c56912e518fe31f87c50e8121f65c98f7117291c5637e871490f7047c57a472f8e5e5032011c11f0ad6008c77844c38aea130c93a8591121e254a43bccc125564df220ec41d025121c62cc8578835715c40d544938cd219945e34395a3721aa4249839512a5219e63e821f1775197e32f8aac90b729d49778a9c86bb167c1ae48598cd25332423c1fd14e120e67be8edb1a1919ee40b933480c319ec03044b58682287a072c0e509691b6637e89d6836b1b640da482f88fa20ba1f3c0db07cd00f60cd803c887b15c421e48378dee37d240cc32f103115862b48fde83b70d040ed42278ac2089a38ac56727910616133818485db100417642138682084a0dac715036920ce070953a800b060c002482f8306478a137c26f2ab10cee90d833a904f2264335866518d120563b286671efa3b6c450480d86960d145d847e786921f9a403c34b14d91fc61a58b8c8fcf0d1454847e186920d2c5e247d986920d1463d47c386920d1464246cd8ae21b3429b47978de21e5c21a47b58e5e25ca3d7d50912e51e960f48fd88d5b1ab42a347a3923e33fa193c465064d1e5e1fb861a8f2b15a46ce479389aa11b23c8c1a114e91d062b5856518950f4637983d10e811e1644f87f311361d0c3a3c29d281e20523a2c569172d1d06169828d03b2))) (q (ReplayFast.packedGroup 6 0x2a6a5988190e5501b62b28db080d31c3c42c4023867a53ec00440218042008c58e8c2715161c2c44f87f300d22e748bf81b9096e3182034c02100462a2c58e8c270e16227c3f9889d109a25344a8870300d230640d8873d06120d34132835305460a8463984b703d64fa43e98c610abe396c2d6863508fa0fec8d440698042008c5458b1d184e1c2c44f87f30e060c7c39e8309069a0a8c639944f11ae07a4032818880470084381831f0dfe1c1444f87f300462ac4531806914ee0a54a21834d069e2a8445a833725e6235c13a8e4b117101a601080231562298c37f8705113e1fcc44a87d7069201a4550834f0a6a50941c2814f0eca0a8c56e88b115e901a601080230e060c7c37f8705112a20a40368ad7289e01a40f4811b02523dc40848f1115b901b601080230e060c7c47586ff0e0a225442982d1289e07a40f581e3024a2bac03485730dae4c2c1938af080d31c0c010802303d62bac0da8ab1069202a457188910e81008e37f8705113e1fcc0108703063e008c034873d069a0d3c088806d025a173a088c1111fea2ec2096c02300d21cf41a68703063e01b4096944f066e235c09280c90bee07fa096c12d004601a401086ff0e0a227c3f987e10e7a0d340368765038a45fc1c682a30c3a302a096c02300d2008437f8705113e1fcc39e834d00da22543c78703063e2c240d888e9289e235c5c2811b02961e4476b8b7880db1c0c18f944f25e6013c2fa40698042008c3f086ff0e0a2274426877f11261f3444a88290fae225c59f8bc5028a164c64282f7025a33f44078d0700d23c440a58fad1d1901a608f856b133e26743c786f70eca3444036860f1cb651640a68068825b148c0a386ff0e0a224c3e68021167e051464282f70592164c0118bc5133e267444e884d0efe225c38186f70eca34442b48e5b0c1e16b4678812d08fa22ac1ec8525023632ba0a3c1450b26008401187e10dfe1c1444a882910a6346428f87410bd63444373852319fa15ac4d141458042008c3f086ff0e0a22543c78703063e0b44a27804f21a6046c0a581090252148c036c7651a2215a40b940238dfe1c1444f87f30042008c0368111028a051c0ed81fd1949051e01083490dfe1c1444e884d0eca5094238834d10ed05160ed831b19a104460ed8b3080db008c381831f289e07a403681290212235c1a6873c81530c7c3b281c505d901b6381831f0042008ca27811b03d622d4032806d0a5e1c0c31c406d8dfe1c1444f87f3113a1dfc3818765038a02a40a281491f960854178838a80471bfc382889510521e3c0108703063e01b42c987c3190a008c67e856b023e203c27f8d07078207ac68c872f078a34946788ce30cfa07f4152843d097e1d947fd83048047008c37f870511261f3459f82f705920444692866b0e82344483e8cf082231bfc382899f1342267459f889d109a1dfc359867d260e1d9468885691cb616b4096847d19e222ac08d83d105d101b601086ff0e0a22544148703063e513c0f4806d19fa04a440781091a0e07dc678406d80421bfc38288950e060c7c0f58d1903d2078ca2782d11342214c09280651a4a4d341938d1e80cb19f47b7404397da1c245f9402383d63462010c70f0042008c53e8a510e16225444f87bf0fe6010c53483470cd20a548bf81af12e5010e010802314fa1c2c44f87f3112e294438786f700862a3433282a31836128c1a485af0e820e342b28a87034a311454240438042008c53e8349008607ac54440438cfa1c3c33389730e82196c9838a8680470084011814706921c2c44f87f3008601b47fa831b173d010e0a3870b113e1fcc01080230222010c7fa80210046051c08880430e1622743bf889510521e3c1a4870f03622e44032871b02ce2e4c08f8173035621f20b3c9110aee0f640f681e70026046c0a4862b00e22e3a032c6790e1622544b98731260e1d12021c6790e1622541a4870f15f619a4032930700850446385889f0fe6193c0888ff5279e2e620a3c02300421c3c5c687f10cd21d0461189730a46195a082c0711d0501b6385889f0fe6226c3a18b1f0e8e2bea011c1eb004600841a48105104e01b4088870b113e1fcc18482a320fa311a088d3cf16310416010802306921c2c44e877f112a20a43c7823d0e1e044431f89730cce313c0d881a1023e05140a48179020a165c95e888a822319f40118021260e0d240368667110e3102036c70f12e64f3c35e404380862c4a034c47d115501963a08b16804700849ec81eb184900863878703063e1bdc37f8705113e225c3f9802100d2008c1f782bd00ca01b433283490b5e1d0408882a3070a0e341a6816702e205bc7e08efb1e8e392c88888b9116a4c0a088ca5f0ede2962036c6ff0e0a227c3f988950f7e299453c84fb052a45fc125917280cb1bfc382889b0e86225c38786f714aa2acc2498a6d100e0a64307865f0d76159434285871555008e03480210dfe1c1444d87430e060c7c0a3866500460fbc08880650b12069a032c2bd0cca1bfc382889f0fe6226c3a188630e1e1c0c03282a326da1aec0d6868b00da188429b41118a4604420d3c6ff0e0a227c3f981b111d211ba088c6650dfe1c1444f87f30e1e0c6c032c6ff0e0a227c3f994f711d204445824023828e199403480210dfe1c1444a88690fae1c0c18f83ef034e0d5445985cf29ae) (q (ReplayFast.packedGroup 6 0x444ca4682cf12ce42dc0928507046e13941ac85e327d200c2091c537024614141708a2b27d24fca091c0a3072e443c051839709f6198429b839d032a0c5ca42854709be13c40e180b3218a46b41de834d08a2144c33d872912f21bd434e82c705a60f64a8482e50a16157c2b081230bce34e45e58d2f06961d02091c587054201c417c820707a206340919354840f085410342f995020be456745879c42395c0b48e348ac32c442ce8b5b16b22c0c5af87010a99114626f85210e4e1b4433c8451046e18d22a3d1f7240513ee051869889f3144c7cf864685c314244a742458572090a051c24505c20aac051438f9052203a051c0a3071e0c7431a87d30c71132e304950a88e704a41608595020e1824290435380a60d4a051c24505c2028c155c5f303fb1bd498885a881470c7431c80a303fa42cc29b40a38556231c12282e109f207b40f381eb014613ec155831d0c6e11cc31b84cb048514be2ec81fa89f30aac18e84f90c7113fe0f384fb8ba207ea155c31d055643148d6853705c2137c91e84df05ce0b8418e86350c7213ec9f987a50a1513ee3918f1d0da10aae1708245063a0aac0f681e70be613ec0fd8637145651542bc44fb855617cc27f42ab863a14dc170824509f6524415544fb89be0c7431c863509f60b9c17087350a161c8c4b38f1d0c121b44995852f0036012c0ac8003002d14be31c84df0a161c8c31a8f1d0da242dc1cd81ef13aa09741b294488007242c71683ff1dca000c29781631e4913ee18e84fb0a6d07ee78a81fb006513ee17084df09f6174c37a412381fe048a297cf3307fe3cd227dc2e109f60c7431a44ff85c2259a27dc5d912cd05960b2852089f3502431a44b785823c7224dc02f07c5124e3cb83f70e4e0dc2239c0fb048511be24784d487c342cc1f04467901a4fb438e43d387a62b22228c6c12a05112e88693e5072d0f361e68e7087a30f4480e4405a3920202200d10b26fe0e5a1f7c1db002d0e8636586cf26560e841ce43d9856a19f48838133032a0c5c86281c3077a03dc12e91fb0da1080e21a820287a712a456643d19cf2100c80c43cda016100480743a18b7a47ca1c8c04f216e1bd42a085d503dd046e08d8fec871717e41a9436fa06a40cc1ff8e8286ab20343d74353a7e20f8a19bd10d221e0e5a18dc02f003e04a218bc0b90192070a182c1c301920afa17bcb451dbe2c92177c4671ca90bb606086ad0e52126c9144029958a2b04537802915250a8601b80350005091618b91c91291076e3b481db24023a5a066c0cd01764314122424b863a5014396839701ea477a11bc6f10bb61774101c28d05d107fe10f8bf083cb379c7a6839c83b74aec1fe8e908237100c7f44013802606bc08d41cb85d2013c0e541b58c2e0c420d7c52d15ee06bc0da8b871bc20c5c63a81f90a5237540d985251b5a047c9718cd315da370c27385991e721cb41c8838f29523caa0dac52d035e0c5c2948525036a334c1688f4b06ca143478e872a836b2bdc6ea8dad15da370c3668d8c835f14b452483630a5a14a42928dad18ea06bc57b8a490d321144669834d06d619841a286051b861664a6992d123b906be29285290a5a36b463a8af714921a642288cd3069a0db433083450c0a1b7c6e141ad868a18120b2c7272451046e009810d170e37940b2852315ee35b40388dd50ad212a40d985ad10961df44059103080a046c1e082ef1b19059657b8d6d1b5a059408f856b1bb63a9c1e284ff105a215c2f741658a6e1dbc6c6414580a213440178128821b05142938a450a56374c57a831d021a36ac34c845119a20db43308aed1b82139c2cc94d30aba4da47cf849902ca4daa0d3d0c51e990516293852b063a0534086814515ae36746a18b67036612a403885ad10961df4881811b026e082c85191f31cc90516295831d029a1bec34c81451872031c4e28017169e325c228861f03d60d141a68d670b3649343a441458a560c7434c814d028a18cc16f81af035a06440d38aeb198e1dd457687c51b6d06b650e8dc715c62de42a383c5023e01c415991010f01069e0d681a7068a33020d7cc01101a06b60d38dc719821c4c0d041a78df612a40c88aeb0ac2331a0a2c52b063a1a6437d814d03ce187c0f5820f0eba11441a681a7028a198c3368be114ee2ec48798aed2325069e5718c611b9a2de408f807103f23cec4b28e70828b20340d384a9028a298c5508a770e2649720d3cc611b9a33045bc8f590f9e1d220a2c4a9036615845138b311996051460c415f8cd61bec1a5860f0c9a057a0d0c6fb111e215c1e285e90dce3ff20bcc4a90ac1043618e807fa2260b3c6bc801d021a041c1b783110dea182ca2040139a4e14b42958ce31a4a3444254817900fe346459f8d110ad21d9455885ad00e2212c3be880b2206101408d811f078233f439a801280ff338c6928d11095219ac03f41918d2a4c6c35c407f8df234442b48765038a01fc3f08203144d01fe5588ce303d22cfc03f80711e7d05e669284cd19c634442548765038a1a82009c47307b215dc33f83d31ef6012c00981e5013a02ec076844b21b505ce186856d02e616342c381910932111c11b802f02ad05ce1b98ca682e3159467b416f8ad615946c941678aca2db20a6c56b0f2905260db8f72828f023c04593ba828b07e4704412d808239c2088c14f0a69) (ReplayFast.packedGroup 6 0x65a27ac51505f9084e41c821289db1c4c3878cd2842736e46648a4118d9030610f821280b702fc06088f1135a24c45248a4d0d62016a25cc6a924ea1644065921489272ad46448d0b1a022bb468a4473998a0d3c6324465a68611948f744678e4247bc3f988e9176a0d3c5d0419d82b6066c0ce872c88cb06c453d44518cda363a21fd42100650f4e92a872886b319842ae42b387a62ada0b7d509056610fc0b7410d86b20434019443d887a178ca2a444390ba229221fc70527da2254429930b1b76158c6d3417182e21c2a202c70b0dee05c61e3840502e210fc3c28a04887f15ac2b28be6880b225c44687110e2604cc63f87851751100635394c506b61caa1f7c7110e260f8c8bb8cb487c71c4c3888133175231fc1c18cb287b31c443898c9e874f4f249e586fd182d0e862b785250a0104ae34e884302550e7634e812b82561ca21c5c61915290d9e1b3866d0cde346a1b3cbc70cd62f0205ac1b901690d0e7e28d8c866f0d2c1a48bc8844f089c55a43258362030a17cc34711050bde284814485db0a748b742e199aa31dc57c8daf035a3712163caef1b4a36e466484c51a390ad616382b483f739940fd8fe8858f0d0c1a38c88856b2ed41a08bc883ff36b40ff8cb0805b223c0168ffd10ae13d2106c5df021b0834086429b8ad615946cb41718ad605c214bd3b71231065e28981968497419c69c42458df21bec5694227836606c468a42078cd636120fdc3ff1fd507961d38aa6837f1be47bf411b823639920d3ce4b241e0ce20aec59929a613b48ee84430ca213f20a9c7110e2632ea09dca7917662fbc5fd8aed17e904ce38887131971049e37981a3052d043621f9270819b0334336866b17b903366c1866f17c5028e6d78dc519aa2be45768dd6804b0114012408185ca07f2014cdc9078a367a012c025014600a4889948d01020e7416785231af2072c2759511024e1272040c029004a028c06681bd01010336014802501460e641b380818a460b3ca4691131af216540e5802706224dfc2e8829b07de163c25c4029804a028c01480cd01020e740df8242819b081c01440ab85aa04ea014c0250a560e8401280a30a5610140148397073a06fc0de854701560ba437986f12a220cdc40b800b019a07b43cb8636819b205c19b803107f206fc29582ed001642ea014c0ab01460ba48af802904420e4c49440ab880a009405182e5009e148c32284ff00ff14ac31b4029a4ea009605181530a4e01fc0a98025014600a492880ab056a441c09990c900c24c4c0e991fa8157494429380cd0c52149c32282d50de6188c77680ab25fe0e5c86483d9032a0b8449c40ab8c463bb41224029804a02ac01485c90c6500a60a9852702ba07ac01480cd80a60e2a014c0a302a6057429381eb019a07940558eed066200940f685f30dea165416382d505a210d4106824b06d60db41a6813b034e1ac4394857b0a260efc2168029034a04340ed859b03f632446478c8d09b6089a0fdd061068a07ec10f82f7064a1f6c3e0886d0b0a19242e58d6883f70d145c78bcd11ce2f3a014c0a325fe138c144810d03b600a20d3c43f2489057631980ab8146054c29380250c3e057434187c507c60ba419f801d03d210040fd845108e6176c85a80ab25fe069c17c91de87c700940a980a302ba07a41f1444b962a2c5c5898a5115da2c321f1c6f308960574341861f0a4e119401583e30801119616982d10f2e1a9ca5993130d59057630f85270c8a1bcc37882d504960db409d815d02c91006045840124651146489852e8883022c04880b301821e4a200c09101660304464846c87df0b3c32243d9898e0be6074846c810347247f3808085c31c9c03084408157457c055846c8567119c9e4415382a614da0dac2e5076d054e01281530aee494431b41538aee494431c8123a5ca0b941eb402581460094889948d059e048c293859503960c443058400824f0b3c2ca81cb0369048e0918637004a048c29b82cf02a5009609180a3004a149c093850f0a26057431992fb03da17cc2fb85950dea1c94a2782d50af21574110929728090576289860d0e51049e01280a30246049c97f8397032a070c05985470a4e13341708527066217dc29088710e49049e19b8527024e07ac159825703d218cc392857909ce25a49ca81cb0d5a1e5a093c52727260334093863303da0cc42f985f70bf21bd439282d5086a15e41df854b0a42057409d4127a7260cdc293861f0402191437986f10c3609ec92f82f901ea04eca0287270a41009629b81230c6e028c012910d02460f64174863903d607b49c98797024e497c07a839887b3048c172815387ae18e2012c0250a6d049e21a82d502a6124a012c123004a049c1d0c1eb0c71049e202863701460ba416a863903da0dd41cb8337092647b41ce402585ca049409380a3074207ac01285550c69009605980bd00490e8609284df080a0e42091c0a30246149c31183a1059e35e40e584eb09390e8610380a30246149c31483dd0742188c97f90c507de0ba4169801703b60fe41ec803087df028c091862325fe431431483a10a4e114437883ef2a021652228c01d07b219121f7c0a305c30f741f7412382460ad40bb82e087a3119430d42f982ba197420c852085c3048c103c2b9056a1014121412381460e5c1ce8195038602cc29b84df0246))))) (q (q (q (ReplayFast.packedGroup 6 0x183c39087df0222175c99e8c6c82232c8408881ab0a69081e292863883ff157493a852303360d3441b907d053611920e3c14919ea04cc0a48207002a073c276855d038e41e430b81ff106e2d7c2eb8c4883ff00540a48133038e073c0ff859909f215bc422837083ff15740ff86f9042507fe2ae84ed040e185c0ff82a320f221cc43f86bf0a4a092a0ffc20716422e0c5be834f13dd073e2ec86a7080242ea0e3c2070aba46e4291819b0d0a1a9c0e788372a1221cc43f83e516bd04ce0a48015038e04cc6448d270cca07fc310812319ce340437d81ad1a2a05e455a41ada4ea066c1a681ac83ff052467a81338292071c00a813305460a0c0ff812303d611ca0ffc55d24ea148c0cd834d053641f46c581fe850704cc1518149038e005414181eb05460af483c946b09da157431085e6850751ac2ae92750a460d340e781eb03ff13b484786fb03fd04ce0a481c7050607ac09942838a4607ac27541c7802a1744090c6a70802288c090861a8293005401085d90d4e100430d90bb1446048609081eb0a1e526a090c3f70d4e28542ec83b30a3207b427e411d87ee1a9c9a540c18b56223a00ac707002a12e4010811d181e31dc66a8b891a5221d46f282950181047600a84b90042362c099811d1a46163c5e4411d802a12e40108133057a0a8c23983a1063e456c2c44015878e118c00a811d0f62378c63b8cd5171234a443a8a24823b005423183c702660524141841122b612d40a983170532071c6448d231856269c4d58d0b05921c0430e8d010df6136c3e5888d25f24224090811d105612a42e68dde838f118c00a8133050610448ad81490c3a071a141c01519ea118c00a813320f218741e38584838f12d42b18153036e1bec15a414988a219b4208831682670af45858b7d16422cd43c18b430cda0d3c2b481b70ec637f40e38e10802b118c1e386f7002a05241c1841102660cac141888d0dca0e14681432b87061044231801502920f1c30e838d1a420d9c67f8c291a12321c882814f059222543eb88350656249410e842d24890e361e3838518de2e7c63186fd052a3ec21c2c6ff0a090e0e231801502921bdc1e382a707060a0c3f6888d0e26330c5d98603190d0a0e37b88970fa244141418dcf199a164c690438388c600540a48c4719e61bfc2ba4149878e2d045998b7b02922c7a00ac463078e0e0c00a83a1082235c42ad871318f60af418f8586802b118c1e383ef002a25cc30e9060802b118c1c183ef078e19b430e8015172e2e6c5c681b70dfa158200ac6f7078e1bfc83a88951126227c41488350f9a1fcc1c28ba3177a2efc5dd8bc3122a0b240a78aed09b63dc40fc89251112048408e83ab00290e16151838d070a0d3c0db8baa8ab7156c4b943a7a7921b6c0df869a8707118c30c83a70742181c3368382874f0e9c30e8564874f0f1c23186190cda0e9c38986f70c6f223444b93cb220a2c6a30ec5250c6d0e9e9178b290e220e9a30cc3c715fe2bec57e81491609118e2948636855f19f405c82af04fe11ac12e84630da10e6e33b86a7073625fa30bcb35198a22dc66a8cc9191206dc3b0411182222c82307cb870bae31d2088cb4302222dca1cdc39b0e4918166d58dc110f63dc22cbd06108961bfc2cb44d789ae35ea1a5c34b068a2e9a1c1c3c712e61e7c38987f315fa2c8c1c18b2a87c70f1c4b9879f0fe60f8a275c0211b1613b45858b6b168615ac27545df89da0a649a185de8bdf303c66a8de51a52371410f814f052a3ee22efcc891a4e177c68545eb8b8e06fa2f3c4cd0496384a2f1c2bd16162e1c59a878316e6177e10f814f1f7117762e385cb16fd176e83a902526d9110e6698cb119aa1bec33284ed199e334c45b8cd508864db22ebc34f0b61158e2b18d00896b12d4662420383d2078c10145cf836e1f52113c1b7044d12d668a8db516fa053c25a45bd98ca1c046e845afa482374488f8e2282df19bc0b745ad8c86199c08f8a768b53464c7b8876c8b2f167434b93c88b270a54a71458f85b6349a239c04703fe1bec23945758ab614163828893113e1f343f9828322fe06dc282454b804231d42a58d26862f15d45e44283978e2ecc60394b1173d010e333804280db1c740368972842338741088283062d15962b2856b16c116367118d8885b70a6434386bb10fe2204434886105b64db460e407b90da01ec6c445899c1a11ca2c3c2a31c1d156e2ad866d17222e9c36c8bb8896b31946e884b5198911ce01084ed1b160ad443a81b708e616c22c2c451054635fc0db838d1aee1fac37d8f591951152e6698dc30a963782275cb8716d62c8459a821f0df613aa1ecc3d9279115d65d08c09176a152c5fb450597f61414a2145639b2e315c6d48b6b1962152e0a784b48737152c3944317862e0e6a228c45117c901b62b4806c8ac30a8c7ae44d9a372164426c419ba4ea3c440cd91c68abb0d241a28c88835b2ad461581ad1911155641c8aaf1a0a320c8768cfa85f319b417c45478e221c4c54c43958aea0e52176cea70cce3b720ffccb118ae34045f88daf03fe0bb2297d3b31119142e6938cd31b8636b42628af683eb51440fa83d2835b06b468545059986344c1a78c628a03483c94844fba5f647721e9c69d07a60772275c34927862292233c4eb21cd0ad615a91ef08ce1ec20cbc59909ce0bf439685210336) (ReplayFast.packedGroup 6 0x1843428027008605240d685c50266018c0348e2310a22174308819a80d329ec5f88aed17ed018e63285bd17fa0b242d74043976a333c59a8c1d1992028c3084027906e009ca849061068a018c03780430c9e0e9a021d50920c21bfc03493c90b5a010a037c69b0e0a4f2444d86430c9e218c0378669128e2ffa037cdb71e022baa034c6ff02dd018e41b80272a12418422581ab0dfe018c33393c880c715345834027a0c2009c03180cd0e16225444d886300d22e2c5d786111759018e65f8cbd17561bf40b74027965e167408840218026005412182b9004a132400e80190c5620dc023857927d200840138149035a17145f2858d10a235eca848d7702ba136c164901a804f004c00a824305720094264801d0032011c315857927d200846c0950920c20472010d0611952304c37f8d8106960f6200ec6712719005600c8013002a00842b180270986071425a801d0292386c0e2831f0266089c44c815c803b0c7c6448aa500f606dc08f820f003a3cba013c01500421574a84831f0026067400c8027096a15e465493e903ea46440314027802a004c9af844900420c7c8dc92750b22471c05b8ca9004e19f40d786c708d5009e010819d03ea2d7c2a58317043e40a47dd902d0a7a35ea00ac0130ce20f4c0ee869d002a09e413f8a230da212fc31a40198026148c00c80270b3225e41d04019803202cc05e80bf272a3964a3982fb214e008418f837d135a260c4ad855711e1009e00984df0a46009c4bc87d30d3e167c9f280c1063e0df429280b904f201bc36890b3285501be26f8723046e259c30d82d300de0fdc25d40278182009a051d3091c45009e00990b3004d01ee6448ccf166a30740db8898804f148c18f84df0026067400a80212a12157425a802703d60d0c654806300db4dec11d4027804212d42ae9509063e06740fa9191004e018e0e282271f563f5c700814f064622f46854027804232a200ac39d07a6077434e82af27d1004e00a802501560fd402385250026006401380b3017a4e544a4812903860ba41cc86f30de20592009c015004a02ac023807b0a4a1b3403680a30c42048c0d6871320c204ec16f837f039e004c031835f0cd617aa099c1f716d5048e00a80250156011c03d85250d9a418409d862105be01b40a980a319922a946628cb11976203c0af8829176a2124884857b298a018a036c015004a02ac023807b0a4a1b343108837004a011c29290610276188416f81cf0e16542444a8063180201b4099887280db418460083552a121bfc9f6806c80c7048c03184bc835f074c11d413b86d651f2091c50d06ba474c98940ab8c6200540238211004a01ec29285c9033a418405595090246028c37b870b112a20a430281eb027619a438b887282470094292906106fe048c00981af029219940e386fb03ee0574206936c82bb057463241f796fa299c5768b72838f199462b8b6b1b2e07e49b6814f10be37dca6a41af999e2cd460e8cb119762a949b6838f10bd048e0128525024606bca849061038d06be332866d0e1622540d781f703d629da0fbc829023e07ac2d441af83d62fb20d5cb6716de298c5768b7882470334332950920c225cc0f581330d1a176c2cb40cd954232dc656857f199502ae00a807b0eba174c0f5820d03da10d40fe407b802a00940d5807b05be0fd427385990e5a5314357852106da1b7203dc015015601ec09181ab008e32a40668025039e06bc0d68d7709ae2b3a0e7c02507ea176435394c510d61caa0d6cdcb1b7236945768aee819b198c3ba80cd0e4a0e6c2bc40ab802a00940d583f5035a139c2cc94d30a421cb478e819f015506b60918015008e15e439281ad0cc635c438981c7868a25ca0d6c04718261bfc6b88c9d0716136c64f41ab80f618c20cdcc6518ae057662e8aed151d05266df8af31b522bb46e841238182005208ec3450d2504465948b2d15fa1c44361407b802a009402381e70c42083c3ae80c10222048411d8579033a1c9490c8663023a2d7c03d8de31bca37146078c7719aa07e40a78f6a80f72d7c03d8c7118ea0b6c5d0407b96be0d7c221835f09da41e46c68be505b6087c6d4807b0df6223a08ec015004a18843ae80c1008e044409085790e4a198c90c811d054e169438b812318de318c38a8c54824716949e5411d802a011c3ae80c1022204842bc811d0e4a486433181230d1a20342ed8133868a394a091d5091ae225ca090c4e70b32534c39682870d62205c24c8f80823b0054023875d0182044434b86b71ae21bdc2bc92190b3a18da088c6730ba61c942bc84e70b321bd439682d3044207b40ae40c18a4a0092023c5290049005600a804720e603040e7802109da0bb43d88d291bba1be445e8dd70a460472060c0c1008e41cc00a8123022231dc66a8d29023a375c2e7814b029e07dc6e2411d8f62066c1704111802a174409080208183011c00a81111a52008406081ce8223011c00a8111039e00846c74111808e41cc00a80c1004213b4a3587b118ee33540888dd7117a173c37d814b029e36bca428dc48223011c00a80c100422e248dc819b03d6067415e87670bdd03062e886a7080238ec08e861a808f00540a4855d0266073c27682ed008e349c68e86f90222421406041118a4606b46804047838e05240998015039e0bb4276855d03fe185c1038837008e)) (q (ReplayFast.packedGroup 6 0x131459940bd83c607a487f82cf0582150c05e85030c16518a08ec5690ad62fa208ccb39078a2cda016c6f9078a00b2088c511248d033607d83c501990406389870f154103ee33581a0805b00b437086e3145e17a2066c6e10dc6031c2538802818319dc1dd92b8817f509c9bf86d0817b0b3c0f190ff0636072c0d4910b062102be33781be815315a40b3407b83be02a2037c1f3000501a6071929c80cb04e424e405b81b237ca025c6ef115d010e3818002804f50bc18840138bb2128406640038026000c011d1c9230a0b3c8c58373004e0c549c2802303a609f411a81e927d6185426e4027a3163d3c2cc8fa88007000c0098027009607a4021805b0c16165202dc2cf0c16259a025c013004e000c02193b1059e17441eb81ed0b29010e0018013059e009c87f83010e561cb4286878a8007004c1678027008625e400182e70a2a0c42001c04b03d6009c021869f0c4a005c022897927d253e400980690b321b24a0481e903c60b3c9f5805b0a6e022c0e290b30f4a1824001404380260b3c037804305ce072c1884043809607a40138013059e01ec1fa804328aa16649c382088087009c00991130096078c0f481eb00ca01bc02182cf27d6542402d9061011e022c05980bf27520b0c12e868301821f6407d82c680f7004c013804b03c607a40f5806500de14dc021d113059e4fac186859105620e8c83e81af02e6016c04580b3058607040218e550b8214a4057406f809607ac103404b8026009c0bb806f1c8650244bc869f0b3201a4312815b0dde174402292270096013c0298017038a19ec001406f804e0404100807b002605dc05e8d7900de139c2cc830327f501be032806e817b0404013806518025144100807b002605dc186927502ae0d3478880bc8203009c03d86210a6e004c167802703da13fca6c807b0ba216540bb93af2502139c3b78405024901ee00982cf07ae081a037d509106e0f1c8308c01111e215c1f182c727be142a034d389287901962ec86a72175009e013804783a200aea2094270e55009e00982cf004e00ac17383110396259c03281d7009e17cc0f7402b8e0e009c00982cf009e0b9c1888511285e17cc913402780260b3c088802703d607a40f1804700d24fa403784670056515421e811c805714dc037935f06f2390c2bc8f49097e01ec01583b1020211b203dc06f0042016c2868fe70d8e1ca2037c2ff1cb2210c02d40698e0e009a02dc0330232150a023c02703d6048a013c01300b60de49a88e43222604441678047040200c40ab8069069a048c03d802109ce54248308121180a0b1c013806e8243542483083c70242147c4b94121826611c203dc83700260de4721911302563964338869d080e1edc03d87290b860a242bd813b058e124c0a99061078e53c40908bf682770f1c9d38555128629b472d8bbe824714a431a404780b60444023862b0a6d011e02d86790492016c8dc869d0026444c1e38111024654244ef89d3008d04ce40a897282432ed45f884c514f5016e02d8630823b166403494d306f628240ab91dc80b7004c88982cf023a04cc1ca81210026444c0e29451057a0444830812301224ebc1f1805a82470b3c091413380260b3c08e9113078e04442318d7117c21ed4090812580260b3c4f381238852046421b411da9b2028a088c11103d6149431a4119823204e40ad837b0629044626f8013059e259c30e81d7022207bc018802103b204aa088c013059e17cc4b340bd906e0af40b8829b017a178a066c5d9019a1bd205ec5ef0bbe02f2080c68304aa026c27740fba67a142a066d4c50a9e23d2060c7d912e501a69488314808f279c14b89728047176436983b28027004c168806909ce16647a58023067a055416891c9063e392ca278521076e1502011c01300d216647a584e70046011c115822f05a2472418f944f03d6069c29083b7051a4fec010406980260b440348101022101a60668013004608ac117804701824fa40f481eb01f61894034853681f7141c20e40c18026033416881a7004608a41158047239203040e281eb03d209441268253058218c403493fb06ba1c942bc8537098210ac07d40cd8046004ca2782d103d608bc18f90d106ca530c0ac90770e563c7423340a38ba607f2011c01305a247240518101067a0c7ca27804f004604240c484e10721028e00982d101460c7c86883650e663d2a051c2d12392513c02781d3058217d437a83910ba613a2023c0a300264724023852305a20c7c0e581eb289e078c0f482c1031204a426c92d508cd028e0668013008e148c2c882d10ada139c29486f5014617440c740cd8026011c16880cd0223008c16640cd80260b448e480470a4646e471b86f50662028a060c2d121a20ca400440bd981a2f2460780ab8e1e16c2013c337267a3c8c69387eb004d028e18f864480f71a7436883690c6901be5c385dd16862e0c1a48667037d01a616891c903d2049419340638afa4f7a021c2c308d5009ea218387036e2ff2010d0b72511006643987cf296100561a087d48027004c9af801509ce166442189790e5a0064012826306da18ac456823f23b90066009801529a61a942cc872d10860c7c1be8661033e4da40cb401580260054a0480190c4a14da00ac013002a51cc00a80250032004c12180470c560ae42648837003a54240d780212626) (q (ReplayFast.packedGroup 6 0xf480683b50166035c73880f101de40047e5826704c2404c7ff82850caa431c0b685711e7652ec0e9864a81af00bc807847d01ee400407a80d681ef00c4076881f0e9e1ee4145888a81af00bc807847d0062034492180d681e7058c7db40d780ce00c406b403d805e403c23e803101da207c40e874f102200f480080eb01ea03c477b8e7101af07fc3dd403d805e403c132826704c2401c8098fff007a044c804403d886214e429e803d1f6d018eab0806307950006017900f202211f406b8ef701ce03a40768e711f9600bc807803101a207fc00040ed806200bc80780d1095d000602b881f10361d3c002800100e9035e017900f202211f401880d10106145c7c18059031a425a04ace71006a015c8008083005e403c23e803101a202e402d84af047a090440d8fff044a003c9a88fb70666401a03bcf3b02124032018c031005e02ec03b860d22d20762040c83f105d01de394851300630fec017900f079a402c1fe9469201100be06880f901da03dc07990011dee3f2c7388083006a015c017901300ee025403a83fb02221b14040900b11ee00c42fc82c50eb218e47ff81af04c240342409188810300bc80980f31ce203b477b8077012a1b1401a80d100ea03dc7e5811107f602ec05c80b30a26183421790110a2e4bec3588633073e0ee47c1900d0c76120c04084331e76204c8a482f4812b00bc80980f301ee3f2c0768ef701f2400406880bb01721d2c3a6874f0fea1d6404a83fb022205b479d81ab2022035c362860d085e4bec358839f201a18ec241843281af39c402b803511ee04e402880d71ffe17e40fa85f4835739c401a851311ee014404c823d048217e42fa8ffe8303044c805410982c63edc08489e282631ddc7ff40fd8bca005a04ac02f202603dc7e5811101fa04c48068095040104c60768ef701ee3f2c0179013022205b479d80fd081e02cc1da92fb0a1e4a340858540812b03dc7e580d101f240040768ef701e639c40b68f3b0e96015c05b809504ca09848038fff02c63edc08493608223060c0c090110e4e401a07ed00b0e961dc403b802f202603cc738805701da3bdc07c90010222120409c900d0a2a3e0c3bc81311f6e03f473441118e961ffc3a780d71ffe0fac9258659073e4024806844d050901de017901301e639c402b80ed1dee00d404180f71f9603e480080b70166117c0a181d71e76041c28b85150a22402c09c9011030606ac03b874b0e9e1ffc41980d724960fac8038fff20120e7c08881e100a200ca0d5c0f31ce203dc7e5845f02863cec28b810711ee05f60288509025101de02b80d1016601dc36284250a8206a41cf82910e7100be0798e7101da3bdc01a80f701a200bc0d59011040e23dc0be807503e7145422f417d840e402c24481ab202203e4800826701e639c402b80ed1dee020c07b8fcb01a21d2c0f9884f02fa3eda103c1ab0403144c80841ab81da3bdc07b8fcb03de03dc7e5818301da3bdc04180f31ce2122c07c900104ce00bc02b89fd0e9e1a148aa81ab11ee0804059804f0a2e3e0c2878955216e03f40da8032840303cc07b81ff8a2e117a0d5ce710f76117c28b81ab201507ce3a687590e9603e4800826701e639c402b80ed1dee00d404180f71f9603440f98833109e401c0bf8f8303ef043c04c824126c63ffa0f9c0ed1dee03dc7e580b309121214805900d076a1f74260816d25f63cec28c860928421502018c0350bf207cc01881f5847a0262092c5151f0500be0928685083603b477b80f71f9602cc2fc805303e600bc1e886330c6a05b479d84c70a4e253a0f9c4d103df05b479d412581f2400413380f301da3bdc04180f71f9602cc1d685130a2e143c8088f8308be122c4aa80fd216e04920ecce71201e0f34201927b2011075e7e58e7108be050c8928f3a83a306dc56841cf8e52495439540c1800619dca628ad90d4e0c2ca60872b018238ac0b983ec83970b3c18c82a9203d017e14c805e8393189c01241c788220a942cc8132829b25ec0e4411d9ae2157c08e91f10c79047630390611ae21f1408e81c70d560a6438d871f0a8a19d40a6824727be53749da806f1151071e23a8d708337066c442406184861a7403041bf8a5a00920d7c44d099a14c41ee41ad810e49620d5d24b07e241442ff90088353000c0128ce516a206a464c82d1002e27340638ac50a56149c6ad8d450ace1bec0f581fd17b2174c2cd9014835306a461d8017035607ac5ec41a983522b120d5c02519ca2d4414a83411466069c6b441a98a56356c0d9801716a2009418c8ce5038a07ac5ec82bd22d5069e30f801681830c642ec90ff045a0304027843e83430a8403a41158dea42dc08a84f280f3036c03c419d80ba02242409158833706cc0d88d1282e314540b8872c832f0d1c835418f8a3242fa0bbc66b0a5d05ce05c80b706f905c60cf84f481af035c6f6416f88f245420b3d32d04f202dc161416584ae0af20abc3a90e560d6c39440c9893e03240ab415f8036126a0aec56b14b5046608c8b3c82b71be437d8b6482af03d41614155941a3d320a9c0b7254505265a680c396a22cdc0618b0082774ee40a083ff1f2d04e680584872021019687f804f03ce019421b41338f1a1ca2095ce271f66389c7748f2880cb1bbc2ea82d900ca00ca092c0530065048e3369391263104865b48b711682) (ReplayFast.packedGroup 6 0x24490d8fb71ffe11b4191896080b745a473890011dee016c3ad8813103e222c3f1823d0482404c7ff81d30eee0a0411a900d0c76558202dd0011ce2020c8aa805b1e761f1c805851700ae3e0c0348185202606d403e4069831a080202dc13f1f061f1c28b900a809311fc23e901308724042002c00522d239c2017d1e71ded00160d2806708be145c0178067034a07cc09c80052022060c0a18f3b08be041c06d80570a2250bc0798ef701160124272808b201642dc3de922704aa13dc7ff9001201223dc0068dec8063149c001402f80ce06940f98139000a40440c181431e76117c08380db00ae000404681991c9614ec0178ef7010606cc7a793630a723ffc9f1858104da2104809882123f2403c1e684ae805f02349818009060e0a9411c400da2aa492a002c14301d9000605b8001000a016c77b80e700d6016c77b80e71ce203ac800800d202200147e5802f201e00c406880691ffe0944042406980ae060c2d1847d010e09843f28ded00d21e6c3a781bb054601e2042c05b1dee039c738805701d640040069011000a3f2c0c1802f201e168c23e80010de21bcc06880b903be08cc19a832f1f6e401c0428381225901ae16781d680b701ac79d80051f9602cc05b816300b501ae002806382da3f2a002c0bb016e02e41de80f51dee40040748f3b000a01ac01ac1691f6d0016002875b016e02e405d83bd1dee03bc738803501a20262002c0e91e7602dc05c80bb077a3bdc0778e71001a404401891550e9e1eec09f8f830a2e402c002865900c503a61728000816702cc7db80e91dee05a479d804f000202cc7db80e91dee05a479d800d0b721bc42ca40e9800202cc7db80e91f960584076c2e51e7502ce0a980008137145c7c1406380c6403204ac83f0b0101de0218a6680d7000437886f3017208f4120806a801b00bc807800d2012025403b8e71273a1d2c3ff87c70135025604a807780ee026e289900a80ef0034804802f201e1f1c400881100ed025628a800d201200bc8078e710a26402c3e388010eb202ec05b80b908be0ef40768ef6801b00bc807800d08fe11ec0c0901280d70cd47ff400d800200bc80780b7012a144c28a900b1f0602cc0068e711b2a430404d400d8166402c01880d101e203bc8008fcb02fe0034133806a816728dc0008e71027e3cec085817c81371de49918fb6812b401c05980bb0172026c7e584192002099404a8ef701de39c402b8083000200c406885130a2a402c7c1818b001a1dac09f88091e7619640ea810b09e6403204dc09b01cb28dc738409b805e02048074095805e403c07380e91ce23f2c040c51301ca402a03bc0e71dee03bc7e5816d1e7602dc03b81630a72016e0048fb6800345a40408ef700b6402c00080311ce2026c07b8095201103de7e5802f201e03b43ad91550f8d03b605980bb0172106480085b5111608f41208fff038a53449a8409b9ce200bc072900e80ef02dc0b687c900ed0206000805b01ce03a40f9808101364022072c51501af0f9c7c1409b8062025620f85f9002d02060738e71201600c4068803900ea1d2c017900f0ffe1f1a035c7272025016e289800181760004002900b007b1054287816a800b4044002900d016e02e405d802f201e168c7e583bd1dee03bc73880f5200211f401e823d04823ffc3bb8a29202618ec13386b51d3a4884411403d816e02e405d802f201e168c7e583bd1dee03bc738847d00620344445875b0ebe455441284b10d661f1c1f890090bf601aa002c02f201e168c7e580f5200202dc05c80bb077a3bdc0778e7108fa00c41d28005111654d43ad4005805e403c01880d1017208f41208fff145218ec21988130fea1d3c40d87b9053212c2000c02f201e404423e80310002402c01e8ef7000a3f2c07780f51ce2400401a8063201a025402d828b053d018e0778e7101ea4004031802f201e11f401880d1095e20743ac888b047a0904098400581060174017900f08fa00c4068800500c600bc807847d0062020473880f12002099413090071ffe03b440f915501361964806409b83a60b7419980f2810300bc807847d006203447af8067034a00c4017900f016645543a787bb08be050c79d81070a2209dc1cf854080c7404c031900101ea3f2c02e8031005e403c04d80d71cee020440d40d7805e403c23e803101a21a3c7af803122aa385204dcfcb010600bc807847d00620344002c005240d018e041805d005e403c23e803101a2099c35a80e500d2207440d8fcb0eb2213c007822501de06348038fb71ce23e0c01a81f6807b0004805805d202200c4017900f01d603a48008fcb007a403404480632026099c35a806880c740341d280e91f9603ac80080e71ce20174017900f202200c4342806301364022031c03902de207c40e82230ff6204413080628137403404480e91f96060c075900101ce39c402e802f201e00c405d80b901363ffc1308e9500d217ec35986b1248a107c00b409b809a09442fe403d805e403c23e803101a212bc0748fcb00ba00bc807847d0062207c40d9155007a37c4002403d81d6400405d826704c2404c7ff8655007a20ec223403d81d640041308fff04ce026c8094001a022000401e900d076a035c77b80eb2002099c13090131ffe0a1404dc09b0eed035e808802f201e11f406b875f104a03b206bd0110002)))) (q (q (ReplayFast.packedGroup 6 0x3cec1fd801b8a2a196403c8f82801700bc7e5800b00aa3bda005c00b08b60262005c02f1f96002c80480071e7600140008049201e007c0658477092e40440c185a302c21a0404f8fb71ce2006c9ce806b02b1007e024900f005e3f2c0059009000e3cec00f85130a2a402c7c1847b07fa492c03cd0c30625007e0178fcb0092403c0059009000a0004808847d0306168c340809f1ce2007c9ce844500d71d2c29c8094809300bc7e5800100d6103c0249234805f01f477b802f091a114c03c402fa01e002c804800501021d2c9ce802f1ce1020600590090ffe1dc43e3900b0a260044808402f805e01f60059009000e3cec03e80812016428c80780d90f8e11ec1fe816922aa3edc40f813d0269020603e800106c101f60498083000e3cec00280011ce2034c0b48fb7010212541da85130a2e15248088f8304be03fc0c69127091601f480940819ce2002c80480071e76001480588f703421d2c3ff8771249602b409c82f5024901fe8ec9000801f0b8c3bd88092495002e007800b1ded016e3fb807480771174267857307b900460038f3b000a145c4328f82801f000422b92c48017107c0038f3b000a002c02d85130a2e40447c1818d05ea43043a887bb01c9002e005900f091a113403584d31f95002e00580811ce1002e0038f3b00aa3f2c01a900b00fe036400280071e7600ec03a8755104a11ec3a587ff07d600440428f8303321454808851100ba020c04880011c96021c24c80cf0016097c0079006810f402c00280071e7600ec06c80750e9601740419013010e401c139800e810f491c2f88016810b00146ca90c108f602440038f3b00020f9c9de82e31f96401c8088151071209e480991d1200102060008a0080ff128c51b83cc80b7144c808807f07f64bec02d8f9f1c2e176408a405b87f61254000844d08ae403c77b80d908fa018c7c18a0100b5018e04180071e76001400080ff031a449c12f854900c501fe28983fb000e3cec7db807f08ae05a477b407f875e42542dc805307bd01e621284d280d7123400080791ce2109c267806b0d023bda03cc0792016001c79d806700fe1d2c3ff816d1dee3c3c3d38553201223dc09c924a80ff036c0038f3b006e019c002807511ee0ebc7524079800e3cec0b08fb680d701542df8fca80ab001c0f74051a73a46740b74049a3721b14306807e800f00340034039a026099c8004007807210940034039a01e000401c8085009240247e580e3000e0fec002939d0eaa209404090110b460c3a024c0070812402c2108e7100a23f2c0248129020e035a01cd00f000e00e420f9008807300e48da8e70807300140008038800f001400080552012520473880871f96001c8078039a73a1d2c3ff87710f8e402c28b8f830ef204bc7db4007800e021c7e5805520120004a408e71007201ac80580790e961ffc925865908ee403450184ce80f3001403c406b891e0b9401e4007810e3f2c000948100aa402400388f700d6403c36586cf246a4324392408780025204043805520120124059800711ee01ac807862306364a0a059c005004a0792043c0490a6d01ae02a90090002001c47b846f201d015602a804900a204a202ac04902be17c4a1040498092403c27880010a1240240358055010b46bc7384055800e001401c939d0e9a1fe402a8415201501ae024900f0a12402400384f1000a0004a408e7100724e743a687f901fa0f3a003c00107fa100c80580071ce101260008049084a13349af84ce809315dc27880050f661424738900900720124035900b11ee01543fe875500f31eec03a8ef701ba0964800406b881e123c8598f4c809340243d98e7100023f2c06d806b009223dc24793d480d7036c01c800500ea1d2c3a687710ff201541e4900b0022145c4518f82809300e400283fb081e01d4805874d0ff20152006c52b00050016006900f084a00147e5800d201e16fc043400d809200348f38e70801b00340028fcb000201ac2dd81c280d701240028fcb032a064c0358f83038a04fc1cb92851e7501ae02491e7000a3f2c0c98f83009239c409f8f3b04d241f489f400d80f21684035900b08f6012425180051f96021473883cd01be02cc8f2804d095e4024006881e816748c402440858d0242843ce40798092479c0028fcb0002070c0c98f83009239c409f8f3b04d2428489f406b8092479c02484a3000a3f2c0008e7100d601e479d8269227e1a0c042809988b21c92043c0250389021689f826923d2457c864407980f239c2035c049000a3f2c0358f3b00f304fc04d406b820609a2034c0010385016e28b83cc80930124804841f0002012480484231ce200147e585f905ee3cec09f8f83032600940e04049800201241fd84030a7e39c2024cef70782128c0028fcb22d2016c024920b00d101260028fcb009239c402b80d90106482c803806b047a4a543af8759104a45442d091bd02f64624126826a80d700147e5920b200e0124738805701b2020c000900500d6207440d8825102201e404282bf04be09d413d884f001e3ffc809818b030e40443208f831f6e3cb48064085837a012406c808306ee02148098273109e003c0c5818720223e0c7db858b1e9d02162dd83da80f300147e5920b200e39c402b8083000246f40bd876b04e6497c809406ba2a212c42d086b3060901a6803808d011e) (q (ReplayFast.packedGroup 6 0x2b4467c8d9b16c634f40388e830546367c314801f11fe3a6c36281db005f014c1679248803f145c287804b2879006e62680119c36512c000800f8e1a000a003c00f0006313470d944b000d003e4f983628017000c00581bf19f1002e001800f1b3e2d8c14a800b189a08f431486231b36512c46e9064801f003c5b187111b22002c62694d30e1e367434286a704b6366a007c29d0cda1acc005834706fe08f408e8b63057a003c847896b0245003e62686f91b32187ca258e1b1c0d002e0058d9f001e32ac1b9872b15a21a14192400b801e32ac0058e311b39003e005834713da27c408e8713001e367c336829d0022368437b93c9018a53b417c92f90dfa23a41a8847f28fe52d2008c00f1b3e0a743368713068e0dfc11e811d06320af47068ee2801f1c4c0018347023a18a43118d991b361714057400b8006002c0078b630c52188c6cc85e11b35002e007811d1b3e00440058da080230a7410f86690e1e0d1c37b907e801f000c0078d9f0cd21c3c1a3837f023a0044568400f995619a4387834706fe047400d8b63052a2b440e281b1001e0c2200dc11d1b424f241b987d30dfa366a008c1c5036223a4007c7eb10e60c64700400b9b3e0a7410f83210c760dfc11e82bd0395001e18e8000800b46345fc866d1ba500060008415003d00068b48e71003e003c7e5800b201a02240038f3b000a000400d90090066404424180110806403c28b848f0b7e3e0c26a80ff031a00bc367912701ba4002008c0332022006c80480071e7645a4738801f001e3f2c0028001002243043a8939d286a403c06e848f0b7e400436784d48067144c00f401b800e3cec8b48e7100ae007c0078fcb0016403404480050002044c80984850036403c06f85130a2e40447c1801101fe06343b9914924263c9c0d6875904be099c8038fff20020e4c15d823d049e222c77b401b803e026c000801f08c23bdc247800b201a044c80984850066006c8084033a2d239c406980071e76018c01a401f803e402c0078fcb001640340038f3b000a00e48078033215239c41e6803701be016a019c5a122d200e4807800b201a402c2408e71079a00ca01cc00f1f9616fc0078fcb003e064c0344033800e3cec002803701be490c03a401f801640348058f83006619641fd801f000214fa019c0071e7603fc005900d074a120400280011002201440890c108660b8c3bc93bd0c7640447db9007011a0e241ea8205066601b200fcf832016002c80680071e76001473880370066007c32c40338066001c79d8e71006e3e0c07f800b201a402c1d2848100ba003c7e58089000a0fec1e681172026006c808818d05c648dc3b9877b039a2044404843307e618ec1ea8691224e037406990011dee093c8d1401b801e3f2c000801b277e427a019c0071e7639c47c1800b201a402c2408005201223dc01f924b003f201440490c10eaa029417a401b8b6e50aa007c0551dee007c00780570259003e00d800f201e038c005900d0906060c04480071e7601248ac918922ba05847db8041001e00e4804900f01c6002c806801b0906060c04480071e7600141d680331f0603fc89340338002015477b80392012013404e823d0116043c7a792a900660cec1908333039a46047ff404980aa3bdc01c9009009a007c04580491f06014402080672026099c02c90008083007c00780551dee402c0358041079901ae005900d074a45540078277201d019e1d692170c26147427e4051801e015477b80392012013400d900f0b46038c0c1800b201a00140008799103e06ec8558293013a0954800404984be003c00d900f0b46038c0c180050002012480080510d66019c8a48799224606ea033c00706263cea02cc0551dee00e4804804d04da3ffc08180a080a3001c79d800f0036403c2d180e30016403424180508093001c79d801b001e403c2d180e300164034241804900a312cc40f9149062501260038f3b01fe006c007900f0b46038c0c18005052606ec3cc914905c500e600f800f00aa3bdc00d900f0b46002c806800500a204b200fc01b001e403c2d1800b201a001400f900b0072402402884171ce100e600f840b2015007e1fd800b201a0e9400d800f201e168c0718483095e207c8aa8276801f006c0c1800b201a001c79d8005003e402401f800f00720fec213840f1ce2402c06d80750e9e067201cc0071e7600e40b68ef68073007c01c900b00921cdc47b4039801e002c806801b0906060c044851700223e0c8608059007202c2024c00f0036060c005900d00d654d40ce403981b604b2007c0a7000e3cec00f9009007e002c8068005001e3e0c01c8e710a2e402c47b805a8073003c7c1807f000209941308267200e3ffc809808f23f1003e00f9009000e3cec00d8313007239c402a8ef70082001c79d80ff00164034241800507f6104c007900a807343043a891490f32029c12f80071e76007c804803f0036060c002800100ce01d403988f707f6123c01784d50b4206ec1bf828f23324002017c6cf0d8a00e200fc0071e7605b43d38ef680374044289801f0036012402a802f0799012600d9011003e144c0038f3b00f2012447b4079a022124400f85b3000211a200dc01b202101ae06a80db025a3bda024c16d005f010477b401b8a26402c005900d000e006c79d401f8a26402c005900d000e) (ReplayFast.packedGroup 6 0x71434e84e30fce0714278811d023620e440a802c803b13c400f800b8036128c00180410c5e18a4005802f007600741ee8353268e4fa403d82ee80771b1c3958279039d007e001801b0946076c026401b80a2000c362872909221cac31486230c5e010400f801b001605cc01d93e900620d4a00fc2cf0a1a145424e401b8006014485180410d8a1ca439581a322c616cc31185130d9e013470d851500b6006c2a89507003e07ec001804129ed007e72680711cca3a0c7248e9303ae007c0bf826701c21224a8981750e7d006e00190a300821b14394872b0346458c2d986230a261b3c314804d006600c402e801b078a2aa40e881fa8037006c574405d86de000410a8e9080b7000c02886c50e5216cc2bd8629009a016c5448a870062047454185990b4e0f146018a8480b7000c36287290a2a188c70d90a300821cac0d191630b66144c314804d00b6541c1e2852716263144038801e80b7309462f81b903f50146001862f009a014402d851300ba04da02dc051000618bc026927f00b60b3c09b803d00bb25940ed405b800649fc028862f009a016c168803d008a076a02dc003008218bc31187290d8e386c396817305fa25ec0cf853f206e3e640008e971fda08540a0803280170b4402983b100150146001862f0c520bdc09b40498a3616641ac400d8092003400840498006016c02e810100a22a8c55086650ad2017c3ab80030df6012202fc05f00050176001805d00bf06fc3f3405d952a000c02e8a9d0c5a010c208854720ba01445518569152e1bec3ab866d03d629aa02ec00300be189c54f8a9500ba014455186f90ad205da02fc051154619ac37c856900862a543ab805d8822151a028ca9500ba1f9c0018623153e014455085cb020215a43148a9d0df2199c057888d14d6215431793e9008615dc4a28a9680bb010400140518d3a0774394834d0af6014454887e7036e0bcc1c3405b8a5a010a024c527152d00661a08018804b2a1c47086290c5a187c5728ae100661c040fc8025155a0a8c10b87a90f9a2174509936d00222b8c16880a28087000c02180490351010e0018025008618045374043954e00cc151834700b62a4c0218a7f1466069c56040438d66010c56188d5059e069c051863280b7016c0118a7e80b71acc11e82bd154e010c561805b0abe20f400b405b80b61a140d382eb0cda00cc15180c7158207e43958e1b069a381c0cb405b85d60d1c01982a300862b0c06380170c3e19cc5608e1b0e4a07e42af8e070245010e00b804303d629ba021c00300ba016c0218025154d017637d85271571016e00685691579010e1a3800d157a0dfc33480c703ca3cc2019c00300c2011c0128a5500be010c0ae8a5b006614ac52f403380b629841e2805d1436298c421869d14ba1ca426d857b00650186317805f80b629840048003001a297c021815d14b6017429680cd008d010e021852714cd01761a2834914a601bc52a405b94b21dbc52c807700ba18b402d806114be011c30f8a5b0df6047402f86b30eae071c3888a5c80b70d2402d405f8cda017a030c0770c52002202fc1eb149d017622a8a5880b706fc52a4009801a2dec0218b8900b62d040db8a65038a00242938b69023e1c3479740098012010c2938b8880132d7402e867f21e62da402d8b4114ca00345bd81b706922dc4090880f065a20c400487f30daa235a02ecb6900ba06a40068b7b00b62d040e281b7170205141e282e71fd10176021852d1711016e02181bf17110166316802480af01942e88436806b2594319833f099607ec01a81da80ab50cc06040519cb20182026c62f0091012e04b8a10809318a400b4047804a2cdc00b81eb1602011c0d4804b11d2030c02487eb0d0a1efc511821d10f1012e0128b370362295a024c003034e0522023c0170c52000a01cc11d01f6001a01ac5bf02a90046001852d006a00e43148010807300e46618b2b19220a8c54d807104361eb43f783088073009464040378e1a3a0a008ccbd165600940018047002200e401b4047804a32045958c9106322a6c0e281b100e20114732403fa2d23a42008c043198a00fc5958043198a188c00840418c5e009201cc61f197a32041a480030a4e320466182a30cd604749da80391986001c6f483c5007f14b464840398cd61be437085c7211e15646604037998632041518c150cd61be465f8a9b00be149c5d5811d19421f1465981b10e220d246ec403580863312008cc15197e171401a88531dfe17b465083c52166004201ac1f90f5608640388a9a80670b5c401401b83f20002005c3e12079001e0058b6300062fa400882cf0632078c0df8cf9000e006c12b82b70c4618bc29f82ad0d9e366c05f8d3d15a20c440388517003f23fc74d401b9b3e002c5f4801100060c640f58d99059e2d8c08e8349054619ac79187ab0fd6085c8d387e88023313400880030392007c6cf80030c46006a00fc00b17d2007c0f58d98803f2d8c67c82a3189a002c5f4811d0df219ac2568cab003e0d34395868525ea4bcc35d8d9d043a3d6a00fc00b17d2047467c8c4d16c60a8c33586f9095a32ac00d830b01563672003ccf9000e000c3118d9f16c60a8c001800706322b445b180030c4e34f40228104800f001c00d8003008e0c640004007800e006c00181f10632000c00f862d0c5e233200fc00322d2))) (q (ReplayFast.packedGroup 5 0x189c00b80710046308c000800d1a1a264c8b48e4905e23a3c2938007078a3a4402088df00a64d1c0b98797024e09c2011c0030392008645a8156802b005430f8002802b004c00880050006386c007401380b2000a007cb3b1846343c0fc870d00010016005837f001e532c00780050023000c18c861f059e079c2f9802b004d001600a800306fe00140b8800f0022002c8b4870d03d6009400980371f1a05047ed401586fe0712007c0030e1a000c293800322d20044007843b0c4e005c038837f00160054167802f005a3a440ed80290ea60a8c74140158006003c3139169002210ec00b8071000a0dfc0058171002a00dc06482bd02ce059427181e303d21cac0a382e5096d005600380030c4e005c1bf800b0546004c6e4802900aa07a47488dd324124f1c4c78db2801f000c00588cc800b000c0058005001e0b448e4944f055618cc29980150dde013c913831b03124b5401040158006002c16891c9289e0aac31985330029004e151829517f500161688003000a187c1188012802b013c2ca4005800a000c293800708760dfc00780030046149c168800b001a513c3138017008200d41e28838800b00441bf800b000607ac15e80050e760d3401c80490692005201cc37f038a1c3c6e98765054637fa00ac4f1023a1bec1bf908f003e47ba008c031000e00cc01d801516ee0dfc005800900061c3430f8627001a2dd402383c50082004438983410071010600186270c3e1c3400582d1289e01140168035067e3a440d2813a807700545bb837f001600240018319059e008c008861f0e260d043138b75008e1be4335803907860714a7b872b069a47bc1c3865301521fbc3e28743057a2c14351906e802b240400580030bf6005458b831900ae233200ac015002200cc2fd837f000653dc1a4803b16da01041a683870fd620a440780498a4e001a020d33f05a2002c396872b0672160c97a804a807717ec00581c716a9005617585fb06fe000c190817100762db4a7b8015029614b42cc84fb131d00ee1bf94f70075007e0cd8299003d00ee0a78014805b4fac16f860d031e1ca200fc01f14da06dc539401f83620d5a005c00b00060c6402091ca803b0d3c05a401b83a22aa200cce4704421cb2005c0030c5e0114005400d82e21404a27400b80060034293800a801b0034168801f102e00f2006c01b0946000c02681db003a000c31486230c5e010433d851325f6205c28b83f90a1e14ac293943d0e520c6c024811d038a1a74a8484e3114e00cc006824515522b5400c8a82803b006c25180030c52188c317804d008213c400e89d90a26205c28b83f9007a14ac394831b05a2) (q (ReplayFast.packedGroup 4 0x2430f8627002e01c47248021000217ec002800b0026004474b84a9094a12ac1378e8f02e605340cd8e648027000c00786270c3e005c0e4800500160b44a2781b300690046007800305be001c0e49169001a189c005820b02aa135417e84e3017214341728f1d039d0026001800f0c3e189c00b800703920034002800b001200cc2548031023a056c00a8011165a2cf41a0801d1631004600580090022004a00ac0330006187c31380170392002c168944f008200d40dc8118802712a45938b23126a21244ee4011801600243358178801f000c00588cd000e004c00680030c5a002c0e2800f0de20b4c16a82d1008a07ac2fb85f903da0b9439284e300860044220810d06ea00540ed844f077d00560058513102e04ca008c0130016000c003862d001e011400681eb038a0b9427182d505a200641f48fef056604aa007c1eb000e17cc37a81fd0a1a4724a70872c800f00440018319059e002c0df88cd0c4e005c8b48031005e0b7c01e81db07d205543a9844103f60dbc05e801f29ed00160058003000a005400781bf0632344c4c98d0d155a2cec4668627002e01c40038023057a2efc96791691d05008e16790ff0596080a003c319000e00bc1e2803e801f000c0df80030046386c002800e8047000c38680050006072459d843b002a) (ReplayFast.packedGroup 2 0x30a56000c38680310012001c001800f0392008400091690c3e189c00b800b038a001473282151fb61d4c7fb88df02350016018800d0006003c30f8627002e0724002800b033620e40c8801a801b000c29380070006003c8b481c9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38753 : (runProg 6 (evenMask 217) (s38753,get4 s38753 0) p38753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7578 u28 28),(R u1 Z4 1)⟩,⟨Z940,Z4584,Z940,Z940⟩,⟨Z1825,Z5299,Z1825,Z1825⟩,⟨Z2633,(R Z6309 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z194,Z3828,Z194,Z194⟩,⟨(R u71 Z1171 71),(R (R Z4802 u38 38) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z5514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6826,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4164 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5061 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2166 108),Z5615,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3033 57),(R Z6994 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4414,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5180 u84 84),Z1614,Z1614⟩,⟨(R Z2423 u43 43),(R Z5739 u38 38),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3439,Z7199,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,Z7636,(R u65 Z25 65)⟩,⟨Z1044,Z4663,Z1044,Z1044⟩,⟨(R u108 Z1859 108),Z5433,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2695 116),(R Z6721 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1199,(R Z4822 u76 76),Z1199,Z1199⟩,⟨Z2024,(R Z5535 u38 38),Z2024,Z2024⟩,⟨Z2858,Z6856,Z2858,Z2858⟩⟩,⟨⟨(R u14 Z458 14),Z4228,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1447,(R Z5100 u84 84),Z1447,Z1447⟩,⟨(R (R u107 Z2241 107) u123 123),Z5644,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7058 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4456,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5220,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5772,Z2454,Z2454⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7711,(R u65 Z62 65)⟩,⟨Z1079,Z4704,Z1079,Z1079⟩,⟨Z1905,(R Z5458 u38 38),Z1905,Z1905⟩,⟨Z2735,Z6745,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z3947,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R Z4844 u76 76),Z1232,Z1232⟩,⟨Z2069,Z5568,Z2069,Z2069⟩,⟨(R u116 Z2905 116),(R Z6891 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z551,Z4340,Z551,Z551⟩,⟨(R u62 Z1504 62),(R Z5124 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2316,Z5667,Z2316,Z2316⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4494,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z5832,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3531,(R Z7343 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,Z7773,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4762 u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,Z5490,Z1963,Z1963⟩,⟨(R Z2771 u125 125),Z6780,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4024 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z4884 u76 76),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2115 121),Z5593,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),(R Z6922 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4380 u38 38),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1579 u63 63),(R Z5149 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2351 62),Z5694,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7152,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),(R Z4542 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R Z5264 u38 38),Z1761,Z1761⟩,⟨(R u121 Z2551 121),Z5864,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7438,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7589 u28 28),(R u1 Z12 1)⟩,⟨Z958,Z4636,Z958,Z958⟩,⟨(R u108 Z1846 108),Z5305,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2642 116),(R Z6411 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z4807 u76 76),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5069 u84 84),Z1379,Z1379⟩,⟨(R u108 Z2177 108),Z5629,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7017,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1630 u64 64),(R Z5190 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u107 Z2428 107),(R Z5745 u38 38),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3447,Z7222,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7646 u28 28),(R u65 Z29 65)⟩,⟨Z1051,Z4675,Z1051,Z1051⟩,⟨(R u116 Z1863 116),Z5440,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2703 116),Z6728,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,(R Z4828 u76 76),Z1205,Z1205⟩,⟨Z2047,(R Z5540 u38 38),Z2047,Z2047⟩,⟨(R u127 Z2865 127),Z6862,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4240,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1471,(R Z5107 u84 84),Z1471,Z1471⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5650,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7063,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z761 14),Z4462,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u1 Z1675 1),Z5227,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5781,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3508,Z7295,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7736 u28 28),(R u65 Z66 65)⟩,⟨(R Z1101 u18 18),Z4716,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1921,(R Z5462 u38 38),Z1921,Z1921⟩,⟨Z2744,(R Z6754 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),(R Z3984 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R Z4852 u38 38) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2075,Z5575,Z2075,Z2075⟩,⟨Z2914,Z6895,Z2914,Z2914⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4348,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5131 u84 84),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2322,Z5680,Z2322,Z2322⟩,⟨Z3341,Z7120,Z3341,Z3341⟩⟩,⟨⟨(R Z809 u76 76),Z4502,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1734 u38 38),Z5245,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2515 57),Z5840,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3548,Z7378,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z155,Z3803,Z155,Z155⟩,⟨(R u7 Z1141 7),(R Z4769 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z5495,Z1969,Z1969⟩,⟨(R u62 Z2781 62),Z6785,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4034 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4889 u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5598 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2946 57),Z6927,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4394,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u127 Z1586 127),(R Z5154 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5699,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4558,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1771,Z5270,Z1771,Z1771⟩,⟨(R Z2581 u52 52),Z5959,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,(R Z7445 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z4644,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1850 116),Z5419,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2649 116),Z6497,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1189,(R Z4813 u76 76),Z1189,Z1189⟩,⟨(R u71 Z2012 71),Z5525,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,(R Z6840 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),Z4196,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u123 123),(R (R Z5091 u38 38) u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5634,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4443,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z5211 u38 38),Z1638,Z1638⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5761,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3454,Z7247,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R Z7688 u28 28),(R u65 Z33 65)⟩,⟨Z1067,Z4686,Z1067,Z1067⟩,⟨(R Z1893 u38 38),Z5446,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6735,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3879,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,(R Z4834 u76 76),Z1217,Z1217⟩,⟨(R Z2053 u38 38),Z5549,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2874,Z6871,Z2874,Z2874⟩⟩,⟨⟨(R Z515 u43 43),Z4248,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,(R Z5111 u84 84),Z1485,Z1485⟩,⟨(R u108 Z2280 108),(R Z5657 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7073,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u14 Z770 14),(R Z4472 u38 38),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1694 65),Z5231,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z5817,Z2482,Z2482⟩,⟨Z3517,Z7300,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),(R (R Z4753 u76 76) u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1953,Z5468,Z1953,Z1953⟩,⟨Z2757,Z6761,Z2757,Z2757⟩⟩,⟨⟨Z334,(R Z3998 u76 76),Z334,Z334⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4861 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2079,Z5581,Z2079,Z2079⟩,⟨(R Z2928 u128 128),Z6901,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z615,Z4355,Z615,Z615⟩,⟨Z1555,(R Z5135 u84 84),Z1555,Z1555⟩,⟨Z2334,Z5684,Z2334,Z2334⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4508,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1743,Z5251,Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z5845,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3809,Z161,Z161⟩,⟨(R u7 Z1148 7),(R (R Z4773 u38 38) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1974,Z5501,Z1974,Z1974⟩,⟨(R u126 Z2800 126),(R Z6808 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4044 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z4894 u76 76),Z1358,Z1358⟩,⟨Z2136,(R Z5604 u38 38),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6938,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4399,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1591,(R Z5169 u84 84),Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R Z5710 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩,⟨⟨Z917,Z4563,Z917,Z917⟩,⟨(R Z1790 u43 43),Z5275,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2589 116),Z6149,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3618,(R Z7452 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7609,(R u65 Z20 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z4655,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1854 116),Z5427,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2658,Z6713,Z2658,Z2658⟩⟩,⟨⟨(R Z270 u38 38),Z3861,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1195,(R Z4818 u76 76),Z1195,Z1195⟩,⟨(R u71 Z2019 71),Z5529,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u63 63),(R Z6845 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z436,(R Z4212 u38 38),Z436,Z436⟩,⟨(R u90 Z1424 90),(R Z5096 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2226 107),Z5639,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3183 62),Z7050,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5216,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5768,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3471,(R Z7252 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,Z7698,(R u1 Z39 1)⟩,⟨Z1074,Z4698,Z1074,Z1074⟩,⟨Z1899,Z5450,Z1899,Z1899⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6740,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3914,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,(R Z4839 u76 76),Z1228,Z1228⟩,⟨Z2059,Z5563,Z2059,Z2059⟩,⟨(R (R Z2899 u52 52) u64 64),Z6886,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4328 u38 38),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5117 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,(R Z5661 u38 38),Z2295,Z2295⟩,⟨Z3322,Z7079,Z3322,Z3322⟩⟩,⟨⟨Z777,Z4484,Z777,Z777⟩,⟨(R u65 Z1701 65),(R Z5236 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2491 108),Z5826,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3524,Z7332,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R Z7753 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R (R Z4757 u38 38) u76 76) u84 84),Z1118,Z1118⟩,⟨Z1959,Z5484,Z1959,Z1959⟩,⟨(R Z2766 u125 125),Z6770,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4010 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z4876 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z6910,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4362,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1564,(R (R Z5143 u38 38) u84 84),Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z5689,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4528 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5255,Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z5857,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z7427,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z166,Z3824,Z166,Z166⟩,⟨(R u71 Z1163 71),(R Z4781 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z5509,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z6815,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4142 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z4901 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2159 u44 44),Z5610,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6964,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z678 14),Z4404,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u127 Z1597 127),(R Z5174 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2396 u78 78),(R Z5726 u38 38),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z926,Z4571,Z926,Z926⟩,⟨Z1814,Z5294,Z1814,Z1814⟩,⟨(R u116 (R u82 Z2602 82) 116),Z6245,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3633,Z7465,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7582,(R u1 Z5 1)⟩,⟨Z941,Z4622,Z941,Z941⟩,⟨Z1831,Z5300,Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6311 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4803 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5515,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),(R Z6829 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4166 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R (R Z5062 u38 38) u84 84),Z1373,Z1373⟩,⟨Z2169,Z5625,Z2169,Z2169⟩,⟨Z3071,(R Z6996 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),Z4416,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1627 u28 28),(R Z5181 u84 84),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2425 u63 63),(R Z5740 u38 38),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,Z7642,(R u65 Z26 65)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨(R u116 Z1860 116),Z5436,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2697 116),Z6723,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1200,(R Z4823 u76 76),Z1200,Z1200⟩,⟨Z2030,(R Z5536 u38 38),Z2030,Z2030⟩,⟨(R u127 Z2859 127),Z6857,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z464 u26 26),Z4234,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1461,(R Z5102 u84 84),Z1461,Z1461⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5645,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3207 126),Z7059,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4458,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z5775,Z2463,Z2463⟩,⟨Z3503,Z7273,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7713,(R u65 Z63 65)⟩,⟨Z1084,Z4710,Z1084,Z1084⟩,⟨Z1914,(R Z5459 u38 38),Z1914,Z1914⟩,⟨Z2740,Z6747,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),Z3967,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),(R Z4845 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2070,Z5569,Z2070,Z2070⟩,⟨Z2908,Z6892,Z2908,Z2908⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨(R u62 Z1509 62),(R Z5125 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2318,Z5668,Z2318,Z2318⟩,⟨Z3335,Z7104,Z3335,Z3335⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4498,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1720,Z5242,Z1720,Z1720⟩,⟨Z2507,Z5833,Z2507,Z2507⟩,⟨Z3534,(R Z7357 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,Z7777,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4764 u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,Z5491,Z1965,Z1965⟩,⟨Z2772,Z6782,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),(R Z4026 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1317 90),(R Z4885 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2117 121),Z5594,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z6923,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4382,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1580,(R Z5150 u84 84),Z1580,Z1580⟩,⟨(R u62 Z2354 62),Z5695,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z7153,Z3384,Z3384⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4544 u38 38),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1762,(R Z5265 u38 38),Z1762,Z1762⟩,⟨Z2556,Z5866,Z2556,Z2556⟩,⟨Z3610,Z7439,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3654,(R Z7590 u28 28),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),Z4638,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1847 116),Z5307,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2643 116),(R Z6455 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1183,(R Z4809 u76 76),Z1183,Z1183⟩,⟨(R u7 Z1997 7),(R Z5521 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z6836,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),(R Z4178 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5071 u84 84),Z1381,Z1381⟩,⟨(R Z2187 u122 122),Z5630,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7037,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4438,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5208,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2429,(R Z5747 u38 38),Z2429,Z2429⟩,⟨Z3449,Z7224,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7647 u28 28),(R u65 Z30 65)⟩,⟨Z1054,Z4680,Z1054,Z1054⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5441,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2704 116),Z6731,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3876,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,(R Z4830 u76 76),Z1207,Z1207⟩,⟨Z2048,Z5544,Z2048,Z2048⟩,⟨(R u127 Z2866 127),Z6864,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z496,Z4242,Z496,Z496⟩,⟨Z1472,(R Z5108 u84 84),Z1472,Z1472⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5653 u38 38),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7069,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z762 14),Z4463,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u1 Z1678 1),Z5228,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2478 u64 64),Z5783,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3509,(R Z7297 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,(R Z7741 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1102 u18 18),Z4722,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1923,Z5465,Z1923,Z1923⟩,⟨Z2745,Z6756,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z331 71),(R Z3990 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),(R (R Z4853 u38 38) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,Z5577,Z2076,Z2076⟩,⟨(R u116 Z2916 116),Z6896,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5132 u84 84),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2323,Z5681,Z2323,Z2323⟩,⟨Z3351,Z7121,Z3351,Z3351⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4503,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1735 u38 38),(R Z5247 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7413 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3805,Z156,Z156⟩,⟨(R u7 Z1143 7),(R Z4770 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,Z5496,Z1971,Z1971⟩,⟨(R u62 Z2783 62),Z6786,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4036 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z4890 u76 76),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5600 u38 38),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4396,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u127 Z1588 127),(R Z5155 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5702,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4560,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1787 u43 43),Z5271,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2582 u18 18) u52 52),Z5971,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3615,(R Z7446 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨Z1851,(R Z5420 u38 38),Z1851,Z1851⟩,⟨Z2651,Z6513,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1191,(R Z4814 u76 76),Z1191,Z1191⟩,⟨(R u71 Z2013 71),Z5526,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,(R Z6841 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u123 123),(R Z5092 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5635,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7045,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4444,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5212,Z1640,Z1640⟩,⟨(R u127 Z2435 127),Z5762,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3456,(R Z7248 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7689 u28 28),(R u65 Z34 65)⟩,⟨Z1070,Z4688,Z1070,Z1070⟩,⟨(R Z1894 u38 38),Z5447,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6737,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z4835 u76 76),Z1222,Z1222⟩,⟨(R Z2054 u38 38),Z5559,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2878,Z6875,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u43 43),Z4314,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1487,(R Z5112 u84 84),Z1487,Z1487⟩,⟨(R u108 Z2282 108),(R Z5658 u38 38),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z771 14),Z4474,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1695 65),Z5232,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),Z5820,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z7302,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3776,(R Z7748 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1109 82),(R (R Z4754 u76 76) u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1954,Z5469,Z1954,Z1954⟩,⟨Z2758,Z6764,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),(R Z4002 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4862 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2080,Z5582,Z2080,Z2080⟩,⟨(R u57 Z2935 57),Z6902,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z625,Z4356,Z625,Z625⟩,⟨Z1556,(R Z5136 u84 84),Z1556,Z1556⟩,⟨Z2336,Z5685,Z2336,Z2336⟩,⟨Z3357,(R Z7132 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4516 u38 38),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1746,Z5252,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z5847,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7420,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z3818,Z162,Z162⟩,⟨(R u7 Z1149 7),(R Z4777 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,Z5503,Z1975,Z1975⟩,⟨(R u126 Z2803 126),Z6810,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4130 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1359,(R Z4896 u76 76),Z1359,Z1359⟩,⟨Z2141,(R Z5605 u38 38),Z2141,Z2141⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4400,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u127 Z1592 127),(R Z5170 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),(R Z5711 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z7180,Z3424,Z3424⟩⟩,⟨⟨Z919,Z4564,Z919,Z919⟩,⟨(R Z1791 u43 43),Z5288,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u82 Z2590 82) 116),Z6151,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3619,Z7454,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7613,(R u65 Z21 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4658,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u108 Z1855 108),Z5428,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2665 u123 123),Z6714,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1196,(R Z4819 u76 76),Z1196,Z1196⟩,⟨(R u71 Z2021 71),Z5530,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,(R Z6847 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z440,Z4216,Z440,Z440⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z5640,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),Z7053,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4451,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5217,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2441 127),Z5769,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3472,(R Z7256 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7705,(R u1 Z40 1)⟩,⟨Z1075,Z4699,Z1075,Z1075⟩,⟨Z1900,Z5451,Z1900,Z1900⟩,⟨Z2719,Z6741,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z3915,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z4841 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2062,Z5564,Z2062,Z2062⟩,⟨(R (R Z2900 u52 52) u64 64),Z6888,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4330,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5120 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2304,Z5664,Z2304,Z2304⟩,⟨Z3323,(R Z7097 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z783,Z4486,Z783,Z783⟩,⟨(R u65 Z1703 65),Z5237,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2493 108),Z5828,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3525,(R Z7333 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R Z7754 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),(R (R Z4758 u76 76) u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1960,Z5485,Z1960,Z1960⟩,⟨(R Z2767 u125 125),Z6771,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4018 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z4877 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5590,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4364,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1574,(R (R Z5144 u38 38) u84 84),Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z5690,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R Z4532 u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5256,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z5858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7434 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3825,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z4782 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5510 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),(R Z6819 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z386,(R Z4150 u84 84),Z386,Z386⟩,⟨(R Z1365 u28 28),(R Z5058 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2160 u44 44),Z5611,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨(R u127 Z1598 127),(R Z5175 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2401,(R Z5730 u38 38),Z2401,Z2401⟩,⟨Z3430,Z7194,Z3430,Z3430⟩⟩,⟨⟨Z932,Z4576,Z932,Z932⟩,⟨Z1818,Z5295,Z1818,Z1818⟩,⟨Z2613,(R Z6255 u28 28),Z2613,Z2613⟩,⟨Z3635,Z7471,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7587,(R u1 Z6 1)⟩,⟨Z942,Z4624,Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),Z5301,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2638 u52 52),Z6323,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4805 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5517,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6831,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),(R Z4170 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5066 u84 84),Z1375,Z1375⟩,⟨(R u108 Z2173 108),Z5626,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7009,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4422,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5187 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5741 u38 38),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3445,Z7219,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7644 u28 28),(R u65 Z27 65)⟩,⟨Z1047,Z4668,Z1047,Z1047⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5437,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2698 116),Z6724,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1201,(R Z4824 u76 76),Z1201,Z1201⟩,⟨Z2035,(R Z5538 u38 38),Z2035,Z2035⟩,⟨(R u127 Z2860 127),Z6858,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4235,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1469,(R Z5103 u84 84),Z1469,Z1469⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5647,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7060,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z758,Z4460,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5223,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2469,Z5777,Z2469,Z2469⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3757,Z7717,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1086,Z4712,Z1086,Z1086⟩,⟨Z1919,(R Z5460 u38 38),Z1919,Z1919⟩,⟨Z2741,Z6749,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3978 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),(R Z4846 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2071,Z5570,Z2071,Z2071⟩,⟨(R u116 Z2910 116),Z6893,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4344,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5128 u84 84),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2319,Z5669,Z2319,Z2319⟩,⟨Z3337,Z7110,Z3337,Z3337⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4500,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1726,Z5243,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z5835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7370,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,Z7809,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4765 u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,Z5492,Z1966,Z1966⟩,⟨(R u62 Z2774 62),(R Z6783 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4030 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4886 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 Z2119 121),Z5595,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z6924,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4384,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u127 Z1583 127),(R Z5151 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5696,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u82 Z897 82),(R Z4546 u38 38),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1764,(R Z5266 u38 38),Z1764,Z1764⟩,⟨Z2560,Z5869,Z2560,Z2560⟩,⟨Z3611,Z7443,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7591 u28 28),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z4640,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5308,Z1848,Z1848⟩,⟨(R u116 Z2645 116),(R Z6493 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1184,(R Z4810 u76 76),Z1184,Z1184⟩,⟨(R u71 Z2007 71),Z5522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,Z6838,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z422 65),(R Z4182 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u123 123),(R Z5088 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5632,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7038,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4441,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5209,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u127 Z2430 127),(R Z5748 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3451,(R Z7238 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7649 u28 28),(R u65 Z31 65)⟩,⟨Z1056,Z4682,Z1056,Z1056⟩,⟨Z1871,(R Z5443 u38 38),Z1871,Z1871⟩,⟨(R u116 Z2706 116),Z6732,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z4831 u76 76),Z1210,Z1210⟩,⟨Z2049,Z5547,Z2049,Z2049⟩,⟨(R u127 Z2868 127),Z6866,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z499,Z4244,Z499,Z499⟩,⟨Z1473,(R Z5109 u84 84),Z1473,Z1473⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5655 u38 38),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7070,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z764,Z4464,Z764,Z764⟩,⟨(R u65 Z1689 65),Z5229,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5784,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3512,Z7298,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7743 u28 28),(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),Z4724,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1951,Z5466,Z1951,Z1951⟩,⟨Z2748,Z6757,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z3992 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R (R Z4856 u38 38) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2077,Z5578,Z2077,Z2077⟩,⟨(R u116 Z2917 116),Z6898,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u14 Z602 14),Z4353,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,(R Z5133 u84 84),Z1553,Z1553⟩,⟨Z2325,Z5682,Z2325,Z2325⟩,⟨Z3352,Z7123,Z3352,Z3352⟩⟩,⟨⟨Z811,Z4504,Z811,Z811⟩,⟨Z1736,Z5248,Z1736,Z1736⟩,⟨(R u57 Z2521 57),Z5843,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7415,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3806,Z158,Z158⟩,⟨(R u7 Z1145 7),(R Z4771 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,Z5497,Z1972,Z1972⟩,⟨(R u62 Z2787 62),Z6788,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4038 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1352,(R Z4891 u76 76),Z1352,Z1352⟩,⟨(R u121 Z2126 121),(R Z5601 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),(R Z6936 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4397,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u127 Z1589 127),(R Z5165 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2377 126),Z5703,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4561,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1788,Z5273,Z1788,Z1788⟩,⟨(R (R Z2584 u18 18) u52 52),Z6029,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3616,(R Z7448 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7605,(R u1 Z18 1)⟩,⟨Z976,Z4652,Z976,Z976⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5424,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2652,(R Z6549 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u14 Z261 14),Z3859,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1193,(R (R Z4815 u38 38) u76 76),Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z5527,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2849 u63 63),(R Z6842 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4203,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u123 123),(R Z5094 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5636,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3181 62),Z7046,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4445,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z5214,Z1649,Z1649⟩,⟨(R u127 Z2437 127),Z5765,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3458,(R Z7249 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7690 u28 28),(R u1 Z36 1)⟩,⟨Z1072,Z4695,Z1072,Z1072⟩,⟨(R Z1895 u38 38),Z5448,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6738 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3895 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R Z4836 u76 76),Z1223,Z1223⟩,⟨Z2055,Z5561,Z2055,Z2055⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨(R Z519 u43 43),Z4316,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1490,(R Z5113 u84 84),Z1490,Z1490⟩,⟨(R u108 Z2285 108),(R Z5659 u38 38),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z773 14),Z4476,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1698 65),Z5233,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2487 108),Z5821,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3521,Z7320,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7749 u28 28),Z88⟩,⟨(R u82 Z1114 82),(R (R Z4755 u76 76) u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1955,Z5470,Z1955,Z1955⟩,⟨Z2761,Z6767,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R Z4004 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4863 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2081,Z5584,Z2081,Z2081⟩,⟨(R u57 Z2936 57),(R Z6907 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z644,Z4358,Z644,Z644⟩,⟨Z1558,(R (R Z5141 u38 38) u84 84),Z1558,Z1558⟩,⟨(R Z2342 u125 125),Z5687,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4524 u38 38),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1750,Z5253,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z5848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7423,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3822,Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z4778 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1976,Z5504,Z1976,Z1976⟩,⟨(R u126 Z2806 126),Z6811,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4132 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1361,(R Z4898 u76 76),Z1361,Z1361⟩,⟨Z2145,(R Z5606 u38 38),Z2145,Z2145⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6941,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z676 14),Z4402,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u127 Z1594 127),(R Z5172 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),(R Z5714 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7189,Z3425,Z3425⟩⟩,⟨⟨Z922,Z4566,Z922,Z922⟩,⟨(R u107 Z1799 107),Z5289,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2598 116),(R Z6195 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3620,Z7461,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7624,(R u65 Z22 65)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨(R u116 Z1856 116),Z5429,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2693 116),Z6715,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1197,(R Z4820 u76 76),Z1197,Z1197⟩,⟨(R u71 Z2022 71),(R Z5532 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2853 127),Z6848,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u14 Z447 14),Z4224,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u90 Z1433 90),(R Z5098 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2230 107),Z5641,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3192 62),Z7055,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4453,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5218,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5770,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7707,(R u1 Z42 1)⟩,⟨Z1076,Z4700,Z1076,Z1076⟩,⟨Z1902,Z5452,Z1902,Z1902⟩,⟨Z2725,Z6742,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z324 71),Z3927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),(R Z4842 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2067,Z5566,Z2067,Z2067⟩,⟨(R (R Z2903 u52 52) u64 64),Z6889,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z547,Z4332,Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5121 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,Z5665,Z2310,Z2310⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨Z794,Z4490,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5239,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z5829,Z2495,Z2495⟩,⟨Z3527,Z7334,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R Z7760 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4760 u76 76) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,Z5486,Z1961,Z1961⟩,⟨(R Z2769 u125 125),Z6772,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4020 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z4879 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z5591,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),Z6919,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4374,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1577 u63 63),(R (R Z5145 u38 38) u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2347 u125 125),Z5691,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7149,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z853 65),(R Z4535 u38 38),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,(R Z5262 u38 38),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z5860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7436,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3826,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z4800 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z5511,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z6821,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R Z4158 u84 84),Z387,Z387⟩,⟨Z1369,(R Z5059 u84 84),Z1369,Z1369⟩,⟨Z2161,Z5613,Z2161,Z2161⟩,⟨(R u57 Z3020 57),Z6984,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4410,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1600,(R Z5176 u84 84),Z1600,Z1600⟩,⟨Z2403,(R Z5735 u38 38),Z2403,Z2403⟩,⟨Z3434,Z7195,Z3434,Z3434⟩⟩,⟨⟨Z935,Z4578,Z935,Z935⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨Z2629,Z6305,Z2629,Z2629⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7588 u28 28),(R u1 Z7 1)⟩,⟨Z943,Z4631,Z943,Z943⟩,⟨Z1845,Z5304,Z1845,Z1845⟩,⟨(R u116 Z2640 116),Z6405,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4806 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5518,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z6832,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4174 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R Z5067 u84 84),Z1378,Z1378⟩,⟨(R u108 Z2175 108),Z5628,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7011,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4424,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5188 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5744 u38 38),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7645 u28 28),(R u65 Z28 65)⟩,⟨Z1049,Z4674,Z1049,Z1049⟩,⟨(R u108 Z1862 108),Z5439,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2700 116),Z6726,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3874,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z4826 u76 76),Z1203,Z1203⟩,⟨Z2038,(R Z5539 u38 38),Z2038,Z2038⟩,⟨(R u127 Z2862 127),Z6860,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u90 Z486 90),Z4238,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1470,(R Z5105 u84 84),Z1470,Z1470⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5648,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u127 Z3257 127),Z7061,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z759 14),Z4461,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u1 Z1674 1),(R Z5224 u38 38),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5779,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3506,Z7294,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨(R Z1098 u18 18),Z4714,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1920,(R Z5461 u38 38),Z1920,Z1920⟩,⟨Z2743,Z6753,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z329 71),(R Z3982 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z4847 u76 76),Z1235,Z1235⟩,⟨Z2072,Z5573,Z2072,Z2072⟩,⟨(R u116 Z2911 116),Z6894,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4346,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u62 Z1515 62),(R Z5130 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2320,Z5670,Z2320,Z2320⟩,⟨Z3339,(R Z7118 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u78 78),Z4501,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1732,Z5244,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z5839,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7372,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z4766 u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨(R u62 Z2777 62),Z6784,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4031 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4887 u76 76),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5596,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z656 14),Z4392,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1585,(R Z5153 u84 84),Z1585,Z1585⟩,⟨(R u62 Z2360 62),Z5698,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z7157,Z3386,Z3386⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4548 u38 38),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1765,Z5269,Z1765,Z1765⟩,⟨Z2566,Z5957,Z2566,Z2566⟩,⟨Z3613,(R Z7444 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z4642,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1849 108),Z5310,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2646 116),(R Z6495 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R Z4811 u76 76),Z1187,Z1187⟩,⟨(R u71 Z2010 71),Z5524,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2832,(R Z6839 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),(R Z4184 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u123 123),(R Z5090 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5633,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7042,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4442,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5210,Z1637,Z1637⟩,⟨(R u107 Z2432 107),(R Z5750 u38 38),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3452,Z7241,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7668,(R u65 Z32 65)⟩,⟨Z1058,Z4684,Z1058,Z1058⟩,⟨Z1888,Z5444,Z1888,Z1888⟩,⟨(R u116 Z2709 116),Z6733,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z4832 u76 76),Z1212,Z1212⟩,⟨(R Z2052 u38 38),Z5548,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z2869 127),Z6868,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z514,Z4246,Z514,Z514⟩,⟨Z1484,(R Z5110 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2279 108),(R Z5656 u38 38),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7072 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z769 14),(R Z4470 u38 38),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u65 Z1692 65),Z5230,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),Z5786,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3515,Z7299,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3763,(R Z7745 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,(R (R Z4751 u76 76) u84 84),Z1105,Z1105⟩,⟨Z1952,Z5467,Z1952,Z1952⟩,⟨Z2749,Z6759,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),(R Z3994 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4857 u38 38) u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2078,Z5579,Z2078,Z2078⟩,⟨(R u116 Z2923 116),Z6900,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u14 Z609 14),Z4354,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1554,(R Z5134 u84 84),Z1554,Z1554⟩,⟨Z2332,Z5683,Z2332,Z2332⟩,⟨Z3353,(R Z7129 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u38 38),Z5250,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2522 57),Z5844,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3808,Z160,Z160⟩,⟨(R u7 Z1146 7),(R Z4772 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1973,Z5500,Z1973,Z1973⟩,⟨(R u62 Z2790 62),Z6790,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4042 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,(R Z4892 u76 76),Z1355,Z1355⟩,⟨(R u121 Z2128 121),(R Z5602 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6937,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4398,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1590,(R Z5168 u84 84),Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z5705,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4562,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1789 u43 43),Z5274,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6031,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3617,(R Z7450 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7607,(R u65 Z19 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4654,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u108 Z1853 108),Z5426,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2655,(R Z6551 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u14 Z264 14),Z3860,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1194,(R Z4816 u76 76),Z1194,Z1194⟩,⟨(R u71 Z2018 71),Z5528,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u63 63),(R Z6843 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4206,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),(R Z5095 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5638,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3182 62),Z7048,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4447,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5215,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u107 Z2438 107),Z5766,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7692 u28 28),(R u1 Z37 1)⟩,⟨Z1073,Z4696,Z1073,Z1073⟩,⟨Z1897,Z5449,Z1897,Z1897⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6739,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3903 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R (R Z4838 u38 38) u76 76),Z1224,Z1224⟩,⟨Z2058,Z5562,Z2058,Z2058⟩,⟨Z2894,Z6885,Z2894,Z2894⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5115 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5660 u38 38),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z774 14),Z4482,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1700 65),Z5235,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z5824,Z2489,Z2489⟩,⟨Z3522,(R Z7322 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R Z7751 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1115 82),(R (R Z4756 u76 76) u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1957,Z5471,Z1957,Z1957⟩,⟨Z2764,(R Z6769 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4006 u38 38) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z4864 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2082,(R Z5587 u38 38),Z2082,Z2082⟩,⟨(R u57 Z2937 57),Z6909,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4360,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1559,(R (R Z5142 u38 38) u84 84),Z1559,Z1559⟩,⟨(R Z2344 u125 125),Z5688,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4526 u38 38),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1752,Z5254,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z5850,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7424 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,⟨(R u71 Z1161 71),(R Z4780 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z6813,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4136 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z4899 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2157 u44 44),Z5609,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z677 14),Z4403,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u127 Z1595 127),(R Z5173 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2391 126),(R Z5715 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨Z924,Z4570,Z924,Z924⟩,⟨(R u107 Z1805 107),Z5290,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R u82 Z2599 82) 116),Z6241,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3632,Z7463,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨Z1032,Z4662,Z1032,Z1032⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5431,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2694 116),Z6716,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3864,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1198,(R Z4821 u76 76),Z1198,Z1198⟩,⟨(R u71 Z2023 71),(R Z5534 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2856 127),Z6849,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u14 Z453 14),Z4226,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5099 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2233 107),Z5643,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3193 62),Z7056,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4455,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5219,Z1659,Z1659⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5771,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3500,Z7267,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,Z7709,(R u1 Z44 1)⟩,⟨Z1078,Z4702,Z1078,Z1078⟩,⟨Z1903,(R Z5454 u38 38),Z1903,Z1903⟩,⟨Z2726,Z6743,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z325 71),Z3935,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z4843 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2068,Z5567,Z2068,Z2068⟩,⟨(R (R Z2904 u52 52) u64 64),Z6890,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z548,Z4338,Z548,Z548⟩,⟨(R Z1499 u125 125),(R Z5123 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2313,Z5666,Z2313,Z2313⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩,⟨⟨Z804,Z4492,Z804,Z804⟩,⟨Z1706,Z5240,Z1706,Z1706⟩,⟨(R u108 Z2498 108),Z5830,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3528,Z7337,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z7762 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R Z4761 u76 76) u84 84),Z1129,Z1129⟩,⟨Z1962,Z5488,Z1962,Z1962⟩,⟨(R Z2770 u125 125),Z6774,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4022 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z4883 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5592,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z651,Z4376,Z651,Z651⟩,⟨(R Z1578 u63 63),(R (R Z5146 u38 38) u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2348,Z5693,Z2348,Z2348⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z854 65),(R Z4540 u38 38),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R Z5263 u38 38),Z1760,Z1760⟩,⟨(R u121 Z2550 121),Z5863,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3827,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z4801 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5513,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z6822,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5060 u84 84),Z1370,Z1370⟩,⟨(R Z2162 u44 44),Z5614,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3022 57),Z6985,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4412,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5178 u84 84),Z1606,Z1606⟩,⟨Z2405,(R Z5736 u38 38),Z2405,Z2405⟩,⟨Z3437,Z7197,Z3437,Z3437⟩⟩,⟨⟨Z938,Z4582,Z938,Z938⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨Z2632,Z6307,Z2632,Z2632⟩,⟨Z3642,(R Z7568 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38753 ok38753)
