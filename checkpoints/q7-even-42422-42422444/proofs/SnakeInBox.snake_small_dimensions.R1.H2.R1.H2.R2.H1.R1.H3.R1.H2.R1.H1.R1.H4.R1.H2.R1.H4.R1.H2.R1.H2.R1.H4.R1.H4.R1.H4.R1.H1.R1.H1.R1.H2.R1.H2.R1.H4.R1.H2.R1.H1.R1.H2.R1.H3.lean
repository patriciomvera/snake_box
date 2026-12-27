import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s17226 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150638988642703196188) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 7453376393276635529224) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 1080992560946430006) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 98531217821735768226848774) (lf 7453205263087864905748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288176133265261412394) (lf 94567060127788)) (node (node (lf 117657878806662) (lf 1080976068271833164) (lf 117657878806662) (lf 117657878806662)) (node (lf 6376005711) (lf 7453232291282698944544) (lf 6376005711) (lf 6376005711)) (lf 811059) (lf 963882479772155980)) (node (node (lf 6778363941) (lf 909809595953266710) (lf 6778363941) (lf 6778363941)) (lf 15034138824) (lf 3457325) (lf 136347495383064))) (node (node (node (lf 1597587) (lf 9150485875051465343020) (lf 1597587) (lf 1597587)) (node (lf 1396180759362289686) (lf 8191020978444014092300) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 7315693637) (lf 3383707)) (node (node (lf 1695883) (lf 1117010363385823290) (lf 1695883) (lf 1695883)) (node (lf 44535120437257) (lf 7674539171474529533974) (lf 44535120437257) (lf 44535120437257)) (lf 7584194661) (lf 9328607286)) (node (node (lf 119857170497674) (lf 8855491109851092566092) (lf 119857170497674) (lf 119857170497674)) (node (lf 101553901283135817486237712) (lf 909828290805055524) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 206716307161204) (lf 128652189450324)) (node (node (lf 401447) (lf 7305577260705321746440) (lf 401447) (lf 401447)) (lf 999919527894007962) (lf 3227975) (lf 1080992560946429976))) (node (node (node (lf 13221666949) (lf 9150611975841031946284) (lf 13221666949) (lf 13221666949)) (node (lf 12416589985) (lf 6272613637970259607564) (lf 12416589985) (lf 12416589985)) (lf 131407143526599) (lf 117656804573208)) (node (node (lf 10805715081) (lf 8633995070778330677320) (lf 10805715081) (lf 10805715081)) (node (lf 99740291179273090748661770) (lf 7453250300183650320406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8855504637150434525356) (lf 131950455947318)) (node (node (lf 990879889489084564) (lf 1080992560946430036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8265082710607389065360) (lf 8191246172719034187814) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195139) (lf 1117012563415990362)) (node (node (lf 128654337392778) (lf 6125039683181291503624) (lf 128654337392778) (lf 128654337392778)) (lf 15101304989) (lf 3490135) (lf 8043681221830785957916))) (node (node (node (lf 109960827576454) (lf 1080976068271767606) (lf 109960827576454) (lf 109960827576454)) (node (lf 46734412161093) (lf 7674755338759085572108) (lf 46734412161093) (lf 46734412161093)) (lf 8121098341) (lf 918820095219302428)) (node (node (lf 14161240211) (lf 8412724213885960978504) (lf 14161240211) (lf 14161240211)) (node (lf 100344827939109294114947140) (lf 7453223280784909303834) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510795824) (lf 131950724382778)) (node (node (lf 123705863938193) (lf 8486529217773582450784) (lf 123705863938193) (lf 123705863938193)) (node (lf 12544308438262509879364) (lf 999907981276201030) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227925) (lf 1080990363466727526)) (node (node (lf 1062946280693907620) (lf 7453232278088559411208) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1008928926708973774) (lf 3539301) (lf 1035913683047972892)))) (node (node (node (node (lf 1138821) (lf 1080958476085542956) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7674755336560062316552) (lf 1466531) (lf 1466531)) (lf 15504023779) (lf 3449251)) (node (node (lf 112710479126669) (lf 963880277192015930) (lf 112710479126669) (lf 112710479126669)) (node (lf 118211393151171) (lf 8191102047635353419796) (lf 118211393151171) (lf 118211393151171)) (lf 131407411962059) (lf 918828891312324652)) (node (node (lf 18143619768329) (lf 8412697194487219961932) (lf 18143619768329) (lf 18143619768329)) (node (lf 14027448523) (lf 891813892027105312) (lf 14027448523) (lf 14027448523)) (lf 1728691) (lf 1026932874555457612)) (node (node (lf 15369347237) (lf 5903588682303826657288) (lf 15369347237) (lf 15369347237)) (lf 1794139) (lf 3522871) (lf 1026932871938015256))) (node (node (node (lf 1409392645) (lf 8486421102795223040044) (lf 1409392645) (lf 1409392645)) (node (lf 33539064487963) (lf 6272568601973985820684) (lf 33539064487963) (lf 33539064487963)) (lf 130307497681061) (lf 85770966892568)) (node (node (lf 2214731789) (lf 1035953265466703930) (lf 2214731789) (lf 2214731789)) (node (lf 110514274869385) (lf 7453205264187376533526) (lf 110514274869385) (lf 110514274869385)) (lf 7315693613) (lf 112159514787894)) (node (node (lf 33537319477275) (lf 1117010363385823316) (lf 33537319477275) (lf 33537319477275)) (node (lf 132505178595529) (lf 828755801064947750) (lf 132505178595529) (lf 132505178595529)) (lf 1007675) (lf 981902375571374166)) (node (node (lf 303113) (lf 6124994647185017716744) (lf 303113) (lf 303113)) (lf 6241869901) (lf 3457357) (lf 8412490002516081475612))) (node (node (node (lf 188423) (lf 8855491092258906521644) (lf 188423) (lf 188423)) (node (lf 6644342851) (lf 6272631652368769122316) (lf 6644342851) (lf 6644342851)) (lf 130857387475110) (lf 126452897726488)) (node (node (lf 14027202705) (lf 981894675970031688) (lf 14027202705) (lf 14027202705)) (node (lf 129207314784459) (lf 7453367393773962166294) (lf 129207314784459) (lf 129207314784459)) (lf 110620845065368920025317422) (lf 109960491499578)) (node (node (lf 2214846491) (lf 9150566962934502342742) (lf 2214846491) (lf 2214846491)) (node (lf 8855446076609772716176) (lf 7231916403891613597738) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3514795) (lf 1035951068658057312)) (node (node (lf 24741897609229) (lf 7305631303900850290696) (lf 24741897609229) (lf 24741897609229)) (lf 53332690034775) (lf 3473755) (lf 8633977032190565351452))) (node (node (node (lf 352267) (lf 136347495596086) (lf 352267) (lf 352267)) (node (lf 97926681079912863791333380) (lf 6493929535256949604372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 991333) (lf 963856091493089308)) (node (node (lf 46731190542357) (lf 8634103157169387765832) (lf 46731190542357) (lf 46731190542357)) (node (lf 130306155323589) (lf 828755800259641370) (lf 130306155323589) (lf 130306155323589)) (lf 132507124990128) (lf 918844284475113544)) (node (node (lf 2885984291) (lf 9150621011627589025888) (lf 2885984291) (lf 2885984291)) (lf 1761367) (lf 3326231) (lf 1117021359509012586)) (node (node (lf 3288719403) (lf 7305676339897124077576) (lf 3288719403) (lf 3288719403)) (lf 1585320401457348688) (lf 3457387) (lf 8265123215508996046876)))) (node (node (node (node (lf 1138823) (lf 1116987273641410604) (lf 1138823) (lf 1138823)) (node (lf 12013838485) (lf 6124985642184786214924) (lf 12013838485) (lf 12013838485)) (lf 15772475619) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 1035937872303685690) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8486466157489704943750) (lf 7305793440084505690132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458493610) (lf 1008900883859898412)) (node (node (lf 50031738724379) (lf 8855446073854818779212) (lf 50031738724379) (lf 50031738724379)) (node (lf 13893198023) (lf 6272640672762163413028) (lf 13893198023) (lf 13893198023)) (lf 958549) (lf 1117004866834595916)) (node (node (lf 6912663591) (lf 6493884492663606050824) (lf 6912663591) (lf 6912663591)) (lf 104576584825608357357961242) (lf 3473723) (lf 1080981565829988376))) (node (node (node (lf 9463472261) (lf 1080958476085788716) (lf 9463472261) (lf 9463472261)) (node (lf 11585104750433446281242) (lf 7674521151578461880332) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 129757741858980) (lf 9328574488)) (node (node (lf 5435957257) (lf 1053968763756265530) (lf 5435957257) (lf 5435957257)) (node (lf 14027399305) (lf 828753600967917590) (lf 14027399305) (lf 14027399305)) (lf 15906726093) (lf 119856096297014)) (node (node (lf 33537319477269) (lf 1026943867054456916) (lf 33537319477269) (lf 33537319477269)) (node (lf 132506252353741) (lf 891813892429758502) (lf 132506252353741) (lf 132506252353741)) (lf 761917) (lf 1117010364392734806)) (node (node (lf 58827831877675) (lf 7305586267904576503816) (lf 58827831877675) (lf 58827831877675)) (lf 6510321693) (lf 3375445) (lf 1080949679992520732))) (node (node (node (lf 1237127) (lf 131948912001078) (lf 1237127) (lf 1237127)) (node (lf 14161584323) (lf 7305658327697637818380) (lf 14161584323) (lf 14161584323)) (lf 6913040457) (lf 136348770959384)) (node (node (lf 1812127763) (lf 1080973869248577608) (lf 1812127763) (lf 1812127763)) (node (lf 8634058124478226456714) (lf 6125039693076896153626) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192058063) (lf 9328820282)) (node (node (lf 6375596059) (lf 9150639020528540401750) (lf 6375596059) (lf 6375596059)) (node (lf 5704933443) (lf 7674755355251759988778) (lf 5704933443) (lf 5704933443)) (lf 3178765) (lf 1117015862219309152)) (node (node (lf 90673421238059478307651596) (lf 6493992579054663139336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15101321435) (lf 3318163) (lf 8043699236229295472668))) (node (node (node (lf 1400971) (lf 1117012562409111606) (lf 1400971) (lf 1400971)) (node (lf 1026932878649893058) (lf 6125012668180596998164) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 925769) (lf 1026906486276390940)) (node (node (lf 10537312403) (lf 8855473093253559795784) (lf 10537312403) (lf 10537312403)) (node (lf 8117504253868195217548) (lf 936849887898239002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958563) (lf 1026930672914726919)) (node (node (lf 11476967587) (lf 9150621013826612281444) (lf 11476967587) (lf 11476967587)) (lf 14430134471) (lf 3440925) (lf 1026906483658555416)) (node (node (lf 3288702993) (lf 7453277314084833198088) (lf 3288702993) (lf 3288702993)) (lf 15101321425) (lf 3408241) (lf 8486511165991677591580)))) (node (node (node (node (lf 1204363) (lf 8412616112101741101100) (lf 1204363) (lf 1204363)) (node (lf 11946721428) (lf 7231790286609372577804) (lf 11946721428) (lf 11946721428)) (lf 8634112179769926238370) (lf 3441021)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602490) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5436416071) (lf 6051225692985136201750) (lf 5436416071) (lf 5436416071)) (lf 7584194667) (lf 1080958477897957420)) (node (node (lf 120407060603027) (lf 9150611993433217990732) (lf 120407060603027) (lf 120407060603027)) (node (lf 16040845519) (lf 6494019616045590200356) (lf 16040845519) (lf 16040845519)) (lf 7986798679) (lf 119855827861588)) (node (node (lf 3288653861) (lf 6124985639985762959368) (lf 3288653861) (lf 3288653861)) (lf 999920078253867210) (lf 3547567) (lf 1080989262411497496))) (node (node (node (lf 10000375941) (lf 9150593961442522431532) (lf 10000375941) (lf 10000375941)) (node (lf 4094009373) (lf 6493947545257412608012) (lf 4094009373) (lf 4094009373)) (lf 1892455) (lf 112159246352408)) (node (node (lf 9731940489) (lf 1117021358502264890) (lf 9731940489) (lf 9731940489)) (node (lf 50032947060803) (lf 7674593214670058078230) (lf 50032947060803) (lf 50032947060803)) (lf 16175177901) (lf 126452897726518)) (node (node (lf 88521223348365) (lf 1080989262411497556) (lf 88521223348365) (lf 88521223348365)) (node (lf 123709085524113) (lf 7453367402570055188518) (lf 123709085524113) (lf 123709085524113)) (lf 1958111) (lf 1035947770123173978)) (node (node (lf 129204227498147) (lf 6272586614173472079880) (lf 129204227498147) (lf 129204227498147)) (lf 15101305051) (lf 3490133) (lf 981870486714007580))) (node (node (node (lf 79791760533807327459983364) (lf 1026930672914726966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 14161633475) (lf 7453277316283856453644) (lf 14161633475) (lf 14161633475)) (lf 925799) (lf 85770967138332)) (node (node (lf 14161191059) (lf 8486484168583169130568) (lf 14161191059) (lf 14161191059)) (node (lf 44535388921925) (lf 7305631313796454940698) (lf 44535388921925) (lf 44535388921925)) (lf 16040911055) (lf 125353386082362)) (node (node (lf 53328528777241) (lf 9150612001129799385178) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430134419) (lf 7453376415266868084784) (lf 14430134419) (lf 14430134419)) (lf 3162383) (lf 1080989264223535204)) (node (node (lf 130304007577765) (lf 6494001586253917896712) (lf 130304007577765) (lf 130304007577765)) (lf 122610245099727) (lf 3514795) (lf 9150503880653881835548))) (node (node (node (lf 42334217707533) (lf 1080989262411497526) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026932878448541828) (lf 6125039689778361270292) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 59930565173291) (lf 1080949681536499740)) (node (node (lf 47832447000599) (lf 9150666034429723279432) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707854109071898083468) (lf 6272631663363885400096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974931) (lf 1080973870792310856)) (node (node (lf 12013887651) (lf 8855491124144743727206) (lf 12013887651) (lf 12013887651)) (lf 999917328870719638) (lf 3277089) (lf 1116987273641295896)) (node (node (lf 16174686381) (lf 999900281473581064) (lf 16174686381) (lf 16174686381)) (lf 15101206689) (lf 3391859) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 548869) (lf 9150666010240467468316) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 7674737322161552801800) (lf 3959873587) (lf 3959873587)) (lf 7181492323) (lf 3375481)) (node (node (lf 81000833945388945089052676) (lf 1117021358502264886) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127007083520195) (lf 6494001592850987663380) (lf 127007083520195) (lf 127007083520195)) (lf 109412288167125515646877738) (lf 94567328563244)) (node (node (lf 14362534022) (lf 1117004865827668044) (lf 14362534022) (lf 14362534022)) (node (lf 6375989323) (lf 8191102054232423186464) (lf 6375989323) (lf 6375989323)) (lf 111830139851395718072385586) (lf 981896878281670732)) (node (node (lf 11611185315) (lf 765696606900404250) (lf 11611185315) (lf 11611185315)) (lf 16644833494) (lf 3522861) (lf 1026930672914726936))) (node (node (node (lf 1597603) (lf 918828887621337132) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 8781316788803793485836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6778560549) (lf 85771235328007)) (node (node (lf 1695879) (lf 1053962166686400570) (lf 1695879) (lf 1695879)) (node (lf 4899512329) (lf 6125039690877872898070) (lf 4899512329) (lf 4899512329)) (lf 7584194637) (lf 109960223064118)) (node (node (lf 1286173) (lf 9150639015030982262860) (lf 1286173) (lf 1286173)) (node (lf 101553901350691461298454544) (lf 7305793448880598712356) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2039992) (lf 131950455947348)) (node (node (lf 319497) (lf 7674512142180183867400) (lf 319497) (lf 319497)) (lf 1810525) (lf 3260743) (lf 1117021358502264856))) (node (node (node (lf 13221798021) (lf 8634112148975479734316) (lf 13221798021) (lf 13221798021)) (node (lf 12349472928) (lf 828750301761896460) (lf 12349472928) (lf 12349472928)) (lf 130857387704518) (lf 119855827861528)) (node (node (lf 11879456905) (lf 8855355999663247949896) (lf 11879456905) (lf 11879456905)) (node (lf 113813212455107) (lf 882806692101259286) (lf 113813212455107) (lf 113813212455107)) (lf 1957999) (lf 131950724382774)) (node (node (lf 990879889489084556) (lf 1117021358502264916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8855378520966094717072) (lf 7674755353052736733222) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3252619) (lf 1117012563684425818)) (node (node (lf 1417261) (lf 6493974564656153624584) (lf 1417261) (lf 1417261)) (lf 14832738461) (lf 3359067) (lf 8265042150715703230492))) (node (node (node (lf 1138699) (lf 1117004865827602486) (lf 1138699) (lf 1138699)) (node (lf 55531042054213) (lf 5682272796012252938260) (lf 55531042054213) (lf 55531042054213)) (lf 7584129097) (lf 85770967351324)) (node (node (lf 1220629) (lf 8634085142770878251080) (lf 1220629) (lf 1220629)) (node (lf 100344827939109294114947084) (lf 6272640667264605274138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107217) (lf 136348502523962)) (node (node (lf 15100813469) (lf 8855464099248444571744) (lf 15100813469) (lf 15100813469)) (node (lf 12544308438262509879316) (lf 936859785516154954) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162391) (lf 1117019160485757030)) (node (node (lf 1062946280693907596) (lf 7674593206973476683784) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1843297) (lf 3359083) (lf 1080949679992766492)))) (node (node (node (node (lf 1204357) (lf 1116987273641377836) (lf 1204357) (lf 1204357)) (node (lf 1466515) (lf 5534689831825006821388) (lf 1466515) (lf 1466515)) (lf 15772459235) (lf 3506553)) (node (node (lf 112711552868493) (lf 981894675969933370) (lf 112711552868493) (lf 112711552868493)) (node (lf 127008023044291) (lf 7453250299084138692628) (lf 127008023044291) (lf 127008023044291)) (lf 131407411765419) (lf 94567328809004)) (node (node (lf 18143619751945) (lf 8855419052257054507084) (lf 18143619751945) (lf 18143619751945)) (node (lf 14027448519) (lf 909828290536620064) (lf 14027448519) (lf 14027448519)) (lf 15168323762) (lf 1035940073541779532)) (node (node (lf 15369281669) (lf 6051162634893771505672) (lf 15369281669) (lf 15369281669)) (lf 52232909840411) (lf 3359035) (lf 1117004865827602456))) (node (node (node (lf 2483134469) (lf 8633995055385167888428) (lf 2483134469) (lf 2483134469)) (node (lf 33539064422427) (lf 6493929530858903093260) (lf 33539064422427) (lf 33539064422427)) (lf 125909316706469) (lf 85771235328024)) (node (node (lf 3288473613) (lf 1053967664244621370) (lf 3288473613) (lf 3288473613)) (node (lf 13490512009) (lf 6272631657866327261206) (lf 13490512009) (lf 13490512009)) (lf 7315497005) (lf 9060384822)) (node (node (lf 15944730714125) (lf 1008926169741606996) (lf 15944730714125) (lf 15944730714125)) (node (lf 132506252353743) (lf 7453250308979743342630) (lf 132506252353743) (lf 132506252353743)) (lf 1007709) (lf 981902375839809622)) (node (node (lf 401417) (lf 6493929528659879837704) (lf 401417) (lf 401417)) (lf 6241869853) (lf 3490125) (lf 8855211860285916020764))) (node (node (node (lf 319495) (lf 9150638997438796218412) (lf 319495) (lf 319495)) (node (lf 5033746499) (lf 6493992581253686394892) (lf 5033746499) (lf 5033746499)) (lf 1071983720075411622) (lf 128652189450264)) (node (node (lf 7674638256168252833928) (lf 1008916274136907848) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129207314768067) (lf 7674728322658879438870) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090855) (lf 112159246352442)) (node (node (lf 2214846487) (lf 8855464093750886432854) (lf 2214846487) (lf 2214846487)) (node (lf 1728595) (lf 7453277332776530870314) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 1053965467436007520)) (node (node (lf 59926403964941) (lf 7453205256490795139080) (lf 59926403964941) (lf 59926403964941)) (lf 53332690034767) (lf 3490139) (lf 9150485866255372320796))) (node (node (node (lf 614411) (lf 1080981565829988406) (lf 614411) (lf 614411)) (node (lf 125907571876035) (lf 828744804740546580) (lf 125907571876035) (lf 125907571876035)) (lf 827465) (lf 981870489734168604)) (node (node (lf 46730922074117) (lf 8855464086054305038408) (lf 46730922074117) (lf 46730922074117)) (node (lf 114912724033677) (lf 7453277323980437848090) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919390896) (lf 109960223162440)) (node (node (lf 2886000675) (lf 9150639026026098540640) (lf 2886000675) (lf 2886000675)) (lf 52232641372183) (lf 3490073) (lf 1117021359777448042)) (node (node (lf 3288719399) (lf 7453250292487068925960) (lf 3288719399) (lf 3288719399)) (lf 1585320401457348640) (lf 3285391) (lf 8412697168098940895260)))) (node (node (node (node (lf 1204359) (lf 7527172396562072010796) (lf 1204359) (lf 1204359)) (node (lf 12416491669) (lf 6272559594774731063308) (lf 12416491669) (lf 12416491669)) (lf 15504007363) (lf 3375485)) (node (node (lf 7527046280383705464964) (lf 1053952271081603130) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1646665) (lf 7674737328758622568468) (lf 1646665) (lf 1646665)) (lf 1062978719843958954) (lf 1026915282369413164)) (node (node (lf 50031738740763) (lf 9150593979034708475980) (lf 50031738740763) (lf 50031738740763)) (node (lf 14966972619) (lf 6494001601647080685604) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 1117004867103031372)) (node (node (lf 11208507526) (lf 7305541231908302716936) (lf 11208507526) (lf 11208507526)) (lf 104576584816600607743361050) (lf 3506491) (lf 1117010363385823256))) (node (node (node (lf 10000343173) (lf 1116987273641623596) (lf 10000343173) (lf 10000343173)) (node (lf 94905178115550791936065562) (lf 6051225687487578062860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 125909249589412) (lf 9060171800)) (node (node (lf 3288604689) (lf 1080990361923141690) (lf 3288604689) (lf 3288604689)) (node (lf 936859236700815496) (lf 7231871356900223533078) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726061) (lf 123154631229494)) (node (node (lf 85837127663781805736280084) (lf 1035951066443415636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 123709085556881) (lf 909828290939273254) (lf 123709085556881) (lf 123709085556881)) (lf 14020074998952721350716) (lf 1117010364661170262)) (node (node (lf 58827831894059) (lf 7674521149379438624776) (lf 58827831894059) (lf 58827831894059)) (lf 6241820749) (lf 3391829) (lf 1116978477548355612))) (node (node (node (lf 1368199) (lf 136347495383094) (lf 1368199) (lf 1368199)) (node (lf 13624729795) (lf 7453232280287582666764) (lf 13624729795) (lf 13624729795)) (lf 843877) (lf 774704907143184412)) (node (node (lf 10134659219) (lf 1117002666804412488) (lf 10134659219) (lf 10134659219)) (node (lf 8634058123378647646346) (lf 6272613645666841002010) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175194319) (lf 117657073008698)) (node (node (lf 6375596055) (lf 9150666042126304673878) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 891813893100847152) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 1035953267681312868)) (node (node (lf 90673421238057828838834188) (lf 828752500516749320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 123710025162959) (lf 3408225) (lf 8265060165114212745244))) (node (node (node (lf 1663115) (lf 1080987063388209206) (lf 1663115) (lf 1663115)) (node (lf 918844288368394372) (lf 6272586620770541846548) (lf 918844288368394372) (lf 918844288368394372)) (lf 991305) (lf 1035913685262712860)) (node (node (lf 10537312389) (lf 9150620998433449492552) (lf 10537312389) (lf 10537312389)) (node (lf 8707800064226900869260) (lf 999900282681540634) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958547) (lf 1026930675263766600)) (node (node (lf 11476983971) (lf 8855491123045232099428) (lf 11476983971) (lf 11476983971)) (lf 14967038151) (lf 3522845) (lf 1080949679992307736)) (node (node (lf 7583703085) (lf 882806691161735176) (lf 7583703085) (lf 7583703085)) (lf 15101321377) (lf 3457393) (lf 8855446047466539712540)))) (node (node (node (node (lf 1335435) (lf 8486403088396713525292) (lf 1335435) (lf 1335435)) (node (lf 12349374612) (lf 7305577262904345001996) (lf 12349374612) (lf 12349374612)) (lf 1876069) (lf 3473789)) (node (node (lf 1187979) (lf 119852807913530) (lf 1187979) (lf 1187979)) (node (lf 44535120453641) (lf 6272586621870053474326) (lf 44535120453641) (lf 44535120453641)) (lf 7315742821) (lf 1116987274648551468)) (node (node (lf 85772310036618) (lf 8634112166567665778764) (lf 85772310036618) (lf 85772310036618)) (node (lf 1712209) (lf 7453250307880231714852) (lf 1712209) (lf 1712209)) (lf 7986798647) (lf 119856096297044)) (node (node (lf 2617548809) (lf 6493920521460625080328) (lf 2617548809) (lf 2617548809)) (lf 999920078253867162) (lf 3178821) (lf 1117018059967332376))) (node (node (node (lf 11074117765) (lf 8486529189186280128556) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 828747003226963980) (lf 1515697) (lf 1515697)) (lf 7449927751) (lf 112159514787864)) (node (node (lf 10805715085) (lf 1117024657037197370) (lf 10805715085) (lf 10805715085)) (node (lf 58829040083011) (lf 8191102048734865047574) (lf 58829040083011) (lf 58829040083011)) (lf 15906676941) (lf 126453166161974)) (node (node (lf 121506840682645) (lf 1117018059967332436) (lf 121506840682645) (lf 121506840682645)) (node (lf 132505178546321) (lf 7674728331454972461094) (lf 132505178546321) (lf 132505178546321)) (lf 1949918) (lf 1053962168901124186)) (node (node (lf 94569476931722) (lf 7305604282303086018568) (lf 94569476931722) (lf 94569476931722)) (lf 14832853197) (lf 3359063) (lf 1080949679992553500))) (node (node (node (lf 79174032212100) (lf 1035937872303685686) (lf 79174032212100) (lf 79174032212100)) (node (lf 15235375299) (lf 882806691430170636) (lf 15235375299) (lf 15235375299)) (lf 8121016393) (lf 85771235573788)) (node (node (lf 10403111059) (lf 8634058121173113978952) (lf 10403111059) (lf 10403111059)) (node (lf 44535388921869) (lf 7453205266386399789082) (lf 44535388921869) (lf 44535388921869)) (lf 1080995317913796814) (lf 125353654517818)) (node (node (lf 10625473221738958618640) (lf 9150621008329054142554) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14698569923) (lf 7674755358550294872112) (lf 14698569923) (lf 14698569923)) (lf 3211535) (lf 1117018060974129252)) (node (node (lf 130304007577741) (lf 828753600028393480) (lf 130304007577741) (lf 130304007577741)) (lf 14967070935) (lf 3375461) (lf 981870486714220572))) (node (node (node (lf 24740957888517) (lf 1117018059967332406) (lf 24740957888517) (lf 24740957888517)) (node (lf 1026932878649892996) (lf 6272613642368306118676) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 61030076604459) (lf 1080949681804935196)) (node (node (lf 84022336846697872777953286) (lf 981896874993287244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1695823) (lf 6493992592248802672672) (lf 1695823) (lf 1695823)) (lf 974899) (lf 1117002667811340360)) (node (node (lf 15235113123) (lf 9150639029324633423974) (lf 15235113123) (lf 15235113123)) (lf 15101255881) (lf 3195179) (lf 131948911968280)) (node (node (lf 132503030833297) (lf 7305793433487435923464) (lf 132503030833297) (lf 132503030833297)) (lf 1013431976714698912) (lf 3424627) (lf 8855473069064303984668))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306368556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959840803) (lf 8191246156226359771144) (lf 3959840803) (lf 3959840803)) (lf 6913024035) (lf 3408249)) (node (node (lf 81000834017446539126980612) (lf 1117024657037197366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127007486189767) (lf 7453232284685629177876) (lf 127007486189767) (lf 127007486189767)) (lf 109412288176132714901618730) (lf 94567328596012)) (node (node (lf 18143619768341) (lf 9150548943038434689100) (lf 18143619768341) (lf 18143619768341)) (node (lf 6375989319) (lf 7453250305681208459296) (lf 6375989319) (lf 6375989319)) (lf 1859795) (lf 1008918476045942860)) (node (node (lf 15369281699) (lf 5460866824533992112136) (lf 15369281699) (lf 15369281699)) (lf 16644751560) (lf 3359031) (lf 1053952271081603096))) (node (node (node (lf 7158066364012550996100) (lf 8265060173910305767468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1396180759362191382) (lf 5682272791614206427148) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 107598678076771388835266596) (lf 85770966892555)) (node (node (lf 113259362467974) (lf 1117012562409111610) (lf 113259362467974) (lf 113259362467974)) (node (lf 5436416009) (lf 6493974572352735019030) (lf 5436416009) (lf 5436416009)) (lf 7584194605) (lf 109960491499574)) (node (node (lf 18143888236565) (lf 9150666036628746534988) (lf 18143888236565) (lf 18143888236565)) (node (lf 132505178595533) (lf 7674728330355460833316) (lf 132505178595533) (lf 132505178595533)) (lf 1007723) (lf 136348502523988)) (node (node (lf 3288637449) (lf 8191020976244990836744) (lf 3288637449) (lf 3288637449)) (lf 6510321755) (lf 3342663) (lf 1117024657037197336))) (node (node (node (lf 1105927) (lf 8855473077860397006892) (lf 1105927) (lf 1105927)) (node (lf 4765294659) (lf 7305631306099873546252) (lf 4765294659) (lf 4765294659)) (lf 130857387704486) (lf 119856096296984)) (node (node (lf 14026940553) (lf 9150503904843137646664) (lf 14026940553) (lf 14026940553)) (node (lf 120410416455883) (lf 891813891356016662) (lf 120410416455883) (lf 120410416455883)) (lf 62129856929895) (lf 136348502523958)) (node (node (lf 990878240020267148) (lf 1117024657037197396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8855446076609906966672) (lf 8191264187117543702566) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3260675) (lf 1026943869403299936)) (node (node (lf 26941055131685) (lf 828750301493461000) (lf 26941055131685) (lf 26941055131685)) (lf 1008927827197264028) (lf 3391835) (lf 8412616103305648078876))) (node (node (node (lf 106507) (lf 126450682986550) (lf 106507) (lf 106507)) (node (lf 55531042086981) (lf 5903633724897170210836) (lf 55531042086981) (lf 55531042086981)) (lf 925797) (lf 85771235786780)) (node (node (lf 46730922074131) (lf 9150593976835685220424) (lf 46730922074131) (lf 46730922074131)) (node (lf 130306155323595) (lf 7453232287984164061210) (lf 130306155323595) (lf 130306155323595)) (lf 132507057660081) (lf 136348770959418)) (node (node (lf 15100813457) (lf 9150612004428334268512) (lf 15100813457) (lf 15100813457)) (node (lf 12544308434414017740820) (lf 7674737355146901635140) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227927) (lf 1117019160754192486)) (node (node (lf 1062944631225090188) (lf 8191102041038283653128) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332689952801) (lf 3391851) (lf 1116978477548601372)))) (node (node (node (node (lf 1335429) (lf 900814488306401324) (lf 1335429) (lf 1335429)) (node (lf 12416606373) (lf 5903624713299868942348) (lf 12416606373) (lf 12416606373)) (lf 15369789635) (lf 3539321)) (node (node (lf 112711552966797) (lf 1008916274136809530) (lf 112711552966797) (lf 112711552966797)) (node (lf 7896134315035445444742) (lf 7453277320681902964756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071986469458690250) (lf 963864887586111532)) (node (node (lf 1261025489527685140) (lf 9150566957436944203852) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14966989007) (lf 999900283084193824) (lf 14966989007) (lf 14966989007)) (lf 991349) (lf 1053954472051294284)) (node (node (lf 1026915284114751620) (lf 6124949611188743929864) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 50033349713947) (lf 3391803) (lf 131948912214040))) (node (node (node (lf 4630618117) (lf 8855355984270085161004) (lf 4630618117) (lf 4630618117)) (node (lf 32439015923739) (lf 7231799293808627335180) (lf 32439015923739) (lf 32439015923739)) (lf 130307497435301) (lf 94567328481304)) (node (node (lf 5435957261) (lf 1080989262411497530) (lf 5435957261) (lf 5435957261)) (node (lf 14027399365) (lf 6493992586751244533782) (lf 14027399365) (lf 14027399365)) (lf 16175177963) (lf 9328820278)) (node (node (lf 33537051025429) (lf 1080983764853276756) (lf 33537051025429) (lf 33537051025429)) (node (lf 123709085556937) (lf 828759099599880230) (lf 123709085556937) (lf 123709085556937)) (lf 893021) (lf 1053959969877868630)) (node (node (lf 1400875) (lf 828744803935240200) (lf 1400875) (lf 1400875)) (lf 6510321749) (lf 3178833) (lf 9150359765465805717532))) (node (node (node (lf 581639) (lf 9150666019036560490540) (lf 581639) (lf 581639)) (node (lf 5570617411) (lf 7453223273088327909388) (lf 5570617411) (lf 5570617411)) (lf 7584145509) (lf 131950455947288)) (node (node (lf 1543675923) (lf 1026930672914825288) (lf 1543675923) (lf 1543675923)) (node (lf 8043708269824413548682) (lf 8191246163922941165590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194347) (lf 112159514787898)) (node (node (lf 6375612447) (lf 9150611998930776129622) (lf 6375612447) (lf 6375612447)) (node (lf 5839167571) (lf 909828291207708714) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 1080987064931844192)) (node (node (lf 26941055082509) (lf 6125057697579801018376) (lf 26941055082509) (lf 26941055082509)) (lf 105784551419033653416149022) (lf 3539291) (lf 918820091528314908))) (node (node (node (lf 1155211) (lf 1117010363385823286) (lf 1155211) (lf 1155211)) (node (lf 125907840344261) (lf 7453160227091591118868) (lf 125907840344261) (lf 125907840344261)) (lf 8121098313) (lf 981870490002604060)) (node (node (lf 46731190509573) (lf 9150611991234194735176) (lf 46731190509573) (lf 46731190509573)) (node (lf 130306155323533) (lf 882806692369694746) (lf 130306155323533) (lf 130306155323533)) (lf 132507124760752) (lf 109960491597896)) (node (node (lf 6644097059) (lf 9150666047623862812768) (lf 6644097059) (lf 6644097059)) (lf 12618104422856248672278) (lf 3162395) (lf 1117024658043895920)) (node (node (lf 3154468903) (lf 828759097586614280) (lf 3154468903) (lf 3154468903)) (lf 1585320401323032608) (lf 3309935) (lf 9150566931048665137180)))) (node (node (node (node (lf 1335431) (lf 900814489111822380) (lf 1335431) (lf 1335431)) (node (lf 12349489316) (lf 6493920523659648335884) (lf 12349489316) (lf 12349489316)) (lf 15504007331) (lf 3391869)) (node (node (lf 7527046286980976582794) (lf 1080973869248479290) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 44535120453701) (lf 8191246162823429537812) (lf 44535120453701) (lf 44535120453701)) (lf 1071985919098699946) (lf 1035922481624170540)) (node (node (lf 50031738707987) (lf 8634103159368411021388) (lf 50031738707987) (lf 50031738707987)) (node (lf 16040714443) (lf 828753601907441700) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 117656804573268)) (node (node (lf 126455045701766) (lf 5682263782215928414216) (lf 126455045701766) (lf 126455045701766)) (lf 122610379350219) (lf 3522875) (lf 1117012562409111576))) (node (node (node (lf 11074084997) (lf 9150548925446248644652) (lf 11074084997) (lf 11074084997)) (node (lf 4094124077) (lf 6125012663782550487052) (lf 4094124077) (lf 4094124077)) (lf 1062975421309026468) (lf 9328607256)) (node (node (lf 5436088337) (lf 1117019159478976570) (lf 5436088337) (lf 5436088337)) (node (lf 1663051) (lf 7305658333195195957270) (lf 1663051) (lf 1663051)) (lf 16175177957) (lf 125353386082358)) (node (node (lf 85837127663781805736280076) (lf 1080987063388209236) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 132505178579089) (lf 999900283486847014) (lf 132505178579089) (lf 132505178579089)) (lf 1941725) (lf 1008926172627337306)) (node (node (lf 58827831861283) (lf 5903651732698609958920) (lf 58827831861283) (lf 58827831861283)) (lf 6241820701) (lf 3424597) (lf 900805692213379100))) (node (node (node (lf 1630343) (lf 109956800512054) (lf 1630343) (lf 1630343)) (node (lf 14161600707) (lf 828755799320117260) (lf 14161600707) (lf 14161600707)) (lf 8121098343) (lf 85770967105564)) (node (node (lf 10403094675) (lf 8265123239698251857992) (lf 10403094675) (lf 10403094675)) (node (lf 8634058124478159274122) (lf 6493974574551758274586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943847) (lf 119856096297018)) (node (node (lf 1318945) (lf 9150593986731289870426) (lf 1318945) (lf 1318945)) (node (lf 14698602707) (lf 909828291610361904) (lf 14698602707) (lf 14698602707)) (lf 3260685) (lf 1053967666459263076)) (node (node (lf 97318390292645) (lf 7231862342004387381256) (lf 97318390292645) (lf 97318390292645)) (lf 15101321431) (lf 3440993) (lf 8412634117704157593628))) (node (node (node (lf 1155085) (lf 1117015860944044086) (lf 1155085) (lf 1155085)) (node (lf 8412634141899923931268) (lf 828747003763834900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227) (lf 1053928083772227612)) (node (node (lf 85771907383428) (lf 8855491107652069310536) (lf 85771907383428) (lf 85771907383428)) (node (lf 8707854109071898132620) (lf 7674755346455666966554) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007735) (lf 1026930672914726923)) (node (node (lf 12013854883) (lf 9150639028225121796196) (lf 12013854883) (lf 12013854883)) (lf 14967038103) (lf 3178785) (lf 1116978477548142616)) (node (node (lf 7583703057) (lf 891813890416492552) (lf 7583703057) (lf 7583703057)) (lf 15101305041) (lf 3482023) (lf 9150593952646429409308)))) (node (node (node (node (lf 1597579) (lf 8633977040986658373676) (lf 1597579) (lf 1597579)) (node (lf 1396146124410372118) (lf 7453151215494289850380) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 6778806341) (lf 3506557)) (node (node (lf 1187975) (lf 131948912214074) (lf 1187975) (lf 1187975)) (node (lf 4899528713) (lf 7231817313704694988822) (lf 4899528713) (lf 4899528713)) (lf 7315742797) (lf 1116987274916986924)) (node (node (lf 119857237680266) (lf 8855473095452583051340) (lf 119857237680266) (lf 119857237680266)) (node (lf 62128917192781) (lf 7453277329477995986980) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575) (lf 123154631229524)) (node (node (lf 319525) (lf 828743704423596040) (lf 319525) (lf 319525)) (lf 999920078253801626) (lf 3227973) (lf 1080990361923141656))) (node (node (node (lf 13221601413) (lf 8634103141776224976940) (lf 13221601413) (lf 13221601413)) (node (lf 1515681) (lf 7305604284502109274124) (lf 1515681) (lf 1515681)) (lf 7449927719) (lf 9060384792)) (node (node (lf 11879456909) (lf 8412634141893413404744) (lf 11879456909) (lf 11879456909)) (node (lf 58829979623499) (lf 6494019608349008805910) (lf 58829979623499) (lf 58829979623499)) (lf 15906676909) (lf 128651921014838)) (node (node (lf 121506572181645) (lf 1080990361923141716) (lf 121506572181645) (lf 121506572181645)) (node (lf 132506252353681) (lf 7453376409769309945894) (lf 132506252353681) (lf 132506252353681)) (lf 3162371) (lf 1080983766396960858)) (node (node (lf 128654404575370) (lf 7674539163777948139528) (lf 128654404575370) (lf 128654404575370)) (lf 14832853149) (lf 3408215) (lf 1116978477548388380))) (node (node (node (lf 900799099506311300) (lf 1080973869248479286) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8338874188302428700867) (lf 909828289194442764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991335) (lf 900805696441352220)) (node (node (lf 12013723795) (lf 8855419050058031251528) (lf 12013723795) (lf 12013723795)) (node (lf 42336231399437) (lf 6272631660065350516762) (lf 42336231399437) (lf 42336231399437)) (lf 7584211025) (lf 126453166161978)) (node (node (lf 87046200935750735069642768) (lf 9150639022727563657306) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698569875) (lf 891820490707484740) (lf 14698569875) (lf 14698569875)) (lf 3244303) (lf 1117018061242564708)) (node (node (lf 130303739076749) (lf 7231871349203642138632) (lf 130303739076749) (lf 130303739076749)) (lf 14967070927) (lf 3424613) (lf 1008892084881096732))) (node (node (node (lf 42334217674757) (lf 1080990361923141686) (lf 42334217674757) (lf 42334217674757)) (node (lf 98530627489893313900199942) (lf 6493974571253223391252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133265261609034) (lf 1116978478555529244)) (node (node (lf 84023517438318590189256710) (lf 1008918473160163404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5436465227) (lf 6494001599448057430048) (lf 5436465227) (lf 5436465227)) (lf 1007699) (lf 1117002668079775816)) (node (node (lf 8338730055520019054755) (lf 9150666050922397696102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16711950551) (lf 3309867) (lf 136347495350296)) (node (node (lf 16174686353) (lf 7674728314962298044424) (lf 16174686353) (lf 16174686353)) (lf 1859683) (lf 3473779) (lf 9150620974244193681436))))) (node (node (node (node (node (lf 1106053) (lf 918828887084285996) (lf 1106053) (lf 1106053)) (node (lf 3959840787) (lf 8781541966586139164680) (lf 3959840787) (lf 3959840787)) (lf 7181459523) (lf 3424633)) (node (node (lf 95118293082253) (lf 109956800512058) (lf 95118293082253) (lf 95118293082253)) (node (lf 127008023060679) (lf 7674593213570546450452) (lf 127008023060679) (lf 127008023060679)) (lf 131407546245323) (lf 918828891043889196)) (node (node (lf 13745439023113) (lf 8265123241897275113548) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449862223) (lf 7453277327278972731424) (lf 7449862223) (lf 7449862223)) (lf 1859763) (lf 1026932874287022156)) (node (node (lf 11611185285) (lf 5682227753418909384712) (lf 11611185285) (lf 11611185285)) (lf 16644833480) (lf 3408183) (lf 1117002666804314136))) (node (node (node (lf 1409359877) (lf 8412634126500250615852) (lf 1409359877) (lf 1409359877)) (node (lf 2039993) (lf 6051207673089068548108) (lf 2039993) (lf 2039993)) (lf 130307497681093) (lf 9328574471)) (node (node (lf 1187857) (lf 1117015860944044090) (lf 1187857) (lf 1187857)) (node (lf 13490512069) (lf 828750302432985110) (lf 13490512069) (lf 13490512069)) (lf 7315693645) (lf 112159246352438)) (node (node (lf 18143888236557) (lf 1080981565829988436) (lf 18143888236557) (lf 18143888236557)) (node (lf 123709085573321) (lf 8191246171619522560036) (lf 123709085573321) (lf 123709085573321)) (lf 1007707) (lf 136348770959444)) (node (node (lf 401445) (lf 5682272789415183171592) (lf 401445) (lf 401445)) (lf 6241869909) (lf 3244363) (lf 7379472334386467536924))) (node (node (node (lf 73735) (lf 9150620983040286703660) (lf 73735) (lf 73735)) (node (lf 5033730115) (lf 7453205258689818394636) (lf 5033730115) (lf 5033730115)) (lf 127008761233574) (lf 125353386082328)) (node (node (lf 11879587985) (lf 963880277192114248) (lf 11879587985) (lf 11879587985)) (node (lf 129206375243971) (lf 999900282413105174) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929839) (lf 136348770959414)) (node (node (lf 990879889489035404) (lf 8855419057754612645974) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8855446076609906933904) (lf 8781559997477323096102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3482023) (lf 1026943869671735392)) (node (node (lf 26941055131661) (lf 7231844327605877866504) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 3440987) (lf 8486403079600620503068))) (node (node (node (lf 221195) (lf 131948912214070) (lf 221195) (lf 221195)) (node (lf 46734412128261) (lf 6124994653782087483412) (lf 46734412128261) (lf 46734412128261)) (lf 8121000009) (lf 963856091224653852)) (node (node (lf 46731190509587) (lf 8486529204579442917448) (lf 46731190509587) (lf 46731190509587)) (node (lf 121510062301381) (lf 6494019610548032061466) (lf 121510062301381) (lf 121510062301381)) (lf 132507124990160) (lf 918844284206678088)) (node (node (lf 123156108116112) (lf 8855473106447699329120) (lf 123156108116112) (lf 123156108116112)) (node (lf 12544308438262509764628) (lf 8781560015069509140550) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3277079) (lf 1080992562758418538)) (node (node (lf 1062946280693858444) (lf 6494019600652427411464) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332555735073) (lf 3441003) (lf 9150548916650155622428)))) (node (node (node (node (lf 1597573) (lf 1080958476085575724) (lf 1597573) (lf 1597573)) (node (lf 12416606357) (lf 6051198665889813790732) (lf 12416606357) (lf 12416606357)) (lf 15369789603) (lf 3187075)) (node (node (lf 6346382602072256233604) (lf 1026930672914726970) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486430125394151096454) (lf 999900282278887444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071986469458690218) (lf 981879286095626284)) (node (node (lf 1269787) (lf 8486511192379956658252) (lf 1269787) (lf 1269787)) (node (lf 16040730831) (lf 7674755349754201849888) (lf 16040730831) (lf 16040730831)) (lf 958565) (lf 1053954472319729740)) (node (node (lf 3691307043) (lf 6272523563778688778248) (lf 3691307043) (lf 3691307043)) (lf 104576584825608357357961290) (lf 3440955) (lf 136347495596056))) (node (node (node (lf 4630683653) (lf 9150503889449974857772) (lf 4630683653) (lf 4630683653)) (node (lf 11585104750433446281258) (lf 7453160222693544607756) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 129757741859012) (lf 9060139032)) (node (node (lf 2214731785) (lf 1117018059967332410) (lf 2214731785) (lf 2214731785)) (node (lf 13490495625) (lf 6494001593950499291158) (lf 13490495625) (lf 13490495625)) (lf 15906726117) (lf 119855827861558)) (node (node (lf 18143888187405) (lf 1117012562409111636) (lf 18143888187405) (lf 18143888187405)) (node (lf 132505178579145) (lf 7453277330577507614758) (lf 132505178579145) (lf 132505178579145)) (lf 892989) (lf 1080981567373705302)) (node (node (lf 32438613270563) (lf 7231799291609604079624) (lf 32438613270563) (lf 32438613270563)) (lf 6510321741) (lf 3244369) (lf 900805692213346332))) (node (node (node (lf 1122439) (lf 109955995090998) (lf 1122439) (lf 1122439)) (node (lf 13356277955) (lf 6494001588452941152268) (lf 13356277955) (lf 13356277955)) (lf 8121016421) (lf 136348502523928)) (node (node (lf 1812111379) (lf 1053952271081701448) (lf 1812111379) (lf 1812111379)) (node (lf 8634004080183119200394) (lf 7674755344256643710998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194343) (lf 9060384826)) (node (node (lf 2080595991) (lf 9150621006130030886998) (lf 2080595991) (lf 2080595991)) (node (lf 6107603027) (lf 936849888971980842) (lf 6107603027) (lf 6107603027)) (lf 3260681) (lf 1117015861950873696)) (node (node (lf 90673421238059478307651620) (lf 6272631650169745866760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123710025195735) (lf 3244383) (lf 7896125283639350624284))) (node (node (node (lf 1269899) (lf 1080983764853276726) (lf 1269899) (lf 1269899)) (node (lf 125907571875973) (lf 5903651739295679725588) (lf 125907571875973) (lf 125907571875973)) (lf 991345) (lf 1008892087766876188)) (node (node (lf 10182728842672787832836) (lf 8634112164368642523208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 121509793800333) (lf 909828290133966874) (lf 121509793800333) (lf 121509793800333)) (lf 132506990543024) (lf 981894678989979720)) (node (node (lf 11208532131) (lf 8855473108646722584676) (lf 11208532131) (lf 11208532131)) (lf 14967038163) (lf 3375389) (lf 1117024658312331376)) (node (node (lf 1450033) (lf 7305703361494888349704) (lf 1450033) (lf 1450033)) (lf 15101321437) (lf 3342703) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597575) (lf 8043681230626878980140) (lf 1597575) (lf 1597575)) (node (lf 12349489300) (lf 828743704692031500) (lf 12349489300) (lf 12349489300)) (lf 15772442819) (lf 3416479)) (node (node (lf 7527046286980775231620) (lf 1117002666804314170) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4899528773) (lf 5903651740395191353366) (lf 4899528773) (lf 4899528773)) (lf 1941613) (lf 1053936880133685292)) (node (node (lf 85232590831888008332066826) (lf 8855464088253328293964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16040714439) (lf 7453232293481722200100) (lf 16040714439) (lf 16040714439)) (lf 8121147447) (lf 117657073008724)) (node (node (lf 15436406918) (lf 5903624711100845686792) (lf 15436406918) (lf 15436406918)) (lf 122610245066955) (lf 3350935) (lf 1117015860944044056))) (node (node (node (lf 13221568645) (lf 9150566939844758159404) (lf 13221568645) (lf 13221568645)) (node (lf 4094124061) (lf 6272586616372495335436) (lf 4094124061) (lf 4094124061)) (lf 129757741613220) (lf 109960223064088)) (node (node (lf 5436219409) (lf 1080992560946430010) (lf 5436219409) (lf 5436219409)) (node (lf 58829174317131) (lf 7453232285785140805654) (lf 58829174317131) (lf 58829174317131)) (lf 16175177933) (lf 125353654517814)) (node (node (lf 85837127663780156267462668) (lf 1117015860944044116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 132506252353737) (lf 7305793449980110340134) (lf 132506252353737) (lf 132506252353737)) (lf 1933532) (lf 1026940571136852058)) (node (node (lf 90068884478223274941366282) (lf 6051225685288554807304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6241755165) (lf 3473749) (lf 85767544586268))) (node (node (node (lf 1677860873) (lf 981894675969933366) (lf 1677860873) (lf 1677860873)) (node (lf 15235342531) (lf 7231889365801174908940) (lf 15235342531) (lf 15235342531)) (lf 7584145481) (lf 85771235541020)) (node (node (lf 12013707411) (lf 8412697192288196706376) (lf 12013707411) (lf 12013707411)) (node (lf 1679437) (lf 828750302701420570) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 123154631229498)) (node (node (lf 53328528793629) (lf 8855464095949909688410) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430134467) (lf 7453367408067613327408) (lf 14430134467) (lf 14430134467)) (lf 3293453) (lf 1080989263955099748)) (node (node (lf 97318390243469) (lf 6272640657369000624136) (lf 97318390243469) (lf 97318390243469)) (lf 15101321423) (lf 3490145) (lf 8855355975473992138780))) (node (node (node (lf 24740957921293) (lf 1035953265466703926) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026930679425286276) (lf 7453178241490100633620) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 59930565173323) (lf 1053928084040663068)) (node (node (lf 30238650343447) (lf 9150639012831959007304) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707854107422429315212) (lf 6125057710773940551712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974947) (lf 1026930675532202056)) (node (node (lf 15235080355) (lf 9150666049822886068324) (lf 15235080355) (lf 15235080355)) (lf 14430036119) (lf 3244321) (lf 1026915279751708696)) (node (node (lf 11879686289) (lf 909828288926007304) (lf 11879686289) (lf 11879686289)) (lf 15101304993) (lf 3359091) (lf 8855464061865049227292)))) (node (node (node (node (lf 1335443) (lf 8855337969871575646252) (lf 1335443) (lf 1335443)) (node (lf 1396180759362289702) (lf 7674512144379207122956) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 59930162520133) (lf 3539325)) (node (node (lf 1695889) (lf 136347495596090) (lf 1695889) (lf 1695889)) (node (lf 5436416069) (lf 7453178242589612261398) (lf 5436416069) (lf 5436416069)) (lf 7315742765) (lf 9060171830)) (node (node (lf 981870491076804746) (lf 9150621000632472748108) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101553310987325458780586000) (lf 882806693040783396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2039929) (lf 126452897726548)) (node (node (lf 3288653833) (lf 7231790284410349322248) (lf 3288653833) (lf 3288653833)) (lf 990912328639266970) (lf 3162439) (lf 1117019159478976536))) (node (node (node (lf 11074183301) (lf 8855464070661142249516) (lf 11074183301) (lf 11074183301)) (node (lf 1450145) (lf 7453178237092054122508) (lf 1450145) (lf 1450145)) (lf 6912794663) (lf 9328820248)) (node (node (lf 14026940557) (lf 8486421118188385828936) (lf 14026940557) (lf 14026940557)) (node (lf 58829979607107) (lf 828755799991205910) (lf 58829979607107) (lf 58829979607107)) (lf 15906480301) (lf 128652189450294)) (node (node (lf 720662262378037388) (lf 1117019159478976596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8855446076609906966728) (lf 7674737338654227218470) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3187075) (lf 1080983766665396314)) (node (node (lf 1053936882281627786) (lf 6051252706886319079432) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 15101305037) (lf 3424599) (lf 900805693018800156))) (node (node (node (lf 109960357789828) (lf 1026932871938015286) (lf 109960357789828) (lf 109960357789828)) (node (lf 1613893) (lf 7305793435686459179020) (lf 1613893) (lf 1613893)) (lf 843849) (lf 900805696709787676)) (node (node (lf 12013756563) (lf 9150566955237920948296) (lf 12013756563) (lf 12013756563)) (node (lf 44535388872717) (lf 6493992588950267789338) (lf 44535388872717) (lf 44535388872717)) (lf 7583965233) (lf 128652189450298)) (node (node (lf 10805813393) (lf 9150666044325327929434) (lf 10805813393) (lf 10805813393)) (node (lf 981902380672499858) (lf 936856486981271620) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293455) (lf 1053968765970890854)) (node (node (lf 792728653582860428) (lf 7305658325498614562824) (lf 792728653582860428) (lf 792728653582860428)) (lf 14967038159) (lf 3506533) (lf 1026906483659014172))) (node (node (node (lf 42334217805837) (lf 1117019159478976566) (lf 42334217805837) (lf 42334217805837)) (node (lf 98531217785703672605851654) (lf 828750302298767380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133265261609002) (lf 1116978478823964700)) (node (node (lf 10134634630) (lf 1035940071327039564) (lf 10134634630) (lf 10134634630)) (node (lf 5436465223) (lf 7305658338692754096160) (lf 5436465223) (lf 5436465223)) (lf 811091) (lf 112159514853452)) (node (node (lf 1351717) (lf 9150666053121420951658) (lf 1351717) (lf 1351717)) (lf 16711950537) (lf 3326251) (lf 109955995090968)) (node (node (lf 131953275011216) (lf 8191237149027105013768) (lf 131953275011216) (lf 131953275011216)) (lf 6913040483) (lf 3506547) (lf 8855491083462813499420))))))
set_option maxRecDepth 524288 in
private def p17226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158611f80008aaf139429b4555800208ec59944858a0e085a154c4b71711056e07a80d70429016e122827c8053013c02d4001805200045aa40678816124a014c15b00022cbc5a5823d0552296459781ed15d62c1c09380a900562c741098a59165e07b45758b07024e02a40158b1d006a019c0258a8d00522e5c02f80c5055e0aac5ad8b5716b20b7c17f8484805707240154001834200022a8c27709762e6a000cae500022caa0adc0b902b62cbc154c1a313e107a6106850a800b159c002415b81722f2c0d0815a83bb077429b41698b16184a0adc00115c9045e122804c81df0bb404940cf866e13ba059c32f09dd02162588536810312ec5c440018bda2c0400089e0809317042814001816605240f480b914a6071c093802b162e00d4000805f172e03145a18081150a16b455b8049055e0aac59c8b3d005a0b7c17f806481030a4c0938149019e00a40828081156e154408182af06ea0aac2b68b39168a2cf408b82df048a0212000c1e9016602e452981c7024e00ac58b8035029201a407785ad00be2e5c55b80c500922d0c0ad8081000200b40db8b390af60aa42ad82ff1679056e0a485550af2056a077c0b314a6071c0938a85019e00a404085530ac203ba015c02b02d202042ab81b68bdb08f459945ab87aa14ea2cfc033172d15d62d5861882a309841b0408580ce0542032c06501091216054859e86030c042ba40fb829603ea02dc0c300b501660a58bc4808f011c02c44838a4a1212240c525090111fe292848288fb149423f44258a4a11f21c7c527071d09fe2878424836f01a40db411780ce045a026c04d04fd02060328080858301ac160427d809a09f2140c04d050103f602480fc8107019404142e1863a0b821b2c51106c90d9e288836686c714441b1422f8a5208ba1c9c52707250e4629383908bd7149c5b942338a5208ca118c52904610d8628883608bbb18242fd45bf8c1216fa2ecc6090bb9166630b86148ac318042b0453d8c1e14f22cac5990b29160e2cc85828ae716642b945d78bb2175a2e5c5d90b9517062ec85c08b7317642dc45ab8bb216aa2f4c5f50bd116a62fa85a88a8b18842a245e38c42178a2cbc5970bdd17462e885ec8af317ac2bc45418c221502299c61f0a65186630e85328c2b185429946138c2614ca2ffc61b0a6517f630c85328a0717fc28145f78bfa140a2a2c5f70a0500162a280048a831504002453d8a7a00122c6c5270b190b3603982cc812f01b404b409380da024a167c073059d0b4e03982d2832b014c0ca419780a6065a0e0c071038106ee03881ba970701c45c141bf80e206fa147c055051d040e028810280c3013c030409180da0242047c06d011d0256036809482030144080405d809e017208dc06f0235047e037811e851b01541464b93806a2e4a5e6c4bb0a6d2f2e5e58b2a8b0317d42c049e183562782540ca81024e049450e4a81948e04ac54040b9806202e45cb429180aa0a425e5c19f13d52e8601a8ba08adb183c2b640fb819a041407d4bc9809e00d402e4b99806a2e622acc0c9061a0292042c55901090b4603982d083f707ec05242d580e60b525e3c05301492f16023810901f917e630b85f90a0515d61f283228133001404c85750a81150e03885428b3b18042ce45ad81a603fa2d2c5970b4915662ac80988ab7156c04c458d874a0d4c1e483908afb185c2c645578afa17442ab41d780da02f40eb85ac978714cc30286170c291486286834f074e14821a4c34907d5171630b85c48c0f1824303455f8abe02622d9c6170b6522ae22788aa8273090c05d813897830c3c05240ff80a203fa2c5c6210b152e162818533170a17da2d6c03b011d15ee308857a8b43058c121459f8292049c04c80830ab3156430785508acb18042d045638c02159209cc06d02722f022aec60f0ac5064e02981928a8705c40e0453f8c1e167a0a8c2ff009a054404c85590aba14fc2a185ad0b420c7c1e4827c8aeb18442ad42fb85f6056c04c8bc30ae90476037811c837b01c40de405b8062016a2f2c6170bc92f0e3078558978300e404745f380a605bc0c9405f809e017a2c4c2270a45151e2a385f2824301bc090454b8a9616225d5c17502ee142a2a4c3c3175514861b185b90a4215243054133822204ca5dfc3eb0a220d342ea85b506c516163108584977b14342904bbb877614da5dcc0f9044117ee2fd8502976f15c42dac6090b6915ae2a4856a8b27172c2ec8592976b16c42e1c6210b852ece1c885030b8e18242fd4bb18b6216ee31085ba975b2eb42854baf83fa02925d6c01f004210625d5c15f0112050a5d4c51d01f20db25d3c3e90693181c30485d4867f0cfc04f8348974b14441a683609747002c01082729743013c061805a971f094c5c748b388ba22ca2b3c5eb0acd2e7e18c80a4973b03641af4b9b877e0bd25ccc0c1172f013c02d4b95897e14da5c9c04f018601725c8c59f0c1e16b25c7c07306220b325c6c18b030a00925c5c4bf17130f0c29b4b878752149c15e849d071e14cc2e18b858c42184a5c1c17303752e06293849d057a12025bfc527075212ac5bec1cf16f714cc2c085f50c352de625f8b77877e14da5bac52707520af41c94b73874a0e425b8c0d901c205025b7c5050326111a5b6c50d16d7145c2904b69874a149c1e48353071d0b8625183af05c1) (ReplayFast.packedGroup 6 0x89c0ef8bb1141229ec520866d0e7606c45094a7b844e077c5d885370386026c039800900e2006c01484ad096206340ff8a410e6e292c3814a4180e601bc1e8839c942701c45e98a13024e04ac53d4a1397a601b40388a13024a29025f0c06d00e229240938af8949701b45ef866d0e7e01fc0f9818114952f7e5e28bdd80da01c4037811100fe28d451c81c5146d2f6e036806f0cee2d6c519c07f030228ca5adcb5b0ced2ec6036806f17622f561e0816302852ec6050801100de2ec45b9823d054d185e1d68616976308d4294806d00de12ac5d88bc317aa2a625acc073001201c400d8b5897ab14a407186178a1a18642fe85b90c2d2f0e28686ad17732f0c5b54bb187660ebc38e4b73846a14a428686a90e0a2dac3038b390bfa0eb437f4b3980e601c424f84a916e52b7e15e842494cb0af41c749b786c60d3c358473394c6282c0938a648ca314745dc41df968a026c004801b0dca26dc0ef867f02221d0c39983b90ea21c9c5048651172e059c0c980e902b229e40d189968e671b945a289b703be19fc08887430d8e01cc0378b4b073a0e7c39983c706961c9c3288ad1876a147407c80e906da2ec41b14a098032002407a41df83be01b40378ad083bf077c34e8adf0a6a0e8c1e183bd0e4e1c4c3a18511069e282457180e304320d84283825f04ca10d43ae4ae3869e0d8a504c4ab046a14a45044adf83be1a7411a852900da01bc0a1814502c6038c3a885370e4e125c28883ad07062d2c59c874295ab10040d882bd08fd28d6036807100de28cc56e81c715bd26de51a867f00da01c400d8193136e1a740ef8ad50a6a08ec0f14ad580da01bc109814483bf01b4038806f03be07941208535028526de036806f136e2b461098a99847a04fa51ac073001201c400d8a3503862a64109818d00521dac0d8823d17a52a6651a801b032626de04d806d001201c40378651172e2b445198a9915ba26dc0e3823b047a042456a4ad180e601c403781810eba00a43b581b1137326e40cd8ae294e306c45714a358d3a01b4038823b03c612f425c8bd4930701b40378ad114e204bc51a41698a5201c40378233130605a25ecc4b903c52f5e24f81b1046611f42f4859097ab1dbc232875c97a701b4038806f146e2b4c0978a7297a317a423e4bcf8a0e111a5e5c18903c918460d8861108f92f16237867a977f14a411a8b1c973717fc2a384e096e71c3c014870896b7044439d4b2180e601bc590414f80e601c40a74b598052124c0c6850704312d5e5ab8767094a1a5a5abc499093e1a622a5c5170a952d560ec81fe8c1b01b40378ad7147604bc53a454b84422ef42a5860c8d6f01cc038849f09521adc35f4b4b80e601bc1aa839e8d6f00a435b4b45803203fa5a1c46f0dc12ce61a7861b8c3617f2599ca0906c12cae23486da96430d541ed83a0963b127c0d88613161f162c117417982f205ec2854b0b82de0652063c0c7014907560ea8b0782e206ea582c02101e92c06233846111e12bae22a845b089e23aa572c40104fd1bce13282610de51c1e16d82d914311106200870686e716d42f34317892a12c41664225862e14ea10ec21d09f60892147c37304ae14ec220828e95c3175c30c4adb81be0482560c1f7097e022c0f14ab7813e0654006805c94c30c445304aa98a622efa546c34d06c52a2e1aa839a950b035408d4a81976e04da53bc4ad0a6d2986129828e94b317642f3427b896a13ba138c271001e09ea523c0bf012528fe2838434941316e430c49f7831208624f8c49f0c26178c24049eb8bfe17a423f42518a0a10c4217804304a209ca4f0c5b50b1d272e1dd82c9073118862e983e88c3f16e43058bbc8c3b171c30dc5b506c5185e303836309f22ef2171c31d09460b8a30ac40f081a0092308c5e30c250be61b1836101c6097c0a382f902aa0c6c1f6460f877214da300c3bf01090ac61d382b082c3058405245ed892e14da2cfc1f909dd15860fc84ea8aab181c5de43d9880211fa158c34f07250a9e1e18549014a01b40a140ad87760e7a053c24f054e0a3201ec03d012101a6208848c80cf0f040a3405787720efc08f800b0121012e1ec8355073100c606d811a80570d541dc83cf073100a62578066800300040258029165600ac0d189ea805717b458280c30b3e2a2c5cb8105001603fc5604029809600ac02b856100560004014806904760ac4053805d00621802014c02b000215540aa80b5015a00a45044555805600042b089cb005202b2015c555034600042b0802b00d117ee1588060805700042aa859f03da17ec01546098786024a015cba115b629dc5708029147e04bc01545fb974207b411d80b9150229740158b208bdb2e640ce8b1a809717b402585fb000103be0ed80ee8bf717ec11d823f0c0102b605680a9016a2982056ca47015a2c3a300ca5d01522c2a2fdc02900d117d62ee85c7071d17be269853a809715540d18001009627ac2aa819d17422c6a025c04b0bdb068c2aa456d8962124a025c5550002012c2b645c189ae14ea2cfc0c30b3d15b611d8aee8097012c06180688097012c034c23b13ed012e034804b01fe002c5cb404b847e08ec2b6804f009605260048b96809705240254579881610ba2b6c12716150bee256814f899a1242034c0b904762972025c1ed00d2012c58582fb014905260a4814f1551)) (q (ReplayFast.packedGroup 6 0x28ec0d8818f00521d1c341c27904ca296a311c54b0e3a1acc10185170a1a14a403980710c4614d41d183c3077a1c1439a834f0d061d2c0d882bd16991a0e03980710052124c3a383fd04ca140e28185b906c1188e2a586b30a2e01b4037814501c6188a31fc3b301a1188e38e851f07062d2c2908734839712d429b40118576072c00841df80e601c424f84a90cee00a4338401180f2077c286807300de1a0c00883a3075a0e9431f871b16d62d2c1ce839f0c061c5c1e3834b0b762ea2008c01102aa08d4286852900e601b431185d707da0c6c5b686050b32125c2558b3907860bd2008c3e3046a14a4050801100da01bc09f82a701c62dcc255861717851a0e03c81df0cca0eb4330c203046a1434294807300e22efc33b80290cc219c2318c4ab1671077e11a850d0a521adc32b86ad075a18642dc85d7075a01b403781df02aa050c09f83bd0c61077e1d6807300da0fb41f583c70d060f0c1de86a90d620d3c0ef83608d070eb4039806d00de05141ce863181c626da0e5c1cb0d5a0aec0e5850d076208d429486310cc312a45dc46318a2e0ec411a850d0a5218c4068465b80fe28ea318c07300e2125c252849f0cb600a439041cb87620aec11a850d0a5201e40e586310a2e2ef43028599092e129424f84a90cb71d640a787548c631adc30b80e90c6118d620884d50929072e039807100520ec409182350a1a14a4036806f0c6a2db43028599092e127c29b818f15d2072c51d463580e601c401482350a1a14a435b86bf0a6606c42c1846f08e6117436186a50d7612d42048431085e05fc13681d300fe1aa2311c2350a1a14a4305861916da1ada15dc07905761a0a23bc595022208c215dc68b0576194c1da82370406145c29484768bdb29fc53a8127142d1556039806d003a00240378a3b15de0b7416d8aed15e20cdc13944778a1a01cc0388bbd0c0a166424b86230d1215542fc83fd09261a5c23b847916991556039806f06960d3c056868e8577145c2a5869105760d3c34983bd0d1d0aee1d6807300da01bc5de86050c1616cc2eb863506c60d840aa80e307da05141e1868903bf0b7c16c8a5c80f3089c0ef807905761554341823b0cb6194c33085ed0d1608dc350c3b50a2e1a6629486958a1a0342349c07300de0d2c1a7839f0d1d1a1625b8a7a85ef0bdc17a832d04ed198629a846f0d32117427484cf0d29188e03980710c45196e34185170a961a4434583ad177a18142d9823d0c6b01b40378143027e0ef40718ae30d1d188e253849d0d2600a434b45d18a1a2ee22aac23b0aa9157e0368071097a2f2a2aac22d00da01c40f184bd08de11a43ac42bb80f21a1411686e1044e11bc0ef422d80da01c40fc8bd880f3089c0ef80790d4208b42a586d716da181415d86d08a9701b40378bd4857716cc28b806d00de0aec36a852101c62a6215dc3ad00da01bc1de81451696038c54686d2845b0aec286807300e2196c11c822d0dae0ec45b686050b32149436f802916550aee0398071093e12a436f80290db508b632d8a090da208b436a82b787722902116c1c3045a14dc1df86cd00fe01cc0368b590c6a1b7c07482bd143908b60e1807300da002400d846f0dc212b425a84b70dbe1b6c0c686cd030201fc15e8a4c80fb17442af4079844e077c5d88079045a0adc0398071005201f4109823d1426195c33b814984060e8c2868bbe80fb01f400d819300e22c4411d81a1163101f600d819300e2052403e81a913ad01f6038823b00f9052604d8148856f08b403c822703be2ec400d81930386026c004807100de0634234867105762e5c15b8737022226e215dc07100de2b7411e8be0856f026c1dc8a0902ce284a116c23b036201e429a822703be2ec400d8193038601cc0048071047a08b451c8a35031a084c01486bf0cee260c0c8875f08de1d9c26784e8845b2ec40d88535031e070c5048b58831f0e8c11a85290a1a1afc5ad851707761c3c25580d18aaa17f203cc23d00f101f60cd819913cd01e65a2822703be2ec411a850d0e1228cc11680790426284c32b8b6b040618142be822e80f328cc116807914962f1203cc23b1466152c116801b032601cc036806300e214dc25b84b514de29cc0c08b1917c22c6c5248b1115f22aac0f586570c46198415b82bb00f201f40a580d1031e0262539c67114972824509454b8386026c525422d8386026c0d8822d0a9629cc525ca7703fe292a539c1c3036208b42a58a6e949729cc53b807300e200a452580850cc204443814a4b97be292c39b4a7380e601c4037839f073a141429c849494df01cc0378b5b073e142450482188a9701cc004807100360634014864b0d7e2d6c5a5854b01f21cb2519c1c3013601cc0048071003601bc53981b1146628e451a818d042600a45cb864b0cee1d2c0ac8a9714de041c4da4a338386026c0368009003601bc0ff8537096e12b425a870f0cee0634519875494e701b4038806f146e2a6c5398add039a08ec5734a7380e201bc5698213142629cc082862a947301b403781c9038a28e25e9c1b102d129ee039806d06620bd2384c22703be2ec40e18009003614dc5048a7b07122f4c50981b10e1211bc3b384b5096e06343aa8bdb0e1d1c2608881c3013601cc0048071003600a425684b1031a07fc5ee8a3503021c225e9c46f0cf612d4234867094f7) (ReplayFast.packedGroup 6 0x21aa102c16100f5073e27a84f7057a12742ff85e90849063e2f485c8826b21ac2d583d5098604dc43e86c30d82136426a80a5110204d40b28425057a1ec4430833300f504d6428813508ee173209bc5ab098621f443784d50056220415a8424826b130c43e86c30d82214426c84d5014a04444408bd708fa2dd440481ad15822182050c3ab0a4e080c0888bb28137133c29d40338066017a03dc3c107f501de1aa839914c20de2037c5350286050401c809280c71024217401d875e15d4170401b898a100c212401984d609bc0124009800208b403c852300121dbc234855f0eb1002623780790a460004232855f0eb9000600080770dca2d0c00080770dca006c0c9845d08d21b7436d84cf08121112002c4cf09cd00065a280630142152c002837d00021a34329807300da0064004806f01ea1a2c316834d01d203e45688a6314da1ccc1e3838b07ee0e74347400180f20df42a58b45000219a400e8677036201c431580f9157d00761be866900e600740048071005219c41bf86650c56197c13b80f904c62b0a000c07900f60df42a58b45026a0e24088806f00da28ec03f8019001201c41bf80f50c1a0fdc1fc83f315e6000404d870f0e0218ec0d880f91535026e039806d003a00242a882f08003026c004805d00e60074038806f08ea00a417b800104ee1c0431d80f9026d04d611a807b06fa152c039807100de04d40d88001031e0dfc039807100522d14036801d001209dc0e783bf07720fd439587030c8a03e407d41cf85ee2d140368019001203d4520872b0e361c0c322807f01d203e4505418f86fa01cc037873b0e5a0ee41ce839f0e420f1c1a58ad10c9504d600c8009026a0fdc07a8a12826b0df4101822f0b1e16d4520872b0e361914056c3b501d22a32002c0a10a96018c00280790d3a19fc05683bf026a29043a141358d3a063c3b784a5046a152c33f820302220eac3008bd30ed502b6036806f0e2601fc15b8743022228ea050c00500ee1a7411a875100c6080c29487270a220eb405080ad026a1dbc25281cf177e1daa0e7c07300e212c424983fd08222e1428d8764826b001403b872701421d441d6869d00c601e4039806d096e04d417a83bb07861d0c33f81110d220aea09ac4b70e4e02b41d6869d00e601c4197813500521dac0e7836106c6097c0718485085d073e0d8823504062c3c2d841358dfa1c9c34e801d0012006c3ae8277031a098c10240ad80e601bc1a5834f015a1d0a050c00500ee1a7403181cf0142026c1a2814f0ed606c431887130ea21c9c1d68511046a080c2948207026a0ae40f78b7c857313a425a875d04ca1004117827f0bb2163a09ac1b1046a14a426182b903a601fc33f8539045e04d42c887430bd22e02103c005040e0aee0a7876a840f001438987270d3a01e4036801d001201c40d88207096a13943ae827904ca2d240e68a56840f05fc10381df8862141c10a41cf80f2001403b869d0c621c9c11a87510a5201cc038807b03be1dbc1038029096a1dac27781b103de0ae40e7819d16510ae61d6851116f5081e38987270d3a0074004801b0eba09e40c68265040b060458f41df8e261c9c039801d001201c418e81df0ed600a43ae827904ca2d7a0efc1b1169d06be071836282d3127456a414989b614ea09bc06d00de03ec38186e90716269c55082a1153904d6039806f077a0e7207dc0fb14620b6451640fb85b60b74565407b8036064a03bc0790a45018e00280790a461b1a008cae107d5001603c8b450576004431181490cae1acc00282b70d61001635683b50d6e189c11a850d0a5201b4031807100de04441a785330c2615cc2e185e305620e4403b86a900fe0ae451b8a25026e04d40d780ed01ce001407d40778606044435683b50d6e189c11a806d00c601c4037818f077e1b0c17b86bf03620afc51b8a9b02d201dc03d81530a02081c102847d0a82131c2ad418f877e1a120a4c2bb002201e4311814903be063c2aa871d09220eac1c644918362127c1018235092205a22aac235093e1a820c7c2bb002201e4311814903be063c3a58555010a1c122aac71d00e601c43a580290e8e01b400e800905ae01fc341418f8576004403c86230292077c036806f031e1c8417b86ff00fe28ec248c111071b290438d418f8576004403c86230292077c11a852900da01bc1da818f071a1c3c03f8a3b14822d6a1c6c5170a1a1a145ab80d0831f0aec00880790c4605240ef83b505ee0e3424b83b5031d0e36039807100de12442498505073e13341c642f780e601c4014806d003a002417b41df8cde077c33242f789620bda0efc661074e2904336418f8a2e08d434c414f895a053a0a4c2bb02920aec00880790c46063c1df83b9074614d41018517046a143429481df071a196c3878b5b0aa9196e03c8073001201c400d80290926141c0c6821483bf01cc03881df0cca19b433b834f09260ff45c2438d840608d4294806d00de0e343878b5b0cb50e3628b850d00e601b4038801b00de00a424983fd082206540008693095601fc5c28a3b071a1cfc23087368d272ce437f8b85069e1c0a0c7c3a30a6a080c28b82350a1a14a403980710cde1c740c783bb0e6a0d3c08886910e9600a4249874707fa12a45c24691840608d424f8bd2831f01e4337870500fe1c74039806d003a0024038806f14aa))) (q (q (ReplayFast.packedGroup 6 0xd02032c2a30b21016602b805900a601540d18afe80b3019402c82db00ad0196152805680b3015c03281a301460274149834100ae0154016805300b2294417582a3166d0166028805500a62ad406680a3013a0d0416b80270106154c2b1829b00b10196035829307ea0192035c057005a042c07180670c52048c0098055005a015c035852f023e0ee409782930a6e09d41518a5e80d7048c04e800701220efc149806480af0154027802d052601444fa89b1019a07b411e89c9020a052c07e85630aee13d402b8a0307ea0574054806a82bb0fd41f1804f00aa01444d8814b020a0574097806a80af0f8c027805500a226c40a580cd020a03f42b18577013a001c05a815d024604bc09289931376024404780571729020e09780a9010507b60278055005a01444d889f503da041411e89c883db0b14150829304c20efc2a881ec858b0a84027805500a226c401683f91392041413083310c9a115c23182c484c318f41498055009e005c003863904e609844fd42a185260a6e1b48380805b0a4c051809d00aa013c2ad857f005a0a6c1a0832f054215044d042a185260cbc051809d0682013c14b8541133d0a6e2ad857f03db015402781eb8a6607b44fd402d8afe156c02a804f005a07ac4fd89c907f207b614f8a0283d7013c14b89c707f214ca016c57f0ab60154027802d092227d2016c5a30afe156c14d8055009e0a8430089fb00aa013c149829f140600b4035c99300cb0bb429b402d809e015414f8a03029a0a4c054802d0a6e01540278045002a019427284ad0972138c26389ef037e281c50081eb13d20c1c21e806a80cb028c04e8055009e011400a834305ae12fc25882e5037e28044f4830303da01940e381ff13dd0bb6051809d05da15541a146018ab615fc0278601052e267a300c5a30afe156c0278213052e06744ea45d980aa014c22342a18026001c1fa83c101ea0a82299c2990a650a8602782a11345169e028804f052e26ba2d1c57f0ab60154029804f13be0a5c4ee457f854615fa2cec3f50a6d165e1fc832e8b230a945b2457f80aa156c14e805303462cda2bdc45b08da119c324864d0c8e15d625a80628ab7156c1498017000e09ca2adc2930aea15ec2ad8293053a013c2bf89a28af70a642adc055009e15ec2ad8a93054a26822adc293002e001c2ad458f80aa014428283788af70a4c2c783f50af5163e14980a3013a0d042bfc2e70af709d429b42e98a120de213ac0a3013a0ba413a83428aab001c5238347897214da14dc4f5068e0a4c02a804f002e001c14d855507e2281414b855b13fd15561a3829b0aaa0a4c0278017000e0a6414b855b13f915d62b985408aab0a6c1a3829300aa013c00b800714060a7c2ad89fa88f70e9c571429b854613d41a3855507e20a4c02a8017000e0a6c2ad847b16bd0a6e1a384f50aaa0fc41f7829300aa014c10985370ae615d414d8b3703362c8a2bac0531676066c5924573802e001c13b84bb04e5156e13b8273097615022aac05500a60a745b08b410426066c5934551802e001c13b8bcd04e5124614b89f2868f0154027849113420d1c1528a92868f12442aa8055152a0a4c051809d07e216243a7834708b60bd43a44491853a162402789a5009e15441f88491134515561f184f48aa30a4c1c342bf8c9e116c3248467057d153e20484308a83004c0038b8901e914ce14b89fc8a5f14bc56c812b148914be097812514790b26164848c89eb0a4c264c589070d09d600b8007096e12d413a44c78146005c26341278992265c4c28127132913262648989025626d2264c12f024a261a263c4b7095a0b3a248c055009e0a644d0448580aa014402782991361120e25a842e85430154241829b05422a42241c055009e268414a899e871b0144027838c88f70a6c1508b5c802312840084477897a14da23ac6b503221d4a16ec2dd0c5d0e361c4838d133a0144027839f820a26b21c6c0510712013c4e24389871204240858a6a871329fc0838aa686ff2e24339433382122c32197c0a3013a0d1c25b834085ef126c5c242f580aa014c267844885bb064432442db80aa014c14e81a3167d0b1632482bf836e191a15dc2bb138206844e142bb834606ac57e4263877a14da12dc99b03462a0a0fac05500a2013c56289f502122c220f8c4bd0312073e51f8214836f015402981ad8812111a0b5c055009e27d40cf8b528007153c2d1829b04fa000c02341518b3a169a09bcbab032501f612d850a80970eec162804a80d701ac23d816b00fa06dc2bf857b0b2e156c0fa84c880fb07cc0f8807d099104d628b8851026a08dc0d6820707aa16ac2898517026e21f436084d9057504de28b88610a2e081c09a88670a6214bc28984f909ee04dc2f385b506f6054442e41ad8a9619ea09bc5ab098604dc56f8262826b081c2d585130a2e098c0d68135040e16ac26183d50a26145c286887d0d861b0443784d9039e218415dc3bf014a0ae60b2833307f50ad60a1806701aa04820d6c135040e16ac26183d50a2e13ec27a84f70a1a0ee45a58a8b0056043c15a8315046216442ca85e90a660ae458e8483093a06b4360880910c22b0405242b9840e16ac289851704c721f426a8880826b081c1ea85130a2a145c27d84f909ee14b41d182631516043c11885910bd204d2131c86f074e219a103c5150a2e) (ReplayFast.packedGroup 6 0xef408c460d89361b822d1c5a30c190e7e1dc839e85e70ef437e40118a1e0042178c2f30a6a0bc23aac1f701491cee1dc873a8ea701045d180f48ea30c3c29d474b896a1b32139c04104e51d1e0b280a48e87134c052473f87560d3c0748363176e02a239dc3d107f51cde39b897f0946248a39bc499093a24920f2c1c103c91cd601b805e881b10dc218840d04e5165e1d385968e5b042c08289aa80cf058c033471b83161c6a1cfc3cf15150e261c489c5073e2672322c3a50c8905160a28937075e240a0a2c3ad0766244a08cc0f102320512395c529036227c237ec1190df906fe0b881be8dbf252436f89508e4f033407e472183f2079a12cc2590599074e0d881d28c031b54300892e8e372e34387871a8e3b1c3c285471b81e2085a127c24f0e1d1c5e2188507081a103c10c871381e20092387c20904160092384c3550e011c1627c83608e0706240f340d781ae036428546fb8df62cb40d189ec8e030ef41cc46ff88ba1d2235cc6b908ba1b12043c161014a021c15a46fd86ba0e6a37dc1a10356276a31fc50d0c7d1bae0c484348dd30d6c16746e5869e0e9c16a46e188021092228c45112f91b7e15e89048d2f0d3c1a68946892312440a542d58d2e184a0d7c3a7069a147407c82d506da043c2de81410b6606ba36ec3c10a6d1b6e36d83a70752240a36dc92f0766243236bc46512891b561a783531251063e0c78b748da72ebc121464b8a4a0ea432544138a16020e20980828da30d8c1a5850a8cdb19b41c746cd899e026c274855909cd1b1e2e185ea8d87114c4ad46bf867613b235dc46512bd0b5628e80f905aa0e42248c49105d91ade087814082470c74091462b8c56126424f849b107d1ace1d683a5119118b62ff840117a105261f0814885ab18b41b6407d862a01f416a46b185621ab60c784248aa716ec30945518aa2154a2dfc353079216fc2c646a984be120a352c2510a151a8626183c70a75131e1d284c7071d1a7618982d08d330d5c28546978b860e42349c0f303160862348c35307922ea2137c26f08651a3e12f84368d1b0ecc488468b86360f1c1f44685881219c2341c4d30652139a33fc193088d19ee29e859b04d105fe0bf84328cef10242194671850e110a337c4b50a9d198625a84368b231644330461f8a2e187a336c3c70135187e30f814a8cd32e9c5de45eb869e17aa05dc141028a02ec0494665869e2dd2330c661075e0e9447d466191fa0ea4495465f8a2e144c432465d875a0e9c4aa4637805a18da32dc3a5125d15ee16883130af5195e20184c508f9194e04f81fe8c97184c2e18b748c8b0f242638b688b8f171c24e849f093220b2318c631093e1264426463b8c76127424f882e8c77212c2558922890b12ec24245978a4e165a318c97f094a212a2e3c631124212ac42445bf8b8e16fc5d4463189461294415462d8b7e171a315c62b094a128441e462b92e612a4424462781fe0de2311c62307520e94489462392aa0ebc486434986922ef2310c6210fb20ebc3fa4621876e0ec4489456189721582306c60d074a0eac3ee460d92560ec43ed4457874e115a304c34f0c030d344a445a3876a168a22bc26508ad169e0c9844a8ae7129c13285728b470e9c1d687e88b2f0d3c2b94591874e0ecc1d689068aff0cdc276457b862a14ea2bbc51b0a8915ce2888b328ac70cc41fd455b8076025a03ec25900f9154624d85508aab01fc0e945538aa612a4253882a8aa720f425589148aa3127c24e88268a8315042a887cd075e1f722a8c3b1076e23f22a0c3b3075a0ed43e9453380760242297c7e5076e240a27ac49d09362462184c309059d13ce1298311059d139601686fa89c7164c11940d18a2a0342263c5c50c410f6624d83d885f30f0c302860b0b66175c17c44918b72177a175c2eb09e213cc23f818f07250bae30983f10b860baa242c26d00c511b65ce850a88c70d642854457869e0ac45da8360889b03a429044158c3e0d9a1fcc5dd0bce11fa1fac50104650fc629289ea86ff12644bb436b805a19721a0c02d0dd50cbe4bf84a112e90ad61e082b4800702c40014317846a2f5a054c23701510c1e2278b0086070d3456840b3896e02ca180c0b506010bb624d8ae48037126400d40db81b603fa077c0bf01dd0bae27f839285cb0c741f442db82c601ea162c40b095e10c215fc317091d0a962d9836285430e9c15042a385460a9425184a112290a961518973094e2482151c499093a126c48b42a1876a0ecc3e8429b88c6115c2368970852f11bc22c88f284ef11c423788ec84eb24fc132891e84c31134231846111e504ce4768aeb11cd02a61d5813281071054012406b87820d1a02cc09d000e1824047402d805a13d202bc3c3028d00b602b829d00b200b402b859d052609d42d3405980a2013c0168059090a26ca016c059005a015c0418261020a0a4c027853300d602a2130c2930992020c02b804f04c2193c1be85330c820fc41b5829713fd0986041857a83db12ec5bb415d8c0a142c2d9834b06c1052e1d3834f06c1020e041829300ae00b40ae814b020e005c003827704e615cc0db8053009e07b421f89e300d627020f6c71f01d20dfa0aec02d020a052e2c482be82472b841f640a9852e271a041c29900ad016614e80578526015c02c806b054a0b6a035c0a3013a165c1fc81671712)) (q (ReplayFast.packedGroup 6 0x14a410185f885330f6c1aa89ca852b0f5c148c4d90a750a36136875e84df08e411b8810849f0154127426181f62b220e6c075038a2aac0e68abc801b003400f80f4810703cc078808284af1c145de419b86ba0d6c5c6404d809a0a6c0cd846708b625ba0cdc29b033625da0d2c4b10591066e20d829b08a1066601181ba80df01bc0cc89c303362bf20ccc1a503322702037cafb137e067c57b405f897201ba005c01f0016063201ac03500bd092e29482370d29091630a8432848312dc5bb41ef893618b20d4c9e507ca278a0d3c4b90b3d0676204826e82ef0a1c0d64175876a03a430d415d909a20e418e882e8267082c07889f6822f126432b40b7897a10d205ac7df076a0ec449b40738cba196c49b405d8a4e1444372404d82660c1c13088f8806f00dc4c281a30352245201bc04d087201cc02e80371429017608b8073009a10e40bb8a1b00ba288c004804f05fe0a640528315016e28742d7824b109101ce0618a151242027c00486e0809b00240398a11009a027c370404d82ee286c0398a11087e017451180090482283402780b5128e28542b48175143e029450e82ff05320c641258a21009a2e4418040b582ee286c0398a11087e00dc50a84df022d00de0bb8a1b00ba288c0048241141a013c2b48175143e029450e80b505fe0a6418c824b144201341f285650b5e0c7c3838037172d01ce0ca8b0b001a283c5cb80c305190176039843b143610f4508843900ba0652039c073022f0a4450f4073925628544378177143624ac50a829909ba02d41208a0d055e286408b82450aca28842d7807302ba28720bbc177013e0c2c1888a1f143a069c50a819d050a2e4c44d8a1905e21c1c33b8423053e22f20cec1770556067455b8a10834f05dc0f7809f0342069c5088a0f130e0a145e441778012013c1918177142a06840d38a11141e285c01a816f004a095412b81e882ef00240618bc7114628420bac31502ed045e17f8295022d02de1208a0d05fe0c64510817507ca02da4c3ca15032a05bc0d38a0e9307102c21a456981922f02191c56914220c8c11d8a168ab310442ac46e18342068c50a8177130915a600f8192848b286c21d8a1b048a0bfc149804d0aca16bc26e830080e701cc18981770dc106760ce81a1141e2e4c50a40b5816a15a22d2c29500b515a61208a0c850315a42d282808647068450a428d834e28520bbc04f018602920bac295143200dc149805e80bb0034011817702ea0aac0e3828d013e0172120c92b142a090450b40b7816e137c191494783422842495c1a11243069c48aca110be6283a451c19d1742283a2f6c3f306f101be25b806e86e3149445141c9807e03d2095c12b0bd9071e1b8850a838b071c0e481c51455071e51381c71559228e2938529114509d613a897092230f5c2f742d9808609e20aec2d902b9241e48381a3033a274a483cb150352276a47ec8fd132206844c648fd834606ac527461d8522218212dc34f0c3a0e3a038c07104b5037e06f811a80e301c40d0899890c3241c43088fd120e21844e84907834e06a40ce89d891fb06844e6489b806e0172437c0c300c1192e24e864a8a2b145431f4123875e048a1f6c31d07d921ae1a786ad81d20d8a14ec2bd093a1ab41c74071834606ac541406d80da01c45ec4065853a0192432c59d09dd21860d181ab03522c4a117c47d0a0208ba41ec83d10c2262c0e2899090c3071c0e489d08847283c2118a1890931594026483d931e273c0e689e6812f104404b482d84f20aca415c3550741209e25d842e8feb149424e83b70b311f7e3f283ad0fe91ee61d883ad0fbd1ede3dc83ab074e1eda3dcc7b9076a226a412c3db0a751e5e3cb831d0f15208e1168000900f0f7c2f747e9867613ba3eec44b06de04da3e9c3a100620de23e8c5f3032605d410a409789aa110a01cc039012d153e25e81890a9d1dbe25e84308ed7135429d472d86320c4c034455989aa1112160c5590a75091e1dc83c1023d054612382c102a209a201dc03b148d04be1a98a64825704bc095872c8ebf12ec21b44cb899601a2097c12f0e591d160c887448ebb1d7459e843b168d1d7621f843d16cd1cb65218125147504ae0958ad68d131a2422e846908de25ba344c68912ee11644b8468988a611944be468788d625da0bcc179037519be10182308bf71d7c396899a8aeb241407c8862852303142fd417382e6064a129c31104a60a421cdc4af0eb9078625c81e086430ee41e8839a81a7034c08042fd876a1a520aec2fd0641001634386890ed60014417846908de209c3a5882c800b148c002882d08de089c41740058ed6201c113882f08d211cc4138813081219bc2ba84b5041a097c411815d104a0cdc002415d875a05745b6476b905211742c4882e81b7036c1bc476786260b32384c3db0e11164e2c983908c5b143c316476592ea129c491448d975606520bdc1bd037605ec246475f82160424534475d8816123a3acc4cd09d11d3e266848e803b128c00e4333958e0ccc4fc448b89160b3a172c3af05c91636088858c874b0e941d8866a8e9b1b0418e86a68e9317e42c3822286930eb41a446ff80aa01441aa83db06f106de0db85890e9d06de0db86fe8e8b080c10f46fd897207e427441b785ea1d340db84650e8906de0db874d08b21d22370c31b0565000e17f80028233) (q (ReplayFast.packedGroup 6 0x14f4339859b0ade09a42008674804f014c0278159004d011e03d86ff0705000e0a6805f00f606dc04e8013000e07a42c7816701ea088410b80710006011c02d80910c9e176417f409180a601440278159020a26a40c885d90ce5016e32a81590c5d011e029804f004f08ec15d400380e2017c0f4805500a20da403d81b70526009c02d80b100060f9408583e70c9e18a431e862f008e055c5b6854d0c0a14fc2ae85b30e4e0244566400380be07a4038805b013a01ec0b3836900a6068c581805500a601445518aff02a6033408380fd0ace000a02dc09d00f6059c1b4805300b6068c581829300aa014c0288aa315fe054c0668107060a0a0422e864e80b7009c2c7805500a20da403d81b70526014c057810b0c9e18a431780470762055c28b854d0cd214fc2ae8727048e076455a82ad060a016c55942478bb20b72038c05f03d2004c00380f50442086404e807b02ce06dc029804f00e2091c0d18a8914f20f945434247932e26941f289a280e30274029804f00e214dc2ab8b548443015402882e883d30f1c02f807b03d107d611b82d483d31bfc0db81e90c5218f4319862f03ea190a0f4c537092e02a40f4867d0e4a1b8c3a081f5846e119a0f4c3a50a2e2db41238603069216140ac86590cd6080c2908105044102a632a869f0d561b1435780e9046e02a20a6c07b0705017e02f823d047e053202fc07b0a6e014c027801300be0e0c37f823b024216940a0414388de1cf202fc09d0026090c1c186ff0242050c02f81db03fd06a6029804f03b204240d441d980a6014455d83e5157105ae029804f09fe14041b18223020a041c4e04091887e09f4126836080f701ec19b805500a6013c00b8013000e07641e080f506f60fdc1f7852f02d609e415981f5085602440f48217071a2f3c17f42478cc6092c36740918d8a193c39880f9012107d6029804f0476241a0b5c1d900f60efc0b541d980f609040e5816b866e01540278017000e20b2049c34f02e901ee03d8092829b014c02786fa81ef11a435a40938d8211bc362407b8b2601ec1e3837b07e60fbc049851716da181430185b30b8a16ec1e880f70e2a1ca41d38451060e199a07bc0f906da0d4c1a6871881270f1c3988725060619f40d783d10e8101ee07b837b029a15c45b686050b660274029804f08de117423487230ec21d5c05684850a9e19e40ff816300f61694049414d86f602740298051009e1db439880f908b211943b1875b0a9e07fc34d81f30b3d04360748a6681231c9404e80510026001c16d83fb0cfa03d412383bf01d2024439940f780a60144027837b0b26043407b814d0e6103de1bd829300a601440278b6d01ee053607c85791561043604e8053009e0fcc1f782430a6e07fc0ec890681ef182c2b586050b660f8c02887150b5e0ccc07b81f502d503de07b8ac7029a0432199c051009e038c074838902c6199a0fac3e300a2013c009800706a22a3c2b2833282d707d411f816a8b5f01540298051009e2ac459889db166a03dc0838351860a0d422c9c5930c9d15c6237872e81df0d34202406b813a001c033806b0ae1024e1e08537013a014c003806701de024c0ee861c8ae30904049456582c603d214ec3fd00aa014c37f858f0e820f1c1a782bd053a130c3ae43cd8e4a2e940a585710e6109e60278055066e0acc00b8007016609ec13c43658e760d7a0e2c051009e0714084883c85ff1174324427d85fe09f21a8c47b079a173c2b2805b04fa0d441b245a5842621822cfc9ab03462aba2c9c46f0c9915e60d189ac8ae31bfc3a0456f80aa014c20884d5089515a611a82370f59117e22f897108d623ca22fc45f08a623b2223c5070a1204dc2234563846a08dc3d340e191d22efc40c40bb81c202ea207c40f02de10c2297c3b906bd09de297846904ee11cc475452f8a5e1a1c47c452f88ca09da287c46f11a10e5e1cb831304b10a0614080fc88af0af422b45058a1e144449d45038542140c3f14231846e08c21adc50b05bf0d741ad802484c311a448b40cf819e14d41fd40fb81f6098451782df159d140e15083b71201137e3e687d90f9e0a8406844dd89460c7427084c30a760f1c17242ef8752100c262829c807b0bbc01e448b862a122a26cc52f076a0ecc3ec4147827e051c1de81208997141c22244bf897e24642558840897f12a4253882e85570d4c08882aa8373128c309417d837205f2258c1590e7d08c61a785290c3502a60ac8111015215c42b786070b162ef427d823080d31354034449588ba1f1a233c3b502220d3c2c9866e86eb037c5d6811a80ef1e0c24d8784806301dc1ba80311515116e2668824844b0f7c11240dd81ba040215fc4d5057d0abe20882ae88a30e9c435425b874e096a097c3a9025d10fe17f85a4887b12fc5dd41e183f2078221dc4ad0e9d10e625c872085730efc15c4423895e15e220dc4ad0995034628880d0880b144428142eb8a4e0baa1f6c2f50d990b8e1d782e287bb0d2c28286a906c10e461d783ec86470ffc202867a863f07f425a87e886330f742f7431184061942185c5110c350b561d5811105a90c1e1a78ae30722038c35b41758a2205d2180c3bf0ac50b261e8853a855f1354034849509662e0a0e6c50f0a2223320e2c1cd038a28a2155c2bd031e1092098c5cb0b8a18642e9813107d50a7e25789828537) (ReplayFast.packedGroup 6 0x233446987bf0936011c1d580a309f2092a022c01b00b201dc5c581f9096e0734016808b008a235c46f87c111b608dc1da849b0132235430c85d7089e2364267809b0d1613aa022c0450f960904028c78709622392022c051039a011203bc003045a07e425b84cd09d60cd419280a4808b02641d3834f045a070c013809d008a028c24d80770962238a051c02d0bfa07d41e3844f0136216c477840100b5011601680450f92080c28b840105ed027625b8237089e0fb43e340518f8a0904028408b803601645c581cd11161edc447808b0936009c449408b869e2e2c3da802d011605d43bf408b800602644468b8b0f6a08b401680531112009c40380a51582022c0e081710871026619881a68123006c154805880f70164120801a80e312a424d881c80df0e9c22880e9150101ae044812101aa019a02fc11108a2278433740598b1209da029c3c900a611ec55485b102521b1a029c12d026217aa028c8e109621e0a023c235046e20545c587be808b20145c587ae8037162400d402f82f6011c0bc401d85f6011421d401b803622f423488c48037006c0e6801d00a20164267809b00a600bc46d88c910ae0ecc10186fd177e205a017c00301360f1c267802d075200bc46786ed11a6215415e84010406145c2fa8353118e201c0528baf177e205425c8561017e10e42a181e2805f0ea404d83c7099e0d3c23488f7057a0e3c2e486fd0bd200ba02dc2030a2e1772029c4ad0822106c3968b8f00a60b3202cc05108d2117a028c1cd11ae23341d4805111d2016447384cf10b2080c37e80e080b30af424e834f11da00b4201851300b2130c42c82030bee17a423f81b10dfa206202cc2bd093a00b421285e70bba080c42c4051899a0144208809b083601563b38b8f00a7008c2d3405191da013622e88e6805f05a44104027800612b426684e7005e053c160401d911e221c445889704ca221c30f884e8037006c45e84651185006e00d801d08ca237200ec01b003a009c23288d0804f0af41d48265069e052c2db85b10bd2170c30686a1071d007600d804d08ca23d200dc04d054609dc02a857b039a2334474805311ae0af41a783a911d61bd4378802d037217fc30c864b170e162c2f185a90a8e175c0888113022a0f1c00d87c50a76239c261802700a210940da81b311c2101c00e83cb05c6137413380ab0131014e00188d7057a23ac37b802d046a08dc40c87c5044e216402988e700b20a54043405991d60cfc470831d16c5014e201851b00a5015644784651129014e262834f00361ac42f382290bb9014600186f7052a08140b08343017e0ad2026c589009a013e04b8559171e0aba023c259072e1702022c4170ecd00be2568758805b14a40168589112d00b600185290a4a224c293888b005a12b43648319175e1d62016c529112a00b428f85290a4e222c1dc8386805b14944498537095e118444740278a76130c1174017800603cc38940038006089c2918002802b13f41524013869a0c2a003c189097a077a001c00309ca000c00a802d0d462db430285b3004e06dc00b8341005a090437383b3000e01ac1b580e908a20d9c37786f30772072a003c3b30026001c07180f506ce0f040e586f2804f000c1f18386802f11bc37c40158c6e000e00183690299000e00a87310c9e01ec0db86ff0e4a1d04001867d09621b8a001c0150e6201ec36280030786009c2db85b10b6616a42a385850ba6005c01782f50ec6146c3a286e2805f1c4437f8741036e028c04e804f00260d143b6831d09460b9417083c7071614ec09084c3137a06ac2704017804e16cc2e980150e22193c03d81b70e621c943628003074614d4051809d04be09943ad80630ec6064400b83450eda0b941c883c70351009e00a87110c9e01ec0db87310e4a1bfc3a086c500060e8c29a80a3013a014c028804f079a11ec12f82650eb6018c3b18191002e0d143b6831d13c6041c55c40178146005c37f82cd0e221c942418423053a1da200ac003074601ec0db805500a2013c00a86410c5e1bfc28b863d0c862db430285b30296097c01383c30c7211bc132864d0c8e0f741bc82b3078e0c6c33440278c7a1bfc32181b70b6611ec149814b005e17142be834f0c5e145c28683a30c520f1416b8633040608dc12581110536107c2f5823305620f2c23c8150802b01ec02383830146005c001802707860b3403d81b7074614d402286ab0d5e1a9c037805f078e016c29d84c30442163c1a783c30d4e0e8c29a801500b2090c10a80e303aa0d8c29084930b6e13dc35e85e9093a2b7a037c5d30baa16cc303825704be099435c80630d69005629a8053009e0054110823b00b2084c09e81e700de1a040dd81c480b3004c0a3805913ee03da02fc3e90e9a0bd435c404596da182c2eb804500b70e8c0aa813b07d60f1c110823d042d0116022846f0e460bd422e871e808b011422e873905ea050a022cb6d0c0a16cc30185170a1a149c23d834f0296038c2c285b307860e8c29a8013024204fc02c80450a8a0a6c10086cb13ee099436c404584be0ff40b58191008a09942ec86eb08e90116385856f00c61104386402780f606dc286800307460a4c04e80450026001c0b380f5078a0e3416b80a90a2e2db430286030b661614013866b0cc6189432c847b069e052c07580e5053605ac0b682490322))))) (q (q (q (ReplayFast.packedGroup 6 0x66c22a81f5075a0ed43f841f592660ec43f041678a5614c4150816709bd05b60fa816c845f11743fd41fb88d221e20f5c327067201620e4c2870391078618687508393036c415419b83361f8c1d8893483370eb41da87f2831f1a5c0e2417589b616aa0b8c45d10f905b648083b70fc503362848137099502be19d8329019902ae057802d0156027c19d8170815702bc25c802d0d0602aa0a6c4b903360782055c0ab015d03360048058815712e400480ab019a13a20a1c403062d02be016808b096a1a0c004831f00b1022e01680af01160cdc00482db0a720f5c067c0a309d9022e0a180af019e0aa42a88469039205d4045823502d9033e294852511560912057c02d029a063c19b80af047613b429c80ce831f0cdc34183d709a614d40c783fa815f0024057416b922202be07080ae829b050c0b581eb03f615440e48529011608dc0a6408b8d2a13e428b85130cbe022c2b9887683f700b428f80b3001207f405e838283d711a43dc41cb8a0e0824105801909050726234845d115105ae234816a83670d5417986268353099420241a3842a086c07980b0802f005c0588216831f08fc2764153842a085c00581c88287050c016414d846a11a43d44143801204b6267816109da08ec05187d102a5039e104812c811711a442f405b850a0f82026c7b9029a24c2016c0e70366016c23980e7009a006c0e583a3028607ac0fd845d0a2e00b440d808b1121050e1e181cb003504f6101813c80b71174239823300b6039c0fd8495035201340a183b70a2e001202dc22f096a2ddc073804d08e6117402d802d10b6068c0a185d0809b12e402681890ede198428389f70082063c20642458a521494458423381ce11744774231898618420a8c51702a100162868bbd000a1812117c0e7009907ee22e885a83d707ac409849d103907ae24f84ab1181019603281ea82ab1fac1d487d482970eac48440e782aa153c073814b08e6143a0a5c46f01ce11cc42e81550a2e102440f81fb005a2ef430285b30296230c1d9822f0d29052e25d88271776097c0a588dc845f08d444a422d89762eea114c809046a2142110c35900e108162948525116d08061ea82b900b107ee0fd88f5093e207a0fdc499094a20720fac3b507661f5a073c1550012039a0f7c203027500c6004803080530e6c01484d7059907a606b80f483bf117449e41b588ba077c0da41d988ba07644bc849d1239079e1ea83fa83c71294251882883bf1264252884283b31264251891a839b073449a83af120107361d6868c838b052c1b083b31215070e25e87028373117442241b788de117449e83ad12cd06d64bc849f108906ce239851f052e117447841ab8be610ca0d4c45d117d068e477849f1035001629285990fea127c00240eb80120064075842e82eb068c22e81748347068c1d9845d121d068e22e8932833714cc0f1418f834e0b9c0e5418d8ee21e2403f877682f70d342b94175875a0ebc47f4171801212e405584ee801f008c007818c82db117441d416b88ba2582026c46908e601320b3c3a90fb5033e00480a300b20594067416186520cec02c4157801e2c120aac4730035054e268828508910546292869481ab035408f414f9776255a0a6c7b9076a1fba0a3c35701ed04fe06a80f480b7016c09f87be82871f1c11c881a827f016c1d888ca827706c409d40a18792028200ec4cd095a007209ec1b107f100be0888353005d04ee15e83530222138c1c9402f831e05a200ec02f003904c61ef8290825b003410c40bd900e016204ac0bd0129000e001835a8253000c16f411580060912089c003033503f6001820481ef000c20940838006020a076c0030e3903ae001861481cf000c3a540e580061d52070c0030e8d03360018742818f000c38b40bf80061c6a058c0030e1d021e0018086815f000c369401980060062055c00303f502a600182a6814b000c5cf40a380062eba038c0031719016600180a4804b000c012405180062dba018c4b907d9006e028805900360c6401883bb00e20d541ed845b0136024604883a109e602761678379004203fa038c01b00620ee41c0403180a2016400d80310036016402880710702000c18c83d1056e026c0488077096e0cc418080c709dd024608d835d06e901de1e883210dd20e72028c05900360aa403b838107b60142018c3db013600c2045c2350d2901ee1de8a7680ef000c1e882b705b60cf419580a480e3009c02c405b876a0eb43e1405186aa14ec38083bd05e614dc07f848709e60de2023c003052a0292022c4b71775006e2c480030036016425b81cd005a011402888c9110e1bb44668815008e12a412088cb0d6618642e58b890f7e16344638807014a0cd40fe84eb0986133446781b103dd0146022801b00b2073401680770122158c03d85a300a2235c46f8817095217f43038b6d10ad0146048807b0b46073400d8059008a01dc02d80510f95016e2b1808b00e2016a04cc507041206ec21d4071869e026401380708133009c051405b869e158c01687a7095217f42cb87af083a016a045c56310321f14045849f004e23a2045c6f710b2145c10186f50de20d3c25b82d7005a08c42cb8b8501da039c124832307da239a03bc02d111e222c44b880d074e12a415487b504721744427404580b2006c0e68b8b00ee011446788c9110e) (ReplayFast.packedGroup 6 0x62406340658782155c03282da8077006c0b3802b007604640b183c10dba10b421384af00ce01e40a0406782ce083c34c8272807700ac00d816700ce04640b183c10dba050423b84af00f2083401d842905b60dbc28540798432023456d4067803600ac03c80f101e500ae00d822702ce0e1c01581630782079a015c22704ee089c0b3838700f200aa01dc2130076019a00dc23b003501961e980a28037006c113806503da0e1a032c2270036059c13b8079096e06d427740258a161a64110401b847a06e40b3820d00f2089c00d818b030a009404580a504f6032c07f8ba306ee0192065c01b014a09ec0b381b9041a04640c58079030a009404583d503ce05d429a822504a20de2052c1190372006c0b3820d031601e40c28025011600ac2d5830f02e9022e20584af0d4900ae19e80bc803706e408c8227029a006c0c18277028e069a00dc14d0372084c0b3811904e217cc1068079044e002c007855b01fe00ac2608115003500ae4328535005613b406580a507f500ae184802b00360484045810b11fa11ac083818c822b167408a414d8232089c0db8276828f0cf40e0814c824f0614012c4090049019603281708217049c3fc846b0f95042625684ee804b118c0a38024820f0424083810b1546067c5524109821229f40cf8a78821317ec084819f14cd06e6073819310c106de2568864836b0cd405e4119844e0e1a08ac0650232071a079c0f3042604520d5c18904ed03ee07d87d9113220bc48681b102222a6a0b8c00302e104e60eb813883371dcc3b884610ee9010602081e8831f038c10786d082ef019400d4171852e23e2021c0410086086a0b7c033006a086a0b3c5890709056e07c887a82b324a407c886882ab06c44194151876a0e9c3f6412382a201362c4815b0b1205541bd804d100225fc19788b90f4625ac0ac89430a2214a411b84b102462574002892282b725fc22c897a80bf08dc02f41558b12254440087a3128602b444185b10b0a0c4445c41518b1223dc238897e815707c40c480ab0435053e15e811103620baa09ac52d02cd02de2af8189026627dc2838209003202da063c55f097a10c42838693018d0466112828e802b0adc00a40db8a1a141206bc52905a902fe05f81a2815701040ad4005877600141c3408d805613cc04640638a12037c1904005850e0d5406d4003815600140a8800300c612f40c48431086e141c12f89f701c611bc0b881df0a2e0552031c1510a9e000e00280ab000605b411a802d88de22ca001c02d02a206741238009023204d408c80ab08de00b40a8819d048e001411485170006061433b821904be038c0aa8831046a2272001c15108120024001802d02a203dc05580050452145c5de86030b7618142d984850812002406b818f04be018a06bc0d71259046623780050156053a031c063023202ec0124119890a1024028811882db11bc0dc41198506046412e40d78f1a24d43488926817714d428580d701750556298841482a302ac0a8846f03f50546055851f0d1202ac237824d02a211a40558b6d0c06092c2c283111159054601680ab000a11bc5b6860508d20a1c28b850d115a08d411b883f033624e40aa815112ad055622385b308f60d3c071829b04320ff40c1867e82a30f6c0d9414f829e1eec11a87aa829f08dc11c880e8233102416881ab062a112207ec18501cd03de0c98176800b11bc002408d879e06ca00ac3d1052a03f2002c005015600b4004851f002a092434481fb0466145c292814f048a0eb45b681510d2a125c3158469011a0be41a5834d069e092c4ab82870232111c28580f70106061c10c414f815600b40a7837b049505461198525015607ec28b82a30c7e09820a7c0ab049a07ec016800516da180c2dd8517069a03e41b683c7029e0cb416d414f8466149405582a30a2a098200ac0ab005a0054242814f039a02ac0da854f040a1a540558205005a143427b8517040e2204404885104621a120a7c02d002a0014004819d048e04d200ac0ab03be05c400a85170a4a06d40a781b70d29053e00a8525015605c428b81b50d2a0ecc0f680d0826b1024285805107820dec0b181eb16e20d92028c02304aa0142068c45d12390056055845d12f100160a781b5015600b40028135002a1ffc0aa8525090a05b434a40158156001409a814f036a03440a881df076a03a417e801517790546002814f036a00b424280ab02da04d4102869481a3053c0da80ab005a1e843c681f50a4a0ed40688791009b05dc0c9816f01cd00160a781b50156013400287b102a21ffa002c14f036a02ac002887310ce22043bd852501d2185a0dac0ab005a095c0ec81b503120a3212bc4850a9e171a002c5170156013400281df03ea2db40748695002b005430240058a2e02ac026814f005a12142a7825716da001434a8605128213f42d986ac84af145c05580050f41092e234894a829f02ac125819b0492093405581fb0a2e03a40558b6d089a18142d9836306ce13f434a8497054610840a7424b8156092a126c4690f31092e0cd83b5049311a449c4247801208ba0cec18b033909162348962846702ac2348972845f111c14180b082ab11bc117414b82aa0edc0a541f588ba1e720cdc4690fed036e1ed80db1515059e1508167076e0eac47d404d815600b42a081f503361214230804c83eb)) (q (ReplayFast.packedGroup 6 0x14c0528011024a0172031c00f12761fe44b8894d10f61e6c0c88203015a04a42d885850445012645a8453115d01060c482c4806f0124348402f802e002434484cd02c21582005c00b0705003e007886d0a3221fa007c51b0a3a253a005c03700160904344400b800200dc005816b0d11002e005806300e201b401b80410a121234105820f020200bc0078077008212fc03c80db005602540c085df0bc216e42c18451007d01c6001806d801600dc04c8688806f002c1058209002e00040e580190156062c038803703da08b40368149013e023c04940378706035403c80d30016018c00b800103960464055855b01be037410880370245035600180d38016000410580170412006421140ab8016082c00b8209000200642838432807f20cc0648555120500862578002801b12bc207819480170e0c005800d02a5002e006800b042a00fc09f80f50042036419040218016035400b8001001a08540c2813903da17cc07180d302ae02ac169818d0b8e000c03c84d9028e046401081228157102c257816f02a2122c014400d801a0e0a03bc453108d00e60838959115e04443fc400d801a002c00b8039048203ac07980fe805706040158142809b1fb403f890c808301e40a58154807729640b44039801a1a22015c45304e900361c1800b042607b400b8041001a0cdc11d827a801b00340ca8157002e00e406980e30b8e2a1403b813505a6000c0a38079009a0464010c10d007602ac01080950f5900860108847102220d441b882f08060452010c609007601e41b881f3004206c407d85b7015a00ac43686df030503ee2c085e903a2045c0b8407787a20ee403b839d062a0b22020c40b00820a7a07cc45d03c5025604587ed0fb21f9c3de87fd0f66200436a82bd0a32060a010c8b510a6229444c88b903220af403f8b2f012a294a005c2170012002c0108017070603ae1e883b9066e08f41fd40c7872a14ea010c6890012002c10c8113070608b400b83d10772183c1908399085a12bc129811b00420c2439d8b990565002e10c801701d6061c0cc800b0705003e07c87948017002c08f810101b6003c063808b00f22c2c12083370ab612fc07982d9037e055401782d301f21b540cd810d01f610042ba8453057a22d443f813d108d066e229897a8333005c0c6c31f096a1a0c02c406580ca250a0c3c383048203cc0014183880604f20bdc027000503ae1c180eb0d1104ae095879a81d708640f6855b01d6040c00180790246046408e8037806e00ee3ba879f0f021df43ca803b0ef100de0558175006e05de22c884682eb11643fe403781d2116401b817180fe247a09dc2bd08b2247a086c07909f604ec28c851b10d903e607c892e81d707b410c818b030a005c2578b070052008407540f990e2256c4a487ed032203e4086416f83760e6a0b3c9450066080c28e815b869a1004202406f822201ba0acc32f09360dfa052c08b00e6029207fc157001a03fa01dc203022200ea09dc13b116900ce019892482ab24644ba88af0ff221ec4ac884103de253209dc7fd129e256c48f813b108d019649f840300c905465838492829b13cc0d941478a22051c3c7412b8efa1e04101812a828f1444497894302b2240c15e8980828709fc17683ff12f504ae3be878b0f3e1e4c3c7851b07fe0d340d4412982b6253208cc97f124a22144a9884d1006140c4af81ef1175045626282aa821714a429288b8820f25944ac894d0f3616fc43d40ff883211b200ec4cd08b60072079c4cd003b007429d4035806a211a076c8a5113e06bc45040e59176200c44287a5128a017c4af40c99286055444f40c1818203244bb4043882e066402140cb926e251418e8902819312842538924818f054449783ab0fc903164a1892302f62542061c8af10f625d410188af177e2102060c4a309422462036c0b1033201b2017c7a30eea1e4c3ca87810f361e2c017877881571f9444f8833120624bc0ac807f02222892052c6090615024e02c81e105860bc2046c3db104a04a441582cb091203b2045c5270a522292036c507008602c2032c7e5125e227c48182ab125101864a2895f092225da021c2c70ad900d63fe879f127e256c11c8092806709944a2402b92b611ec49f401b900625144af88bb0f4a12c44b6401782ce005c264816f006a00cc39a8061044e086406080c3018a141c0f38535086a219413b40178056059c045801b0b420f042a5806500da2de400b81f708ee0394144808d008501b62a585a100ca0f040b181ff0192079a00bc1a30306061c00b403b898a050a015c08b0036059c01d802b00da090c0b280bc805700ac01dc08b02ce0df401d81ab0036029401d85f30df5029600080a50ca6006c10b820b0a0e142401d81d50116059c0eb837d01be08fc0ff839f019216ac1ea820103ce03fc29a838906f22e3c24984db051601c4095819a814b00ec000808b0036059c108803f0ca6054c0f681270ea6108c0ba408d86860c3c2d5403b811600ec00d816706fa02ac13b403b8036085428385090436022c0b3837d0002023412185ad0bda00ec2198276811b006c10a85070436022c0b3837d047e07fc06481e7008214d40e782768117006c291838680f315a413787bc80db01b4000404384e205da01dc043049d00ae0fe816703f2000405e401b8076006c040802a80cf) (ReplayFast.packedGroup 6 0x229445c831d057a191427088a10be2008c2d9818e8037144439540138036004c442401b8c76006c0bb884c8037022c012897f128a25f449288bb0036257a012c62308b207cc45a895b12f6247c49f8235027606c4288859707e22dfc12f83fd02fd00760088025003a0e0a012c011002e009400f8688804b005c21182c504d62c1c0144023804a086200fc06f00450046002854b0022007c14a8086803f001436e83c102c600b2008c0050dba125c00b837b0782058c0048039078e0044429886310d221c4405886d046a007c44181b1057a04bc12d85c90b9a038c2f48595028211fc08783f4803f001400b837b0dba12bc256801e8023001400b803907ae152c0088539014615fa008c0050012058c1e080170a960dec01c83c7007a040c36e808b007e130434e8147008210240ce805d0a16014400840418406180436d800f0082010c0228047080617d415e84591249011e4a781af0f3d01163d181af12a1010e4af845912b501064978945127e240c1778942807f001400b837b0dba12bc00fc01f0d1100f607687808073152c0f582da8013001400483c3010a000a01ac0a900d60162013c4cf003203340b0808309da08ec10b4009804e002403780028013002401380170006008e3b5802307c100260048017000a1b742a5837b004e07ac14a8087003e130426780ce805b0ad40ee81db0172065c4304027801205ec34440098012013c001402184562e0200cc53b0ce2016c22140118a161b7401c80bb06bd00260018021000a00242c8800d000e009c00c801108de05b4294823508ba174443e4019804e00b2003c40b002e001c0998189016e0a7c107817d0031008600280210db9006e201834f057a146c288813c802303e4008400b89ea1d92002c0050016201c00d835507b62c8422d809b002e02f4022831f0121006e0058005100e006c2678823002e02f405186be803700144118017000a002c05e81fd0166001400580bd03fa005c19d8109063e036c01c8197100e0b441e283470aa2006c01a8079008e01a41ff8077005606042ed85e10bc6160c01e803f0fb205a4400403f86e200fc021834f040615da01ec95d009a074a01ac005001602f40fe801706760424001401b8006226445a88530f7a229445c88af102201fc15e81910302294c2ad8b16800b002c00b801b050e00e401e8485000a025c001808c8037002c01e80530072005c344828d008206240018371003618c422c803480a70a64029404380be21d2020c017007a09b400580090816010414f8043031602c4012403d802e002c01e80630072019403a808d803601c4232806980d21fe203ac131050e0d541ed876b013a0722037c017050e104426a87dd0ed501a64b28959127612c43cd4065802e002c0318287012e000a031c03d0d11017e43884b10ef9011e4ad879f127e1ff42588968807b005c005803901fa03dc0ca8009007a014c0e083c5023a14dc23b8497008e017c4be897f12be213444288bb100606440888a7080bf01e4310808f08b205d448f895b12f6053c4234055869e04f2029c35507b6209426d8225062a1f4a023c00b00720024001803d802e12bc2058537078a0d5428582090416037c046801903160a7a01cc37b002d004e22c887e802305b425580d08017002c01e8031007a002c02f80110a9e01c411b880308ca1fe2008c05f008e02d4008803d0016153c21e8039021601c4029801312ee22140b3895280271194060801280a703144ba40398966135403280688023011c02f803d0016004402982371006153c232803880a7002c01e805f008e0044300854f01b600e402a815900a61004232895f110a200c4a9896d0a3a0282029c80112a22574029896a80ab12cc034876b06260f82008c54f0021011e0058055056e011c00b833900c50156005803d16f201542a7805f00e201bc232895f100625144bf89250222115a038c8bb08ca22ba037c00b023a00f402a829516f20b442a7805f12ea1fe44ac891902220af4081879b02522a7a032c0c70a6d01565bc8411096613543b580690c1e015202fc03d0016000c20884b309aa123c0b98558807b002c00b8001025a00f2009c0b512761fe44a6879b01d2004a01ec03d070501760ce822e807b002c000801703d6018c01e805d01ca1194457893b0ff221ec4ac805f0f350176005800100b9018e39d8165008d00f601e800280bb017400b840903d60a5429c80e107f614d407e842f0326029c0d6405d8812111407e8192807b005c005841109aa1dac00f802307c2069401e8635072e04dc2ac403d83762c1c073402389aa104401e401f89aa1dac2088017052a0f4400f80230506169a029c3c901ad007e20882bf037605e400f835e807b0a1418982af0895002e0058053002e01941a381f9074600f4038810b0092018c059800f00ba080c0cd840108a6253c49f827501dd00f60fc84b9002e062418f81c3007a10da032c38300e2014c0058b7902461a24047873709b2042c25e818901fa183c0f2860100ea0194007806f08060254049886c812b100c101868f080901be3fe879f12b608dc03740658e6e24fc4a284c500c9024e3d9888510c60454438408f916a116445d407180a6000a036c87b00bb114c43f40538016009c02086888023022c06d85a30f7a229445088af114e227c45d83c90942))) (q (q (ReplayFast.packedGroup 4 0x161c2e985f1072213840d0821f043a13dc082842506e611ea00ec5c50bca1664010866480371b5c49d40198a3a00da006c0050026019c00b8689015e069a003c011002e007c0028013005e157c2a7800d000d004e00480110c4600740098019105e20cc41b884b10820d3c15e826506c2119422985b1109a211c2e1866c8033004c00e80050022000400480170032009c31d808b0092008c012801b123e114c48c401b81b60af400d887b12e224ec201851b00a9009636189588047066c4ba401b807600aa00cc01912fe25dc019818100c1006606d862308ca030a009c009003a18ec00880010c46022c00b8199002610240ce805d037a0064285807d0696006c408815d105e20cc41c883710960af43228835024e118c01186770242038c1568af5061608ac5a8401b800a000400b8009002200740cc8013081201742858051017e0064261863b0c46006c4bf8945124a22ec4af81b1057a12042f383830b6a063c011401b802e00240088005000200740cc80130812006402e850b00a202fc1a584c30c76188c04581f3004a08d400d8029005a16f42f884e101961e5c18e830b10c6038c3488023120900b62f285990a2213c44a180c908f900a6486892f063a14445cd401b846a188c4898955126e25ac15e801a804b188c44c88a7113e) (ReplayFast.packedGroup 3 0x29dc34484af04c50026003800507a200e400b40078012022c002800705520f0c0408b8b010a18c4000800d002201cc06d80130c0201c400d86bb003a100423287a512da221400c895280371e6c4b2887b12b221044a682350aa61a4200cc2030031004e09880590a92057c044812101e2015a008c163052a00d2006c005000e002e15480810d11001e009800d0062001400880130012001c033808b00e2006c005801d003e1194492401f8d760d3c3118265057a11940e284570b6e17a41ec822b0ae50076232897e8017006c06d800b0c461e6c4b2887b12b224644ba8977063a080c1a782bd098e0f1c29d84c3003a)) (q (ReplayFast.packedGroup 2 0xc003800507060adc1c2800983d60052001c005000e002400180110026042c0068145009204ac011806d001e080c00c897104ea253c0ad893e8033114c0c8840301b624ec4a68129069a1d22009c011000a001c03d86888023001400383bd0a6e00242578383001b1c241ed814c8007001400383bd0006) (q (ReplayFast.packedGroup 1 0xa641ed8005055206cc00b853b050e136a000c003000e10f40058005000e005c00080090705002e002800b0007001c0028003001e0f6c3b5800c801f) (ReplayFast.packedGroup 0 0xb12001c00180010096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17226 : (runProg 6 (evenMask 217) (s17226,get4 s17226 0) p17226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s17226 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,Z6863,Z1235,Z1235⟩,(R u57 Z2512 57),Z3854⟩,⟨⟨Z268,(R Z5503 u91 91),Z268,Z268⟩,⟨Z1790,Z7076,Z1790,Z1790⟩,Z2743,(R Z4194 u91 91)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5714 u106 106),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u7 Z1986 7),Z7417,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57),Z4520⟩,⟨⟨(R u20 Z877 20),Z6209,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u108 (R (R Z2290 u76 76) u106 106) 108),Z3531,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6898,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u52 Z2572 52),Z3881⟩,⟨⟨(R u71 Z326 71),(R Z5557 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1831,Z7183,Z1831,Z1831⟩,(R u62 Z2783 62),(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5747,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2053,(R Z7525 u28 28),Z2053,Z2053⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4576 u106 106)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z6741,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,(R Z2347 u125 125),Z3645,(R Z4898 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5301,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1649 96),Z6934,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2651,(R Z4014 u76 76)⟩,⟨⟨(R u71 Z365 71),Z5659,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1894,Z7232,Z1894,Z1894⟩,Z2821,(R Z4358 u91 91)⟩,⟨⟨(R Z701 u94 94),(R Z5783 u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2078,Z7615,Z2078,Z2078⟩,Z3319,Z4642⟩,⟨⟨(R (R Z1075 u87 87) u93 93),Z6780,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,(R u126 Z2390 126),Z3722,Z4994⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5461 u91 91),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1723,Z7022,Z1723,Z1723⟩,(R u52 Z2677 52),Z4080⟩,⟨⟨(R u65 Z431 65),Z5687,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1945,Z7314,Z1945,Z1945⟩,(R Z2902 u64 64),(R Z4412 u93 93)⟩,⟨⟨Z799,Z5838,Z799,Z799⟩,⟨(R Z2157 u44 44),(R Z7751 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3415,Z4698⟩,⟨⟨(R Z1124 u94 94),Z6812,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2449 u79 79),Z3783,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5219 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6869,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨Z288,(R Z5523 u93 93),Z288,Z288⟩,⟨Z1802,Z7104,Z1802,Z1802⟩,Z2757,Z4212⟩,⟨⟨Z551,Z5726,Z551,Z551⟩,⟨(R u71 Z2007 71),(R Z7446 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2963 121),Z4532⟩,⟨⟨(R u90 Z908 90),Z6716,(R u90 Z908 90),(R u90 Z908 90)⟩,Z2295,Z3579,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1453,Z6905,Z1453,Z1453⟩,Z2593,(R Z3974 u76 76)⟩,⟨⟨(R u7 Z336 7),(R Z5572 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1848,Z7196,Z1848,Z1848⟩,(R u62 Z2790 62),(R Z4328 u91 91)⟩,⟨⟨Z655,(R Z5759 u106 106),Z655,Z655⟩,⟨Z2062,(R Z7568 u28 28),Z2062,Z2062⟩,(R u62 (R u57 Z3131 57) 62),Z4590⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z6751,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,(R u62 Z2356 62),Z3675,Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5307,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1669 1),Z6947,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R Z2664 u116 116) u123 123),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z5664 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1905,Z7266,Z1905,Z1905⟩,Z2848,(R Z4376 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5794,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2082,Z7635,Z2082,Z2082⟩,Z3337,Z4654⟩,⟨⟨Z1082,Z6786,Z1082,Z1082⟩,Z2402,Z3738,Z4998⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5471 u91 91) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1735,Z7042,Z1735,Z1735⟩,(R u52 (R u20 Z2681 20) 52),Z4088⟩,⟨⟨Z453,Z5694,Z453,Z453⟩,⟨Z1962,(R Z7333 u28 28),Z1962,Z1962⟩,(R (R Z2926 u116 116) u128 128),Z4472⟩,⟨⟨(R u1 Z817 1),Z5845,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2189,Z3430,Z4714⟩,⟨⟨(R u7 Z1132 7),Z6822,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2475 u44 44) u64 64),Z3806,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5233 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1322 90),Z6888,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u121 Z2544 121),Z3868⟩,⟨⟨Z295,(R Z5527 u93 93),Z295,Z295⟩,⟨Z1817,Z7145,Z1817,Z1817⟩,(R Z2769 u125 125),Z4228⟩,⟨⟨Z609,Z5735,Z609,Z609⟩,⟨(R u71 Z2016 71),Z7489,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4546⟩,⟨⟨(R u20 Z926 20),Z6720,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2318,Z3594,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5274 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1470 u31 31),Z6912,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R (R Z2608 u116 116) u122 122),(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R u7 Z341 7),(R Z5577 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u108 Z1862 108),(R Z7217 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z2806 126),(R Z4340 u91 91)⟩,⟨⟨Z664,(R Z5768 u106 106),Z664,Z664⟩,⟨Z2070,(R Z7590 u28 28),Z2070,Z2070⟩,(R u62 Z3193 62),Z4614⟩,⟨⟨Z1032,Z6757,Z1032,Z1032⟩,(R u62 Z2364 62),Z3707,(R Z4963 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5428 u91 91) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1694 65),Z6964,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2669 52),(R Z4044 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5669 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1921,Z7294,Z1921,Z1921⟩,Z2857,(R (R Z4384 u93 93) u106 106)⟩,⟨⟨(R u7 Z720 7),Z5812,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2091 57),Z7673,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372,Z4668⟩,⟨⟨Z1100,Z6795,Z1100,Z1100⟩,(R u127 Z2430 127),Z3756,Z5004⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5486 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1759 u106 106),Z7055,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u52 (R u20 Z2685 20) 52),Z4100⟩,⟨⟨(R u90 Z472 90),Z5699,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1972,(R Z7357 u28 28),Z1972,Z1972⟩,(R u57 Z2935 57),Z4489⟩,⟨⟨(R u65 Z843 65),Z5855,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2217 108),Z3454,(R Z4745 u76 76)⟩,⟨⟨(R u20 Z1194 20),Z6833,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R u108 Z2485 108),Z3827,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6893,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2556,Z3876⟩,⟨⟨(R u7 Z317 7),(R Z5540 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u52 Z1824 52),Z7174,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2774 62),Z4244⟩,⟨⟨Z632,Z5741,Z632,Z632⟩,⟨(R u71 Z2023 71),Z7501,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57),(R Z4558 u106 106)⟩,⟨⟨(R u20 Z971 20),Z6735,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2342 u125 125),Z3620,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1520 62),Z6921,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2613,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z361 71),(R Z5582 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1876,Z7222,Z1876,Z1876⟩,(R u126 Z2813 126),(R Z4350 u91 91)⟩,⟨⟨Z689,(R Z5776 u106 106),Z689,Z689⟩,⟨Z2074,Z7606,Z2074,Z2074⟩,(R u127 (R u95 Z3257 95) 127),Z4630⟩,⟨⟨Z1056,Z6767,Z1056,Z1056⟩,(R u126 Z2377 126),Z3713,(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z5448 u91 91),Z163,Z163⟩,⟨(R u65 Z1703 65),Z6986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u20 Z2673 20) 52),(R Z4066 u93 93)⟩,⟨⟨(R u65 Z422 65),Z5682,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1925,Z7300,Z1925,Z1925⟩,(R u127 Z2868 127),(R Z4398 u93 93)⟩,⟨⟨Z771,Z5826,Z771,Z771⟩,⟨(R u121 Z2125 121),Z7712,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382,Z4684⟩,⟨⟨Z1115,Z6807,Z1115,Z1115⟩,Z2438,Z3763,Z5010⟩⟩,⟨⟨⟨Z263,(R Z5496 u91 91),Z263,Z263⟩,⟨(R Z1763 u106 106),Z7069,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2726,Z4110⟩,⟨⟨Z503,Z5705,Z503,Z503⟩,⟨Z1976,Z7399,Z1976,Z1976⟩,(R u57 Z2940 57),Z4502⟩,⟨⟨(R u65 Z854 65),Z5863,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2241 u123 123),Z3472,(R Z4782 u76 76)⟩,⟨⟨(R u96 Z1223 96),(R Z6845 u28 28),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u108 Z2498 108),Z3835,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5054,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1248 57),Z6864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2518 57),Z3858⟩,⟨⟨Z269,(R Z5504 u91 91),Z269,Z269⟩,⟨Z1794,Z7096,Z1794,Z1794⟩,Z2744,(R Z4196 u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5715 u106 106),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u7 Z1992 7),Z7420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2948 57),Z4524⟩,⟨⟨(R u90 Z895 90),Z6245,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u108 (R (R Z2291 u76 76) u106 106) 108),Z3534,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5258 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),Z6900,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u52 Z2576 52),Z3898⟩,⟨⟨(R u71 Z329 71),(R Z5562 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 Z1834 52),Z7189,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2786 62),(R Z4322 u91 91)⟩,⟨⟨Z652,Z5748,Z652,Z652⟩,⟨Z2055,Z7539,Z2055,Z2055⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z4578 u106 106)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z6743,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,Z2348,Z3647,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5303,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6936 u28 28),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R (R Z2660 u116 116) u123 123),(R Z4018 u76 76)⟩,⟨⟨(R u71 Z366 71),Z5660,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1898,(R Z7249 u28 28),Z1898,Z1898⟩,Z2825,(R Z4360 u91 91)⟩,⟨⟨(R Z702 u94 94),(R Z5784 u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2079,Z7618,Z2079,Z2079⟩,Z3322,Z4644⟩,⟨⟨Z1076,Z6782,Z1076,Z1076⟩,(R u126 Z2394 126),Z3733,Z4995⟩⟩,⟨⟨⟨Z194,(R Z5462 u91 91),Z194,Z194⟩,⟨Z1726,Z7037,Z1726,Z1726⟩,(R u52 Z2678 52),(R Z4082 u106 106)⟩,⟨⟨Z440,Z5689,Z440,Z440⟩,⟨Z1948,Z7320,Z1948,Z1948⟩,Z2907,(R Z4414 u93 93)⟩,⟨⟨(R u96 Z800 96),Z5840,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z2159 u44 44),(R Z7754 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3422,Z4702⟩,⟨⟨(R Z1126 u94 94),Z6813,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2454,Z3801,(R Z5018 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5220 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6884,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u121 Z2538 121),Z3863⟩,⟨⟨Z289,(R Z5524 u93 93),Z289,Z289⟩,⟨Z1805,Z7112,Z1805,Z1805⟩,Z2761,(R Z4216 u106 106)⟩,⟨⟨Z557,Z5729,Z557,Z557⟩,⟨(R u71 Z2010 71),(R Z7447 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4534⟩,⟨⟨(R u90 Z910 90),Z6717,(R u90 Z910 90),(R u90 Z910 90)⟩,Z2310,Z3589,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5264,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1455,Z6906,Z1455,Z1455⟩,Z2596,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z5573 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u108 Z1853 108),Z7203,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u62 Z2792 62),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z657,(R Z5761 u106 106),Z657,Z657⟩,⟨Z2064,Z7572,Z2064,Z2064⟩,(R u62 Z3182 62),Z4592⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z6753,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R u62 Z2358 62),Z3677,Z4934⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1672 1),Z6948,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2665 u123 123),(R Z4036 u76 76)⟩,⟨⟨Z386,(R Z5665 u106 106),Z386,Z386⟩,⟨Z1914,Z7267,Z1914,Z1914⟩,Z2852,(R Z4378 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5804,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2083,Z7637,Z2083,Z2083⟩,Z3339,Z4660⟩,⟨⟨Z1086,Z6787,Z1086,Z1086⟩,Z2403,Z3739,Z5000⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5478 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1741,(R Z7043 u28 28),Z1741,Z1741⟩,(R u52 (R u20 Z2682 20) 52),Z4090⟩,⟨⟨Z455,Z5695,Z455,Z455⟩,⟨Z1963,Z7347,Z1963,Z1963⟩,(R Z2928 u128 128),(R Z4474 u106 106)⟩,⟨⟨(R u1 Z823 1),Z5848,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2207,Z3437,Z4716⟩,⟨⟨(R u7 Z1135 7),Z6823,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2477 u44 44) u64 64),Z3823,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1328 90),Z6889,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u121 Z2547 121),Z3873⟩,⟨⟨Z296,(R Z5528 u93 93),Z296,Z296⟩,⟨Z1818,Z7153,Z1818,Z1818⟩,(R Z2770 u125 125),Z4232⟩,⟨⟨Z615,Z5736,Z615,Z615⟩,⟨(R u71 Z2018 71),Z7490,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),Z4548⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z6724,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,Z2320,Z3595,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5275 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1472,Z6918,Z1472,Z1472⟩,(R (R Z2610 u116 116) u122 122),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u7 Z342 7),(R Z5578 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1867 u116 116),Z7219,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z2807 126),(R Z4344 u91 91)⟩,⟨⟨Z675,(R Z5769 u106 106),Z675,Z675⟩,⟨Z2071,(R Z7591 u28 28),Z2071,Z2071⟩,(R (R u62 Z3194 62) u64 64),Z4616⟩,⟨⟨Z1038,Z6759,Z1038,Z1038⟩,(R u62 Z2365 62),Z3708,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5429 u91 91) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1698 65),Z6965,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u20 Z2670 20) 52),Z4056⟩,⟨⟨(R u65 Z415 65),(R Z5670 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1922,Z7295,Z1922,Z1922⟩,(R u127 Z2859 127),(R Z4388 u93 93)⟩,⟨⟨(R u7 Z723 7),Z5814,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),(R Z7690 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,Z4674⟩,⟨⟨Z1101,(R Z6796 u28 28),Z1101,Z1101⟩,Z2432,Z3759,Z5005⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5491 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1760 u106 106),Z7056,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u52 (R u20 Z2686 20) 52),Z4102⟩,⟨⟨(R u90 Z483 90),Z5700,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1973,(R Z7359 u28 28),Z1973,Z1973⟩,(R u57 Z2936 57),Z4490⟩,⟨⟨(R u65 Z849 65),Z5857,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u108 Z2220 108),Z3458,(R Z4748 u76 76)⟩,⟨⟨(R u20 Z1195 20),(R Z6840 u28 28),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u108 Z2487 108),Z3829,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5253,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6894,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2560,Z3877⟩,⟨⟨(R u71 Z318 71),(R (R Z5543 u93 93) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1825,Z7176,Z1825,Z1825⟩,(R u62 Z2777 62),Z4246⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5743,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z2030,Z7506,Z2030,Z2030⟩,(R u57 Z3033 57),(R Z4560 u106 106)⟩,⟨⟨(R u20 Z973 20),Z6737,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2344 u125 125),Z3632,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5298,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z6922 u28 28),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u52 Z2619 52),(R Z4008 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z5584 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1877,Z7224,Z1877,Z1877⟩,(R u126 Z2815 126),(R Z4352 u91 91)⟩,⟨⟨Z691,(R Z5777 u106 106),Z691,Z691⟩,⟨Z2075,Z7607,Z2075,Z2075⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4636⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z6772,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u126 Z2382 126),Z3716,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5449 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u65 Z1704 65),(R Z6993 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2674 52),(R Z4068 u93 93)⟩,⟨⟨(R u65 Z424 65),Z5683,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1928,Z7301,Z1928,Z1928⟩,(R Z2874 u87 87),(R Z4400 u93 93)⟩,⟨⟨(R Z779 u32 32),Z5830,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z2126 121),Z7718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384,Z4686⟩,⟨⟨Z1118,(R Z6808 u28 28),Z1118,Z1118⟩,(R u127 Z2439 127),Z3775,(R Z5013 u106 106)⟩⟩,⟨⟨⟨Z264,(R Z5497 u91 91),Z264,Z264⟩,⟨(R Z1764 u106 106),Z7070,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2735,Z4112⟩,⟨⟨Z514,(R Z5709 u106 106),Z514,Z514⟩,⟨Z1977,Z7400,Z1977,Z1977⟩,(R u57 Z2941 57),Z4506⟩,⟨⟨(R u65 Z856 65),Z5864,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 Z2273 108),Z3519,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨Z1224,Z6856,Z1224,Z1224⟩,(R Z2504 u128 128),Z3837,Z5048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5210 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1253 57),Z6866,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u57 Z2522 57),Z3859⟩,⟨⟨Z270,(R Z5506 u91 91),Z270,Z270⟩,⟨Z1797,Z7101,Z1797,Z1797⟩,Z2745,(R Z4200 u93 93)⟩,⟨⟨Z547,Z5723,Z547,Z547⟩,⟨(R u7 Z1995 7),Z7428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121),Z4528⟩,⟨⟨(R u90 Z899 90),Z6713,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u108 (R (R Z2292 u76 76) u106 106) 108),Z3572,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5261,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6901,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2585,Z3899⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5564 u93 93),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u52 Z1837 52),Z7191,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 Z2787 62),(R Z4324 u91 91)⟩,⟨⟨Z653,Z5750,Z653,Z653⟩,⟨Z2059,Z7541,Z2059,Z2059⟩,(R u62 (R u57 Z3129 57) 62),(R Z4582 u106 106)⟩,⟨⟨(R u20 Z982 20),Z6745,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u62 Z2351 62),Z3651,(R Z4901 u76 76)⟩⟩,⟨⟨⟨Z88,Z5304,Z88,Z88⟩,⟨(R u1 Z1663 1),Z6939,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2661 u116 116) u123 123),(R Z4020 u76 76)⟩,⟨⟨(R u71 Z367 71),Z5661,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1899,(R Z7250 u28 28),Z1899,Z1899⟩,Z2826,(R Z4362 u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z5786 u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2080,Z7620,Z2080,Z2080⟩,Z3323,Z4650⟩,⟨⟨Z1077,(R Z6783 u28 28),Z1077,Z1077⟩,(R Z2396 u106 106),Z3735,Z4996⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5468 u91 91) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1729,Z7038,Z1729,Z1729⟩,(R u52 (R u20 Z2679 20) 52),(R Z4084 u106 106)⟩,⟨⟨Z444,Z5691,Z444,Z444⟩,⟨Z1953,Z7326,Z1953,Z1953⟩,Z2920,(R Z4416 u93 93)⟩,⟨⟨(R u96 Z804 96),Z5841,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2160 u44 44),Z7798,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3425,Z4704⟩,⟨⟨(R Z1127 u94 94),Z6815,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2463,Z3803,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5223 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1316 90),Z6886,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u121 Z2541 121),Z3864⟩,⟨⟨Z293,(R Z5525 u93 93),Z293,Z293⟩,⟨Z1813,Z7122,Z1813,Z1813⟩,(R Z2766 u125 125),Z4220⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5730,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u71 Z2012 71),(R Z7450 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2966 57) 62),Z4538⟩,⟨⟨(R Z913 u84 84),Z6718,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2313,Z3591,(R (R Z4865 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5265,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1464,Z6909,Z1464,Z1464⟩,Z2605,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z338 7),(R Z5574 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u108 Z1855 108),Z7204,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 Z2800 126),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨Z658,(R Z5765 u106 106),Z658,Z658⟩,⟨Z2067,(R Z7578 u28 28),Z2067,Z2067⟩,(R u62 Z3191 62),Z4608⟩,⟨⟨Z1023,(R Z6754 u28 28),Z1023,Z1023⟩,(R u62 Z2360 62),Z3689,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z1674 1),Z6953,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u52 Z2667 52),(R Z4038 u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5666 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1919,Z7275,Z1919,Z1919⟩,(R u127 Z2853 127),(R Z4380 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5805,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2086 57),(R Z7646 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,Z4662⟩,⟨⟨Z1088,Z6793,Z1088,Z1088⟩,Z2423,Z3741,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5479 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1750,Z7047,Z1750,Z1750⟩,(R u52 Z2683 52),Z4092⟩,⟨⟨Z458,Z5696,Z458,Z458⟩,⟨Z1966,(R Z7354 u28 28),Z1966,Z1966⟩,(R (R Z2929 u116 116) u128 128),(R Z4476 u106 106)⟩,⟨⟨(R u1 Z827 1),Z5850,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2212 u44 44),Z3441,Z4722⟩,⟨⟨(R u7 Z1141 7),(R Z6829 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2480 u44 44) u64 64),Z3824,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5248 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6890,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u121 Z2548 121),Z3874⟩,⟨⟨Z297,(R Z5529 u93 93),Z297,Z297⟩,⟨Z1819,Z7155,Z1819,Z1819⟩,(R Z2771 u125 125),Z4236⟩,⟨⟨Z618,Z5739,Z618,Z618⟩,⟨(R u71 Z2019 71),(R Z7491 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57),(R Z4554 u106 106)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6732,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2323,Z3596,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5283,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 Z1509 62),Z6919,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2611 u122 122),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u7 Z343 7),(R Z5579 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1871,Z7220,Z1871,Z1871⟩,(R u126 Z2809 126),(R Z4346 u91 91)⟩,⟨⟨Z676,(R Z5771 u106 106),Z676,Z676⟩,⟨Z2072,(R Z7594 u28 28),Z2072,Z2072⟩,(R u126 Z3207 126),Z4624⟩,⟨⟨Z1041,Z6764,Z1041,Z1041⟩,(R u62 Z2367 62),Z3710,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5444 u91 91) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1700 65),(R Z6972 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2671 52),(R Z4062 u91 91)⟩,⟨⟨(R u65 Z418 65),Z5680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1923,Z7296,Z1923,Z1923⟩,(R u127 Z2862 127),(R Z4392 u93 93)⟩,⟨⟨Z758,Z5821,Z758,Z758⟩,⟨(R u121 Z2121 121),(R Z7691 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376,Z4680⟩,⟨⟨Z1103,Z6798,Z1103,Z1103⟩,(R u127 Z2433 127),Z3760,Z5006⟩⟩,⟨⟨⟨Z247,(R Z5492 u91 91),Z247,Z247⟩,⟨Z1761,(R Z7058 u28 28),Z1761,Z1761⟩,Z2719,Z4106⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5702,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1974,Z7383,Z1974,Z1974⟩,(R u57 Z2938 57),Z4491⟩,⟨⟨(R u65 Z851 65),Z5858,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 Z2222 108),Z3469,(R Z4749 u76 76)⟩,⟨⟨(R u20 Z1201 20),(R Z6841 u28 28),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u108 Z2491 108),Z3830,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z6895,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u52 Z2563 52),Z3878⟩,⟨⟨(R u71 Z319 71),(R (R Z5548 u93 93) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u52 Z1828 52),Z7180,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2780 62),Z4248⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5744,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z2044,Z7516,Z2044,Z2044⟩,(R u57 Z3034 57),(R Z4564 u106 106)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z6738 u28 28),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,(R Z2345 u125 125),Z3635,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5299,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6925,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u52 Z2620 52),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u71 Z363 71),Z5657,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1879,Z7227,Z1879,Z1879⟩,(R u126 Z2816 126),(R Z4354 u91 91)⟩,⟨⟨Z696,(R Z5780 u106 106),Z696,Z696⟩,⟨Z2076,Z7612,Z2076,Z2076⟩,Z3317,Z4638⟩,⟨⟨(R (R Z1073 u87 87) u93 93),Z6774,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,(R u126 Z2384 126),Z3718,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5451 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1706,(R Z6995 u28 28),Z1706,Z1706⟩,(R u52 (R u20 Z2675 20) 52),Z4074⟩,⟨⟨(R u65 Z427 65),Z5684,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1931,Z7308,Z1931,Z1931⟩,(R u52 Z2884 52),(R Z4404 u93 93)⟩,⟨⟨Z780,Z5833,Z780,Z780⟩,⟨(R u121 Z2128 121),(R Z7741 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385,Z4688⟩,⟨⟨Z1121,Z6810,Z1121,Z1121⟩,(R u127 Z2441 127),Z3778,(R Z5014 u106 106)⟩⟩,⟨⟨⟨Z266,(R Z5500 u91 91),Z266,Z266⟩,⟨Z1787,Z7071,Z1787,Z1787⟩,Z2740,Z4114⟩,⟨⟨Z515,(R Z5710 u106 106),Z515,Z515⟩,⟨(R u7 Z1981 7),Z7412,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2943 57),Z4508⟩,⟨⟨Z859,Z5866,Z859,Z859⟩,(R u108 Z2274 108),Z3524,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨(R u96 Z1228 96),Z6858,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2507,Z3839,Z5049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5211 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1254 57),Z6868,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2524 57),Z3860⟩,⟨⟨Z287,(R (R Z5522 u93 93) u106 106),Z287,Z287⟩,⟨Z1799,Z7102,Z1799,Z1799⟩,Z2748,Z4210⟩,⟨⟨Z548,Z5725,Z548,Z548⟩,⟨(R u7 Z1997 7),Z7438,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2962 121),Z4530⟩,⟨⟨(R u90 Z907 90),Z6715,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u108 (R (R Z2294 u76 76) u106 106) 108),Z3574,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6903,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,Z2592,(R Z3914 u91 91)⟩,⟨⟨Z334,(R Z5570 u93 93),Z334,Z334⟩,⟨(R u108 Z1846 108),(R Z7192 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u62 Z2789 62),(R Z4326 u91 91)⟩,⟨⟨Z654,(R Z5758 u106 106),Z654,Z654⟩,⟨Z2061,Z7549,Z2061,Z2061⟩,(R u62 (R u57 Z3130 57) 62),(R Z4584 u106 106)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),Z6748,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,(R u62 Z2354 62),Z3665,Z4925⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1666 1),Z6940,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2663 u116 116) u123 123),(R Z4026 u76 76)⟩,⟨⟨(R u71 Z368 71),(R Z5663 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1903,(R Z7254 u28 28),Z1903,Z1903⟩,Z2829,(R Z4364 u91 91)⟩,⟨⟨(R Z704 u94 94),Z5793,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z2081,Z7622,Z2081,Z2081⟩,Z3335,Z4652⟩,⟨⟨Z1079,Z6785,Z1079,Z1079⟩,Z2401,Z3737,Z4997⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5470 u91 91) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1730,Z7040,Z1730,Z1730⟩,(R u52 Z2680 52),Z4086⟩,⟨⟨Z447,Z5693,Z447,Z447⟩,⟨Z1961,Z7332,Z1961,Z1961⟩,(R (R Z2925 u116 116) u128 128),Z4470⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5844,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z2162 u44 44),Z7822,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3427,Z4712⟩,⟨⟨(R Z1128 u94 94),Z6818,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2469,Z3805,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5232 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1317 90),Z6887,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨Z294,(R Z5526 u93 93),Z294,Z294⟩,⟨Z1814,(R Z7134 u28 28),Z1814,Z1814⟩,(R Z2767 u125 125),Z4224⟩,⟨⟨Z599,Z5733,Z599,Z599⟩,⟨(R u71 Z2013 71),Z7474,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2970 57) 62),Z4540⟩,⟨⟨(R u20 Z919 20),Z6719,(R u20 Z919 20),(R u20 Z919 20)⟩,Z2316,Z3593,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1469 u31 31),Z6911,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R (R Z2607 u116 116) u122 122),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u7 Z339 7),(R Z5575 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u108 Z1859 108),Z7216,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z2803 126),(R Z4338 u91 91)⟩,⟨⟨Z663,(R Z5766 u106 106),Z663,Z663⟩,⟨Z2068,Z7582,Z2068,Z2068⟩,(R u62 Z3192 62),Z4610⟩,⟨⟨Z1028,Z6756,Z1028,Z1028⟩,(R u62 Z2362 62),Z3691,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5419 u91 91) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1689 65),Z6960,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2668 52),(R Z4042 u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5668 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1920,Z7278,Z1920,Z1920⟩,(R u127 Z2856 127),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R u7 Z716 7),Z5809,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2089 57),(R Z7647 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355,Z4666⟩,⟨⟨Z1098,Z6794,Z1098,Z1098⟩,Z2428,Z3753,Z5003⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5485 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1754,Z7053,Z1754,Z1754⟩,(R u52 (R u20 Z2684 20) 52),Z4096⟩,⟨⟨(R Z461 u26 26),Z5698,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1968,(R Z7356 u28 28),Z1968,Z1968⟩,(R (R Z2930 u116 116) u128 128),Z4482⟩,⟨⟨(R u65 Z840 65),Z5854,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u108 Z2216 108),Z3451,Z4724⟩,⟨⟨Z1182,Z6832,Z1182,Z1182⟩,(R u108 Z2481 108),Z3825,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6891 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u121 Z2550 121),Z3875⟩,⟨⟨Z298,(R Z5530 u93 93),Z298,Z298⟩,⟨(R u52 Z1821 52),Z7173,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2772,Z4240⟩,⟨⟨Z621,Z5740,Z621,Z621⟩,⟨(R u71 Z2022 71),Z7495,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57),(R Z4556 u106 106)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z6733,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,Z2332,Z3613,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5290,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1510 62),Z6920,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2612 u116 116) u122 122),(R Z4002 u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z5581 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1874,Z7221,Z1874,Z1874⟩,(R u126 Z2812 126),(R Z4348 u91 91)⟩,⟨⟨Z677,(R Z5772 u106 106),Z677,Z677⟩,⟨Z2073,Z7605,Z2073,Z2073⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4628⟩,⟨⟨Z1046,Z6765,Z1046,Z1046⟩,(R u62 Z2368 62),Z3712,(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5446 u91 91),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u65 Z1701 65),Z6974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2672 52),(R Z4064 u91 91)⟩,⟨⟨(R u65 Z421 65),Z5681,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1924,(R Z7297 u28 28),Z1924,Z1924⟩,(R u127 Z2865 127),(R Z4396 u93 93)⟩,⟨⟨Z762,Z5825,Z762,Z762⟩,⟨(R u121 Z2123 121),Z7706,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378,Z4682⟩,⟨⟨Z1114,Z6806,Z1114,Z1114⟩,(R u127 Z2435 127),Z3762,Z5009⟩⟩,⟨⟨⟨Z261,(R Z5494 u91 91),Z261,Z261⟩,⟨(R Z1762 u106 106),Z7062,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2725,Z4108⟩,⟨⟨Z499,Z5703,Z499,Z499⟩,⟨Z1975,Z7398,Z1975,Z1975⟩,(R u57 Z2939 57),Z4492⟩,⟨⟨(R u65 Z853 65),Z5860,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u108 Z2224 108),Z3471,(R Z4778 u76 76)⟩,⟨⟨(R u96 Z1222 96),(R Z6842 u28 28),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u108 Z2493 108),Z3833,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5255,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6896,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2566,Z3879⟩,⟨⟨(R u71 Z322 71),(R (R Z5549 u93 93) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u52 Z1830 52),Z7182,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 Z2781 62),(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R Z650 u93 93),Z5745,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z2052,(R Z7523 u28 28),Z2052,Z2052⟩,Z3071,(R Z4570 u106 106)⟩,⟨⟨(R u20 Z976 20),Z6740,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2346 u125 125),Z3642,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5300,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6926,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u52 Z2623 52),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u71 Z364 71),Z5658,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1888,(R Z7228 u28 28),Z1888,Z1888⟩,(R u126 Z2818 126),(R Z4356 u91 91)⟩,⟨⟨(R Z699 u94 94),(R Z5781 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2077,Z7613,Z2077,Z2077⟩,Z3318,Z4640⟩,⟨⟨(R Z1074 u93 93),Z6779,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u126 Z2388 126),Z3719,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5458 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1712,Z7009,Z1712,Z1712⟩,(R u52 (R u20 Z2676 20) 52),Z4076⟩,⟨⟨(R u65 Z430 65),Z5685,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1937,Z7309,Z1937,Z1937⟩,(R u52 Z2897 52),(R Z4408 u93 93)⟩,⟨⟨(R u96 Z798 96),Z5835,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z2131 u106 106),(R Z7743 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3388,Z4696⟩,⟨⟨(R Z1123 u94 94),Z6811,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u127 Z2444 127),Z3782,(R Z5015 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5501 u91 91),Z267,Z267⟩,⟨Z1788,(R Z7072 u28 28),Z1788,Z1788⟩,Z2741,Z4116⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5712 u106 106),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u7 Z1984 7),Z7416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57),(R Z4516 u106 106)⟩,⟨⟨Z864,Z5869,Z864,Z864⟩,(R u108 Z2285 108),Z3525,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z6860,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u57 Z2509 57),Z3840,Z5051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17226 ok17226)
