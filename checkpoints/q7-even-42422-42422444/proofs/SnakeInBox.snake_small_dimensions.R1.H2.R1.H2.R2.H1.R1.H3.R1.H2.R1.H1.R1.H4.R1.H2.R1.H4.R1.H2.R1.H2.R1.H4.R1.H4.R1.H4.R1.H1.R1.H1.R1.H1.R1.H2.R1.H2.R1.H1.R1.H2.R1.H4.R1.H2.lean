import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s39787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 981901276328181844) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171361) (lf 1117004865827602484) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826911) (lf 7969849205141493235732) (lf 1826911) (lf 1826911))) (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 1008908577555300376) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077639) (lf 9150539929242110165056) (lf 15638077639) (lf 15638077639)) (node (lf 1071984270166769830) (lf 108864000491590) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288473609) (lf 774704900767711243) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 828759097586614280) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 7969903274725300846660) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056275853262868) (lf 116557292929076) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 136352328261814) (lf 1117019159478976552) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716441) (lf 7453250294686092181516) (lf 16577716441) (lf 16577716441)) (lf 3326221))) (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062800) (lf 1035951066443415563) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 8486340043499488362550) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 999887088273571862) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 1117012562409111576) (lf 11745452195) (lf 11745452195)) (node (lf 972891882010476680) (lf 9150593983432754987092) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1654954) (lf 855785095276511268) (lf 1654954) (lf 1654954))) (node (node (lf 1543675923) (lf 1116978478555529244) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 864785690750451752) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (lf 1153058410315186360)) (node (node (lf 120409073901723) (lf 864791193073483830) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 8043618180232095678508) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568620961942) (lf 7453376395475658784780) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 94560953106456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8265123229802647207990) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 7453223280784909303834) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 139275) (lf 3441023) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 7527046286976412385308) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 6272523563778688778248) (lf 13893198019) (lf 13893198019)) (node (lf 7449747505) (lf 1071957877524906022) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190509587) (lf 116557292929064) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461703188) (lf 864791188308672552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728595) (lf 8781316788803793485836) (lf 1728595) (lf 1728595)) (lf 17249018049)) (node (node (lf 88521223397517) (lf 954865384644313146) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 8486457131592242069548) (lf 4228341815) (lf 4228341815)) (node (lf 15101272277) (lf 7969687075554907602964) (lf 15101272277) (lf 15101272277)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 100059182432280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468229558381068294) (lf 9150503897146556252218) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1892455) (lf 7969930273233320935450) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 102263641554968) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301387) (lf 738678308946083848) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 882809992917844030) (lf 679987) (lf 679987))) (node (node (lf 116558702747780) (lf 954857684640038923) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015642841239) (lf 1008911876090232872) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 765699906978791436) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 981890281211904064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 860289795624386718) (lf 918836583665713204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253867210) (lf 7010510426915794632724) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375405)))) (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 1035944469373550603) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 1117009263874179124) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376087631) (lf 7674755343157132083220) (lf 6376087631) (lf 6376087631))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 10920940892388331913224) (lf 981890277923356696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15637995657) (lf 9150620994035402981440) (lf 15637995657) (lf 15637995657)) (node (lf 8121032807) (lf 972881983854805054) (lf 8121032807) (lf 8121032807))) (node (node (lf 9731940489) (lf 819740897712504843) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731147) (lf 8781442887394336833544) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 8781623070961850581072) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 119856096297012) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 954857684640104492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577667223) (lf 7674638245168773726220) (lf 16577667223) (lf 16577667223)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8043645207327418089526) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 855785094336987158) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 774704900767809564) (lf 1417261) (lf 1417261)) (node (lf 1044953874766004360) (lf 9150621008329054142554) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315497005) (lf 828755801064947750) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 9060122664) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1008900880973791272) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 6124985642184786214924) (lf 6510223437) (lf 6510223437)) (lf 25502318700)) (node (node (lf 8043618172539944263818) (lf 954863182198259723) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 7822284272944942678060) (lf 12953559227) (lf 12953559227)) (node (lf 53332287332377) (lf 8191264172823892541452) (lf 53332287332377) (lf 53332287332377)) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 112155286634520) (lf 11611185285) (lf 11611185285)) (node (lf 14295867589) (lf 9150593966940080570422) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191840) (lf 7674611231267590848538) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 647185) (lf 9060024331) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 819740897712701468) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 7047094321) (lf 8781623050071129653290) (lf 7047094321) (lf 7047094321))) (node (node (lf 29139004465157) (lf 123151745089547) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 1008906378532012072) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 6125012663782550487052) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 103914386186389) (lf 981886979388424203) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405495) (lf 9150566939844758159404) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 101165808386068) (lf 52232909840411) (lf 52232909840411)) (lf 3211559))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 116553870114840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 9150539925943575281722) (lf 1630403) (lf 1630403)) (node (lf 56631493189671) (lf 8781623041275036631066) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 112159246352408) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 7084387479601361141788) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849485) (lf 972865489569775624) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 1044939579503476798) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 1035922479140667403) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 981896874993221672) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308436063486509076) (lf 972865489838211084) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3383707)) (node (node (lf 2080595991) (lf 1035933474257109003) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1035930175722176564) (lf 175926223028272) (lf 175926223028272)) (node (lf 999919527894007962) (lf 7969759133148945661972) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506477)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 1008926172627337306) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 1035951066443415604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195727) (lf 8191327227616722354196) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 10994520702001000833034) (lf 1008918473160097816) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15638143173) (lf 9150539935839179931724) (lf 15638143173) (lf 15638143173)) (node (lf 16712016103) (lf 972888580924571722) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 864776894657298443) (lf 10805715081) (lf 10805715081)) (node (lf 4362477613) (lf 8486484144393913319452) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 972878683709308936) (lf 14027448523) (lf 14027448523)) (lf 1693419988264583272)) (node (node (lf 85232590957989897410068490) (lf 126450682724363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834533905444192282) (lf 1116987273641361452) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577716423) (lf 891813890684928012) (lf 16577716423) (lf 16577716423)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 85765396856856) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 7969849206241004863510) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964965) (lf 918820090991149084) (lf 59926403964965) (lf 59926403964965)) (node (lf 99739700883462732043010058) (lf 909811794976522266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 855785095410728998) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 100059182333963) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 105557411659816) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 7010429357724455305228) (lf 14027448525) (lf 14027448525)) (lf 17181671612)) (node (node (lf 15944730714125) (lf 1008906378532012043) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 9150449846254446313516) (lf 12953559197) (lf 12953559197)) (node (lf 1549304248486494232) (lf 8191327223218675843084) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 126450682626072) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 8043645209526441345082) (lf 14295801989) (lf 14295801989)) (node (lf 6913024067) (lf 909828290133966874) (lf 6913024067) (lf 6913024067))) (node (node (lf 647179) (lf 9060024344) (lf 647179) (lf 647179)) (node (lf 103915460010125) (lf 954848888547082268) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657384043480219696) (lf 936849889374634032) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83418980732527781374738436) (lf 126453166161960) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 918836583665713192) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 7305604284502109274124) (lf 14295916691) (lf 14295916691)) (lf 3252619)) (node (node (lf 103914654638229) (lf 1035930175722176523) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691372703) (lf 864791188308672564) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558295504352788506) (lf 972865490375082004) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 136347495333912) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165251) (lf 8486511182484352008250) (lf 13893165251) (lf 13893165251)) (node (lf 135805726957799) (lf 792724804620124198) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8264979100320919928860) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769924) (lf 828752500516749320) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 958517) (lf 972886383511928902) (lf 958517) (lf 958517))) (node (node (lf 10256632915856606773254) (lf 100059182432267) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1008922871206674472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 8560027917512914272268) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260681)) (node (node (lf 6375596055) (lf 954875276826345483) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421857) (lf 981890277923356724) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832853149) (lf 882806691967041556) (lf 14832853149) (lf 14832853149)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 1117012563415990362) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 7527109351664846848054) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7453178242589612261398) (lf 14967070927) (lf 14967070927))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1035944469373550616) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564335753) (lf 8265123246295321624660) (lf 14564335753) (lf 14564335753)) (node (lf 16040681643) (lf 8560036937906308562980) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 981870490002604060) (lf 14027071633) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 9150620974244193681436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13893198023) (lf 7674728314962298044424) (lf 13893198023) (lf 13893198023)) (lf 141303956185273)) (node (node (lf 102814874558611) (lf 136348770959412) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 8043600165833586163756) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568621060294) (lf 7453340366678639755276) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 981870486713761816) (lf 12013854883) (lf 12013854883)) (node (lf 1459212463387459588) (lf 8043735279319965663286) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 141302345490593) (lf 738678310154043418) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421184014633310388236) (lf 1035913683047612444) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 1044931878425788464) (lf 13893214411) (lf 13893214411)) (node (lf 7449976913) (lf 936849888703545382) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161240211) (lf 105557411561483) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 123151745187880) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 7674512144379207122956) (lf 14027432081) (lf 14027432081)) (lf 210014640652350)) (node (node (lf 156132597514252) (lf 1116992771199516683) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356244527) (lf 8486421102795223040044) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885013) (lf 828744804740546580) (lf 16711885013) (lf 16711885013)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 954857684640038936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295801989) (lf 7822338323837052616762) (lf 14295801989) (lf 14295801989)) (node (lf 1900708) (lf 8781505947684724785178) (lf 1900708) (lf 1900708))) (node (node (lf 81605370723245044590002182) (lf 3489857543) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 1116978477548339228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531386380) (lf 720658412878348296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 7674701315354766327856) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 819749693805658123) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1116994970222805032) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 8191048000041778364428) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 121506572181645) (lf 954868679756480519) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327662) (lf 1008906378532012084) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066955) (lf 6493992585651732906004) (lf 122610245066955) (lf 122610245066955)) (lf 3195179))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128487) (lf 864793387331960856) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253893) (lf 9150503900445091135552) (lf 14564253893) (lf 14564253893)) (node (lf 135805726941383) (lf 972870988738527274) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 136348502523928) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8043645193033766928412) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989720716) (lf 828753600028393480) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147447) (lf 1071975470918910040) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 105562176487476) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886417590) (lf 1035947767908483112) (lf 12886417590) (lf 12886417590)) (node (lf 990910679573102740) (lf 7969741114352389636108) (lf 990910679573102740) (lf 990910679573102740)) (lf 3195149)) (node (node (lf 12819112095) (lf 1117004866834595916) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 954875276826345524) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 972878684514615316) (lf 14832804045) (lf 14832804045)) (lf 3473717))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 981901273039798324) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510338139) (lf 7969876226739257507860) (lf 6510338139) (lf 6510338139))) (node (node (lf 9740061028098481635332) (lf 3539297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 1116994970222805016) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027382921) (lf 8265123235300205346880) (lf 14027382921) (lf 14027382921)) (node (lf 1108013067185733798) (lf 111063023747146) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5435957257) (lf 85770967089180) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8486421093999130017820) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 7010555456314998652936) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7969930299621600002122) (lf 2040055) (lf 2040055))) (node (node (lf 1261056275853246472) (lf 116553870114827) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16644571321) (lf 819749693805723692) (lf 16644571321) (lf 16644571321)) (node (lf 14967054487) (lf 7969759128750899150860) (lf 14967054487) (lf 14967054487)) (lf 3162383))) (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1117015861950873696) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 9150422830154240180278) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457315920) (lf 828753600967917590) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 1035951066443415576) (lf 12550791339) (lf 12550791339)) (node (lf 1044949476048404616) (lf 9150621005030519259220) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15973564586) (lf 972878685588357156) (lf 15973564586) (lf 15973564586))) (node (node (lf 1812111379) (lf 1116978477548142603) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 918828887084204072) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 1153058410315055288)) (node (node (lf 120409073868947) (lf 864791188308672523) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 8264979109117012951084) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108007568218308758) (lf 7674737324360576057356) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 3489988632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 8486484158687564480566) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345375905) (lf 828753601236353050) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 7822194192156302082076) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 828739306377019400) (lf 14698537163) (lf 14698537163)) (node (lf 7315726417) (lf 828759099868315690) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004497941) (lf 116553870016523) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 918834384642424872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107603027) (lf 6272568601973985820684) (lf 6107603027) (lf 6107603027)) (lf 17248821441)) (node (node (lf 103914654638235) (lf 954865381221548043) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341807) (lf 9150539918246993887276) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930389) (lf 8559982885914686996500) (lf 136904298930389) (lf 136904298930389)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 102258474123288) (lf 100617059360931) (lf 100617059360931)) (node (lf 1468229558850871302) (lf 8043735281518988918842) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61029942616135) (lf 8560226083593100328986) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 102258473893899) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 747685508200841224) (lf 114912724082829) (lf 114912724082829)) (node (lf 13651122103079349665842) (lf 891817192172601406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 981879282806915083) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1035933474257109032) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486623812) (lf 792721504743063564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 1008911878707740736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 954865381221548084) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 7969741118750436147220) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391789)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 123705863954589) (lf 1117009264881107028) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 1008926169741606964) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376087583) (lf 7969903248337021779988) (lf 6376087583) (lf 6376087583))) (node (node (lf 106507) (lf 3408241) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 14564335813) (lf 8043735291414593568844) (lf 14564335813) (lf 14564335813)) (node (lf 7047274537) (lf 936856485370658884) (lf 7047274537) (lf 7047274537))) (node (node (lf 10805715085) (lf 837755301658050588) (lf 10805715085) (lf 10805715085)) (node (lf 4362477615) (lf 8486457122796149047324) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 855785093397463048) (lf 6375989319) (lf 6375989319)) (lf 2023607)) (node (node (lf 50031738740763) (lf 123154362794036) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 981879282806980652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967005383) (lf 7969786150348663422988) (lf 14967005383) (lf 14967005383)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 1117019160754192486) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 936849887629803542) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 85765396955164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 828759099599880230) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3489988619) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1116987273641295912) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 6272559594774731063308) (lf 5436448785) (lf 5436448785)) (lf 2105565)) (node (node (lf 8043618171440365453450) (lf 981884783385329718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 8043645201829859950636) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865689) (lf 8560199054298754662412) (lf 66526426865689) (lf 66526426865689)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 116553870016536) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679557) (lf 9150620988537844842550) (lf 1679557) (lf 1679557)) (node (lf 9445746397716005126304) (lf 828759098794573850) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 90119) (lf 9060122635) (lf 90119) (lf 90119)) (node (lf 103915728511141) (lf 837755296490618908) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 8559919828922833928200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260479568) (lf 855785096081817648) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46731190509573) (lf 123154631229480) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 1035927976698888232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 6272586616372495335436) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 103914386186381) (lf 1008908580172857402) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 9150593961442522431532) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275530) (lf 855771900063236116) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 119852807651352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 8265123232001670463546) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 747687708834709540) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 116557292929048) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 7527109337371195686940) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 999887087334047752) (lf 114912724033677) (lf 114912724033677)) (node (lf 16510501042) (lf 1071961177267748926) (lf 16510501042) (lf 16510501042))) (node (node (lf 10256524826167014998022) (lf 1116987273641295883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 1008918473160097832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 6125057699778824273932) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 4228112411) (lf 4228112411)) (node (lf 21475369008) (lf 1116994970222805044) (lf 21475369008) (lf 21475369008)) (node (lf 15101305051) (lf 828759098391920660) (lf 15101305051) (lf 15101305051)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 1035947770123173978) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 1117015860944044084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025195679) (lf 8781623037976501747732) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155211) (lf 3539313) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 1117004865827602456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14564237449) (lf 9150566957436944203852) (lf 14564237449) (lf 14564237449)) (node (lf 1908967) (lf 6494001601647080685604) (lf 1908967) (lf 1908967))) (node (node (lf 11879456905) (lf 954848891969896476) (lf 11879456905) (lf 11879456905)) (node (lf 3288702993) (lf 9150566931048665137180) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 1044936277747367944) (lf 14027448519) (lf 14027448519)) (lf 1693419988264583256)) (node (node (lf 87421711769747) (lf 126453166161972) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 6863008545114027376684) (lf 105016045559963) (lf 105016045559963)) (node (lf 14966907031) (lf 909828289194442764) (lf 14966907031) (lf 14966907031)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 837755296490422296) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 8043699250522946633782) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 8781505945485701529622) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 936833392740794394) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 882806693175001126) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 102263641554984) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 112155286732840) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (lf 7986733119)) (node (node (lf 1279038238836817932) (lf 1035927978913873974) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248956297240) (lf 8560262104693537964044) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 136347495235608) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613957) (lf 8265006138411358617658) (lf 1613957) (lf 1613957)) (node (lf 6913024035) (lf 936849887898239002) (lf 6913024035) (lf 6913024035))) (node (node (lf 385055) (lf 2684551179) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 981870486713958428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 6493920521460625080328) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 972878686393663536) (lf 974965) (lf 974965))) (node (node (lf 117108525670547) (lf 136348502523944) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 954865381221548072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794259) (lf 7453178237092054122508) (lf 1794259) (lf 1794259)) (lf 3260675)) (node (node (lf 121506840682645) (lf 1116994971229945914) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309487) (lf 918834384642424884) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350219) (lf 999887088139354132) (lf 122610379350219) (lf 122610379350219)) (lf 3424553))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 837769590141796376) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777987) (lf 9150593969139103825978) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777095) (lf 101166211137574) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695903) (lf 123151744958475) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 9150422815860589019164) (lf 11879702699) (lf 11879702699)) (node (lf 936861435992506508) (lf 7969732104954111623176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 1071965575314260038) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 102263641554996) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1035944469373550632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217428) (lf 828753600296828940) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293449)) (node (node (lf 6375858207) (lf 981896874993221643) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1008911876090232884) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 891813891221798932) (lf 15101305045) (lf 15101305045)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079196) (lf 1117012562409111563) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 7822257256844736544822) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 7969687076654419230742) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 1117009263874179096) (lf 11611234467) (lf 11611234467)) (node (lf 15638077577) (lf 8486484175180238897236) (lf 15638077577) (lf 15638077577)) (node (lf 1949898) (lf 828759099465662500) (lf 1949898) (lf 1949898))) (node (node (lf 14027202705) (lf 1008892084880637963) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 94561490010152) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 7674755336560062316552) (lf 14966972619) (lf 14966972619)) (lf 141303956054201)) (node (node (lf 120407060603027) (lf 837769590141796359) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 9150404810258172526636) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917878626533526) (lf 7969849200743446724620) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211543))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1008892084880637976) (lf 12013887651) (lf 12013887651)) (node (lf 1459212463857246212) (lf 8265096208204882935862) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 123709890961569) (lf 101165808435226) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786292748) (lf 1116978477548240924) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410282221763) (lf 5460866824533992112136) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449976881) (lf 972878685722574886) (lf 7449976881) (lf 7449976881))) (node (node (lf 7748434236364146507923) (lf 112159246352424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 126450682724392) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 7969660049559096819724) (lf 123709085556881) (lf 123709085556881)) (lf 210014640521278)) (node (node (lf 1279038238836817932) (lf 864793387331960843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592315) (lf 9150503889449974857772) (lf 4362592315) (lf 4362592315)) (node (lf 1843417) (lf 7969669061156398088212) (lf 1843417) (lf 1843417)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 981879282806915096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 15570862244) (lf 7969876230037792391194) (lf 15570862244) (lf 15570862244))) (node (node (lf 1187979) (lf 9060122648) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 6863008536317934354460) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249124496039062568972) (lf 828744803935240200) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931))) (node (node (lf 116558702747794) (lf 837764092583575563) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505339063) (lf 918839882200645672) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 8559982881516640485388) (lf 14698569875) (lf 14698569875)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 954868679756480523) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864796144299327646) (lf 1035927976698888244) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245066907) (lf 828752501322055700) (lf 122610245066907) (lf 122610245066907)) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 918836583665713176) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637995717) (lf 8043735284817523802176) (lf 15637995717) (lf 15637995717)) (node (lf 131407143297191) (lf 101166882226224) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 136348770959384) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8265006121918684200988) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 7969876249829001691198) (lf 974951) (lf 974951))) (node (node (lf 48929945346069) (lf 105557411659787) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 1117012562409111592) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352199) (lf 8560036924712169029644) (lf 14564352199) (lf 14564352199)) (lf 3244301)) (node (node (lf 14966595743) (lf 1117004865827602443) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744817) (lf 981896874993221684) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832803997) (lf 999900282278887444) (lf 14832803997) (lf 14832803997)) (lf 3506485))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1008922871206674484) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338127) (lf 7969885233938512265236) (lf 6510338127) (lf 6510338127))) (node (node (lf 9740061028098951421958) (lf 3424615) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10920940892388331929636) (lf 918839882200645656) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638143175) (lf 9150566950839874437184) (lf 15638143175) (lf 15638143175)) (node (lf 1108016365720617126) (lf 118759605141592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 85765396856843) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 7969786148149640167432) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 8781623067663315697738) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 119855827861556) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 864785690750517292) (lf 1531963) (lf 1531963)) (node (lf 16577667271) (lf 828759097855049740) (lf 16577667271) (lf 16577667271)) (lf 3211535))) (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 1117015860944044043) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 7527136373262611120182) (lf 13356277955) (lf 13356277955)) (node (lf 193520556818520) (lf 7010510428015306260502) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550758563) (lf 1117015860944044056) (lf 12550758563) (lf 12550758563)) (node (lf 1044953874094915720) (lf 8486511200076538052698) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 893005) (lf 1044936279626416164) (lf 893005) (lf 893005))) (node (node (lf 1812127763) (lf 94567060045864) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 954857684640038952) (lf 105564995960976) (lf 105564995960976)) (node (lf 1712209) (lf 720657313635139596) (lf 1712209) (lf 1712209)) (lf 1121531562716496056)) (node (node (lf 6862900449933387776138) (lf 918834384642424843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 9150422824656682041388) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1777753) (lf 7674755338759085572108) (lf 1777753) (lf 1777753)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 100059182333976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758931139) (lf 9150566945342316298294) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005191888) (lf 7453232287984164061210) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 8043555121041219354652) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 7231754255613330292744) (lf 14698504387) (lf 14698504387)) (node (lf 7315726385) (lf 7969849217236121141290) (lf 7315726385) (lf 7315726385))) (node (node (lf 46731190542357) (lf 119852807553035) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460461588500) (lf 954863182198259752) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5704933443) (lf 7453160222693544607756) (lf 5704933443) (lf 5704933443)) (lf 141303889002688)) (node (node (lf 121506840682651) (lf 954865384912748602) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228309039) (lf 8265123224305089069100) (lf 4228309039) (lf 4228309039)) (node (lf 16711950553) (lf 738678309751390228) (lf 16711950553) (lf 16711950553)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 105557411659800) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 8265096210403906191418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 8781587012478017601562) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 105562176487448) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 8486322014807327686684) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 792721504474628104) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 936853188446388286) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 1008900883591462956) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 1116998268757737512) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623764) (lf 101165808320524) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 1008911876090232843) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028272) (lf 981886979388424244) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253801626) (lf 8191102047635353419796) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440941)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 1117009263874179083) (lf 123708011454623) (lf 123708011454623)) (node (lf 7121298999747529801888) (lf 1035947767908483124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12913153249393756454942) (lf 8560199058696801173524) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 954875276826345496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638077637) (lf 8265096220299510841420) (lf 15638077637) (lf 15638077637)) (node (lf 66527500754985) (lf 972885282389688388) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 837755296490422283) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 9150539909450900865052) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 891813890416492552) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 85231410240267290920763402) (lf 123154631229492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 1008900880973856812) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967005335) (lf 855785093665898508) (lf 14967005335) (lf 14967005335)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 85764591550488) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 8486367065097252634678) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 972878684648833046) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 819740897712603164) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 747674511809495052) (lf 50033081294923) (lf 50033081294923)) (node (lf 909415) (lf 7969786164642314584102) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 9328558120) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 100059182432296) (lf 3959857203) (lf 3959857203)) (node (lf 6510223377) (lf 6493920523659648335884) (lf 6510223377) (lf 6510223377)) (lf 2105533)) (node (node (lf 8043618172539877081226) (lf 981884780365135883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 8265006130714777223212) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769369) (lf 8781559983183671934988) (lf 66526963769369) (lf 66526963769369)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 119852807553048) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 7527136375461634375738) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397715736690848) (lf 7674638252865355120666) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 253963) (lf 126452897726475) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 864776894657495068) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 720657313366704136) (lf 59928820162635) (lf 59928820162635)) (node (lf 1657385143260479536) (lf 882806693846089776) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801187861) (lf 126452897726504) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1116992771199516712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 828747003226963980) (lf 14698586323) (lf 14698586323)) (lf 3219847)) (node (node (lf 121506572230797) (lf 1008908577555300363) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 9150620983040286703660) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275482) (lf 891800697082265620) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 123151745187864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695943) (lf 8486484160886587736122) (lf 1695943) (lf 1695943)) (node (lf 108203214782563847118798918) (lf 792723705108496420) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433735) (lf 119855827861528) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7822257242551085383708) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 6125057697579801018376) (lf 121510062301325) (lf 121510062301325)) (node (lf 991349) (lf 909834889216999492) (lf 991349) (lf 991349))) (node (node (lf 10256632912558071889926) (lf 1116987274916986924) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 1117004865827602472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 6272631652368769122316) (lf 121510599237781) (lf 121510599237781)) (lf 3211529)) (node (node (lf 6375596059) (lf 1116998268757737483) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 918839882200645684) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853205) (lf 7969786154746709934100) (lf 14832853205) (lf 14832853205)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 1035947767908483083) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 1117019159478976564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321423) (lf 8560289130689348747284) (lf 15101321423) (lf 15101321423))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 981901273039798296) (lf 102816082665643) (lf 102816082665643)) (node (lf 15637979273) (lf 9150593979034708475980) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 828753601907441700) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940553) (lf 954848888546885643) (lf 14026940553) (lf 14026940553)) (node (lf 4362477609) (lf 8486511165991677591580) (lf 4362477609) (lf 4362477609)) (node (lf 14966989007) (lf 8781505937789120135176) (lf 14966989007) (lf 14966989007)) (lf 1693419988130267224)) (node (node (lf 102815008792731) (lf 136348502523956) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399648923) (lf 7084369473998944649260) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577716375) (lf 936849886958714892) (lf 16577716375) (lf 16577716375)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 864776894657298456) (lf 12013838499) (lf 12013838499)) (node (lf 11953868503918561476612) (lf 8265060179407863906358) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345490641) (lf 7969930271034297679894) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 981870486713860124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 111061412782154) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407076245678) (lf 891813892429758502) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 102258474024971) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 116553870114856) (lf 12282388643) (lf 12282388643)) (node (lf 15101206735) (lf 7305577262904345001996) (lf 15101206735) (lf 15101206735)) (lf 7449862207)) (node (node (lf 1279038238836817932) (lf 1035927976698888203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 8781623033578455236620) (lf 15101272277) (lf 15101272277)) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 94561490010136) (lf 56628540137507) (lf 56628540137507)) (node (lf 14295867589) (lf 8486367067296275890234) (lf 14295867589) (lf 14295867589)) (node (lf 15637979301) (lf 7674701303260138422298) (lf 15637979301) (lf 15637979301))) (node (node (lf 647199) (lf 9328459800) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1008892084880834588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 828743704423596040) (lf 59928820162573) (lf 59928820162573)) (node (lf 958547) (lf 1044936280431722544) (lf 958547) (lf 958547))) (node (node (lf 117108525670533) (lf 136347495235595) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 981886979388424232) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 7674539165976971395084) (lf 1728707) (lf 1728707)) (lf 3285391)) (node (node (lf 103914654638221) (lf 1116994970222805003) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911309471) (lf 954863182198259764) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439131) (lf 1044923084413141012) (lf 121510733439131) (lf 121510733439131)) (lf 3457321))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 864791188308672536) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 9150620990736868098106) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777063) (lf 972868789715271718) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695919) (lf 126452897726488) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 7527136358968959959068) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 8560027915313891016712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 991351) (lf 936859785516154954) (lf 991351) (lf 991351))) (node (node (lf 12282224791) (lf 102258474123275) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1117009263874179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 7453232280287582666764) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 10805829787) (lf 1008918473160097803) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 1035933474257109044) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 909828289731313684) (lf 15101305037) (lf 15101305037)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1117012563684425818) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 8043618185729653817398) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 101165808402454) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 1008926169741606936) (lf 12550774955) (lf 12550774955)) (node (lf 15638143113) (lf 9150566961834990714964) (lf 15638143113) (lf 15638143113)) (node (lf 1949866) (lf 7969786163542802956324) (lf 1949866) (lf 1949866))) (node (node (lf 7674638256168252833928) (lf 1008892087766876188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 819749693805658152) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 7969930263337716285448) (lf 16040714443) (lf 16040714443)) (lf 136904835801273)) (node (node (lf 120409073885339) (lf 837769595309211702) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 7084387488397454164012) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568621060246) (lf 7453367388276404027404) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3227927))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 801734203301724323) (lf 1035913683047514136) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13758931139) (lf 8486457137089800208438) (lf 13758931139) (lf 13758931139)) (node (lf 123709890896033) (lf 909815095994433562) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532857727317475340) (lf 774704901304713244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980291) (lf 6051162634893771505672) (lf 13758980291) (lf 13758980291)) (node (lf 7449944145) (lf 999900283486847014) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 112155286634507) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 136347495333928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101206673) (lf 8191020978444014092300) (lf 15101206673) (lf 15101206673)) (lf 210014103650366)) (node (node (lf 156132597465100) (lf 918836583665713163) (lf 156132597465100) (lf 156132597465100)) (node (lf 4362592311) (lf 8043735273822407524396) (lf 4362592311) (lf 4362592311)) (node (lf 16711950553) (lf 828747003763834900) (lf 16711950553) (lf 16711950553)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3178841) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1008900880973791256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1468216364241534982) (lf 8265060181606887161914) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1605796) (lf 7674755346455666966554) (lf 1605796) (lf 1605796))) (node (node (lf 1187975) (lf 3489857547) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 7453178234893030866952) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 7969903263730184568880) (lf 974899) (lf 974899))) (node (node (lf 116558232961156) (lf 864785690750451723) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 954868679756480552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 8781343810401557757964) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 954868683447631936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864796144299262110) (lf 1116992771199516724) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 6494001592850987663380) (lf 122610245001371) (lf 122610245001371)) (lf 3260715))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 954865381221548056) (lf 26940786647049) (lf 26940786647049)) (node (lf 13356277897) (lf 8265096213702441074752) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365787996358) (lf 972874287273410608) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 3288473613) (lf 85771235426332) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 7969903271426765963326) (lf 974903) (lf 974903))) (node (node (lf 48929945346057) (lf 112159246352436) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 1035951066443415592) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352151) (lf 6494019602851450667020) (lf 14564352151) (lf 14564352151)) (lf 3260685)) (node (node (lf 10671579287) (lf 981901276059746388) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 1008918473160097844) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832738461) (lf 1071957876316946452) (lf 14832738461) (lf 14832738461)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1035944471588290644) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 1035944469373550644) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 8191246162823429537812) (lf 6510338079) (lf 6510338079))) (node (node (lf 79174032212100) (lf 3457383) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940888539839889416) (lf 954868679756480536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14564253833) (lf 9150593972437638709312) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 130854233047150) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605734408) (lf 819740903148535836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8560081958509419560968) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 8560262142076933308496) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 119852807651339) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 918828887084269612) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564253847) (lf 7453277316283856453644) (lf 14564253847) (lf 14564253847)) (lf 3244303))) (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 7822284278442500816950) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818512) (lf 828759098526138390) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 1117019159478976536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874766020744) (lf 9150593986731289870426) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 892973) (lf 7969849213937586257956) (lf 892973) (lf 892973))) (node (node (lf 5570256915) (lf 94560953106443) (lf 5570256915) (lf 5570256915)) (node (lf 105564995944592) (lf 981879282806915112) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223439) (lf 6051198665889813790732) (lf 6510223439) (lf 6510223439)) (lf 1153058409375531192)) (node (node (lf 8043492070650799079562) (lf 954863185621057590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 7527136367765052981292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 7969903243938975268876) (lf 66526963769429) (lf 66526963769429)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 102258474024984) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 8486511180285328752694) (lf 14295802051) (lf 14295802051)) (node (lf 8302034753247350751392) (lf 7453250302382673575962) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 7453115184498247565320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315529777) (lf 7969876238833885413418) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801155093) (lf 123154362794024) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 981884780365135912) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 7969669056758351577100) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 86322065875085) (lf 981886982408585274) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 8486484153190006341676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 747685509006147604) (lf 1794139) (lf 1794139)) (lf 3162407))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 112155286732824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165251) (lf 8486457139288823463994) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 8191327230915257237530) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 105557411430411) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 9150404801462079504412) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 101165808287752) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 972881985465417790) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 1008900880973791243) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 954875276826345512) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308434414017740820) (lf 909815095054909452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3547567)) (node (node (lf 1302559) (lf 1035933476472012864) (lf 1302559) (lf 1302559)) (node (lf 21475369022) (lf 1008908577555300404) (lf 21475369022) (lf 21475369022)) (node (lf 990912328639266970) (lf 828755799856988180) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457325)))) (node (node (node (node (lf 286731) (lf 3506491) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 1008926169741606923) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 1117012562409111604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321435) (lf 7969930269934786052116) (lf 15101321435) (lf 15101321435))) (node (node (lf 352267) (lf 3457393) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 981896874993221656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027366537) (lf 8486457149184428113996) (lf 14027366537) (lf 14027366537)) (node (lf 8121032745) (lf 999906880153960516) (lf 8121032745) (lf 8121032745))) (node (node (lf 14026940557) (lf 837755301926486044) (lf 14026940557) (lf 14026940557)) (node (lf 3288703017) (lf 8265123215508996046876) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 936849886690279432) (lf 7449862223) (lf 7449862223)) (lf 13872496543863466164312)) (node (node (lf 85232590831888008332066826) (lf 126452897726516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 1035922479140732972) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14161600663) (lf 882806691430170636) (lf 14161600663) (lf 14161600663)) (lf 3457297))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 3422904355) (lf 774704900767711256) (lf 3422904355) (lf 3422904355)) (node (lf 945866985711370435) (lf 9150449851752004452406) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123710025179345) (lf 7305766419586253045782) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 837755296490520604) (lf 24741897609229) (lf 24741897609229)) (node (lf 50032947060803) (lf 765696606900404250) (lf 50032947060803) (lf 50032947060803)) (node (lf 909359) (lf 8560081975002093977638) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 100064618266664) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 102258474123304) (lf 3557187603) (lf 3557187603)) (node (lf 12396644407632502292496) (lf 828743704692031500) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1810621)) (node (node (lf 1286173) (lf 1008906381149601846) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 8486367059599694495788) (lf 12953559213) (lf 12953559213)) (node (lf 1549291054346960920) (lf 7969930265536739541004) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 123151745089560) (lf 30239321546787) (lf 30239321546787)) (node (lf 1745093) (lf 7822284280641524072506) (lf 1745093) (lf 1745093)) (node (lf 9445746396616225063072) (lf 7969786158045244817434) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 385035) (lf 85770966892568) (lf 385035) (lf 385035)) (node (lf 103915728511117) (lf 918820090991247388) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 6051198663690790535176) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260282928) (lf 891813893100847152) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801122309) (lf 126450682626059) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 864793387331960872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 88521223348365) (lf 1035930177937129530) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 837769590141796404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224209946) (lf 936836693356052500) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309863))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 126450682724376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892551) (lf 9150566947541339553850) (lf 1892551) (lf 1892551)) (node (lf 108203214782563847118798886) (lf 972867690203643940) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 119856096296984) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8043618171436002656284) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 6493992579054663139336) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 936856486981271620) (lf 958549) (lf 958549))) (node (node (lf 10256632915856673923078) (lf 100064618266676) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 981901273039798312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 828752500785184780) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 4228112407) (lf 954875280248963148) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 954868679756480564) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853197) (lf 855785094202769428) (lf 14832853197) (lf 14832853197)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3375425) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 1117012562409111559) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 7084387493895012302902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321375) (lf 8781695095570539806740) (lf 15101321375) (lf 15101321375))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 1008922871206674456) (lf 11745468587) (lf 11745468587)) (node (lf 15638143185) (lf 9150621000632472748108) (lf 15638143185) (lf 15638143185)) (node (lf 2040041) (lf 7969741127546529169444) (lf 2040041) (lf 2040041))) (node (node (lf 11879587985) (lf 981870486713761803) (lf 11879587985) (lf 11879587985)) (node (lf 4362477585) (lf 9150593952646429409308) (lf 4362477585) (lf 4362477585)) (node (lf 16040730831) (lf 7453367386077380771848) (lf 16040730831) (lf 16040730831)) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 136347495333899) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 7527091331768779194412) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577519767) (lf 1071957875780075532) (lf 16577519767) (lf 16577519767)) (lf 3326229))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 954848888546885656) (lf 11476983971) (lf 11476983971)) (node (lf 1459208065340948484) (lf 9150503894947532996662) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 123710025113761) (lf 8781623039076013375510) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786292772) (lf 1008892084880736284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410416455883) (lf 101166881873968) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976937) (lf 909828290939273254) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013756563) (lf 105562176487464) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 119852807651368) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 7453151215494289850380) (lf 15101206733) (lf 15101206733)) (lf 210014640652382)) (node (node (lf 156132597514260) (lf 1116992772206690358) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356244535) (lf 8265060173910305767468) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777877) (lf 720658413683654676) (lf 1777877) (lf 1777877)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 837764092583575576) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 9150449853951027707962) (lf 13758931077) (lf 13758931077)) (node (lf 1900740) (lf 7969849208440028119066) (lf 1900740) (lf 1900740))) (node (node (lf 647215) (lf 94560952975371) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 1035913683047710748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12249124497688531386436) (lf 7969660047360073564168) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 1071957878195994672) (lf 958515) (lf 958515))) (node (node (lf 85771907383428) (lf 94561490010123) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 1008908577555300392) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 7969687071156861091852) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 121506840682637) (lf 918839882200645643) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 981884780365135924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 121510733373595) (lf 6125057704176870785044) (lf 121510733373595) (lf 121510733373595)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1116992771199516696) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027382981) (lf 7822338327135587500096) (lf 14027382981) (lf 14027382981)) (node (lf 128108608413863) (lf 101166479573034) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 126450682494987) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 7822284264148849655836) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 6494001586253917896712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 972891881070067792) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 102263909990452) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1008926169741606952) (lf 136902151184567) (lf 136902151184567)) (node (lf 990909030104334484) (lf 7674593209172499939340) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178765)) (node (node (lf 10805829783) (lf 1035940071326973963) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 1116998268757737524) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304989) (lf 936849887495585812) (lf 15101304989) (lf 15101304989)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 1035951068658057312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644342851) (lf 8264979114614571089974) (lf 6644342851) (lf 6644342851)) (node (lf 1843297) (lf 972865490509299734) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 1035947767908483096) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044953874766020804) (lf 8486511196778003169364) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15973564586) (lf 8560081973902582349860) (lf 15973564586) (lf 15973564586))) (node (node (lf 1204243) (lf 1035913683047514123) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 837764092583575592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 8560262102494514708488) (lf 14966972615) (lf 14966972615)) (lf 1153058410315186392)) (node (node (lf 120407194820755) (lf 837769590141796363) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221098) (lf 7527109346167288709164) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108004269683425430) (lf 7969876222341210996748) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1116978477548142616) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 9150539923744552026166) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 972865490777735194) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532859376786243596) (lf 7084324429206577840156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698520779) (lf 6124949611188743929864) (lf 14698520779) (lf 14698520779)) (node (lf 7449944113) (lf 1044936279760633894) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004465171) (lf 112159514787880) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 837769590141796392) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322190992) (lf 8559955859918876213260) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018081)) (node (node (lf 88521223397525) (lf 918836587893719098) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 2040025) (lf 7453178241490100633620) (lf 2040025) (lf 2040025)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 1116987273641295896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106338197510) (lf 8486421110491804434490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15570862244) (lf 7969903251635556663322) (lf 15570862244) (lf 15570862244))) (node (node (lf 1302673) (lf 100064618266648) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 7527091322972686172188) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 7969687068957837836296) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7969930285327948841008) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 918828887084204043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 981890277923356712) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369429) (lf 738678309214519308) (lf 48933972369429) (lf 48933972369429)) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 981890277923356683) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864796144030826654) (lf 864793387331960884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 120410684874907) (lf 828753600833699860) (lf 120410684874907) (lf 120410684874907)) (lf 3309867))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128485) (lf 981886979388424216) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564335815) (lf 8486457142587358347328) (lf 14564335815) (lf 14564335815)) (node (lf 1108016365787996326) (lf 104465953980478) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5435957261) (lf 774704906874748956) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 7822338307344378200092) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 8560036922513145774088) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7969930293024530235454) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 112155286732811) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644513974) (lf 1117015860944044072) (lf 16644513974) (lf 16644513974)) (node (lf 14967054535) (lf 828755799320117260) (lf 14967054535) (lf 14967054535)) (lf 3293453)) (node (node (lf 12819095707) (lf 981901273039798283) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 1035940071326974004) (lf 106115557171377) (lf 106115557171377)) (node (lf 8265136760400524181660) (lf 7305766418486741418004) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p39787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1972839c78301b13f1e7e3825aa0e31c741be48979162225c371506f87762cfa7fcc06704e6010403e47f18ede1fc27e9c067008601fa3b9c0670ee621d43e782590026001c7e9477380ce1dcc3d08ff89fe73fcc12f506d81be03c4192506b8f3a1eba3a6c01901b21d343a547df90ea1f7a414c899105120de40a8836a0d30fcc1925067839e3db23e3c7c701b1419602d82c720c708cc12550618f0a03623aac38701b21d540c6505fa07e0faa82ec10d063d3f9e1188fe6a0b7019c07d809f00fe41663b7877aa0af04940b4428d870e0a3282ac2f707b9414e047828ca0a30a14827c7d5114540b6376902ca09b0c341f5504b87760f92824c8bf101322c440447dd91121f72823c06f00a63c7281ec10d2079411608b8324a087214440a87808eff1f7c43a877ea0830bd41924fff812604341668ffea07f227c40d475790ea1d5a81ec2cd064540ee17a8266a0731c4481bc729113a22c445750358ff21f5644887d4a06711bc2d147138dda150c2d587128ecb1d9442c50319ef21892817c687047e1962816c6f50e2140ae45f88639162218a814c6910cb1409e37c8711069609e41f25025862a0f9244fc8a1113d1e2e3c580d890ab22c442a50238de20cb41a050218b6a15ca7d2c3e5100f3e94403501f865a0cfa80ec33107820e2a7f4c10b1fd122ee45e88bb1f551e4e3c988ab0ed9406e28b80f6a033148c30e475d82121d727e0c0df01ca3f0280ac6f120293f2603882031f91405619690148fb30a3c06c874d0fb11f5e45487d68c5f18bc2cf5017845219ac13047cb91321f2a3b7c8990edd05ae034816a9fdf01a47f75015867e3e541c55013917a201a808c1190c7e087a3bcc8ab0ef1403e3b4873aa01b1bb43b48faa9fff016c05b47c9811e01ac1148fff051e1f24805c8ab0fb13fce7f987caa013084c20b4fed80d63ffa3e3c78311521dda3aec09300a202da3acc83701b21d743c647498f8e1f3c3a487590ed620d47f650078f0e03623a8c0d90f061e1c3a487510ed620c47f6cfed0101117e06c845f0f0e401644c8830a00718742cc50018f9e21d441a4fff8452096a7fec1cf042d3fee21084649ff301f400281688fdf027c18c877911561fba043c053010d3fde04c8ff58a2203da7f8cff101b11e7644c879c9fe722643c34ff18f123d7c0b44fef81b21e1c3a8879d02e13fb6004845e9fd7016c1254fe98126073c7e0479991521e627edc0691fb53f0e03e80d91f861daa7f3c30100e60d5c1334fe591121ec27e7cfcf0f8d3f8e0f481689fc322a43e347ad91561eb27efc8a9105920fe06c87870ea220c422e47558f5a1d3645587848017063c3d687b10e9a1d543c2883f01b2002c2584fdd87f20f720d4c09503513f6e0928fd981b21e1c3a8879d02d53f5e08480869fab04a40bb479f8f3e22243e64fd382d201f47e8c7991f9f22a43b54fcd91561e4a7e5c7590f9d3f261ac81769f8f1f3c06c87590f1506b604a81ac9f8b08a412c41ad826206b23f6c31901b21fb47e1c8a90f053f0602c80b69f7f037c07083e0911f1b343b1c763111d3ef637a87391f773c643874fb9804600dc1254fb78e721da645d8769115b22b43944f1d8222021a402c09503590f6e37a8f1c87b30f6c07883d8889311242fc85708ecf1d9c4024f959f2a201a7dac2390dd53ece34a871e8e27159442c87130ecb1d944524fb1815613e27d7c43109f13eb60c481b69f571bd439d4f859f0a201a7d4c89d0feb22c43fa4761913e1d8440d83e49f331ca43138f99115d3e9e7ac80389f4b1da440b4fa38dfa1cea7d0c3e7069a3e7e40b87ff917a1ffa7cec6231f3721547ccc8b110f51fde3fb83e70ec2206a7cbc8bb1f2b22f43f94f7786823d6e3948f5b0fed1d7e3af88af1eed3e4e239842e9f231bb43894f8f8f76215e450885690c3218445e87b69f1b04dc37547a78eca1e9a7c5c8691102203a7c4c8bd10c13e1e4308f85917a226a7c1c2130c9d3e063dd8f7f91421fda2a4c5430a9210d400c882511521d1a7bec5ef097e13c27bdc6231ef3227c450887c9eef1a943944f75846a08cc1d24f7384660b141534f718b26162c09d4f6f80de044c04345a1885616827b6c12902ad3dae1d583a49ed3037c071861c9ecf1c0c3924f65875e1cc27b1c0e301e60862000c009000a000427f845d02d63d864198f5f91121e7a7aec1fb0c393d6e45088b29eb308d43754f578e061c7a7aac11103ee085a7a9c52301ed3d462fa84f49e9f04440fb82189e9b04447a5c06f010d21b6454886c9e9304a40ac42218bea13e210dc22101be086a7a3cbb10756315a7a2c1171e8710141924f418a5e20b4454884a9e7f0be435a45a181321464263459b8b421b942cd46358c8618f4398462b8c6a18ac3984f3d88ee166a79cc099084e3ce279dc1fb0c6e145430e4f3989be14442634f378e520f9445788b110313cd637c85ad0e253cce1d987309e630ec4797c5fd0e613cb62e58f2b8e52218445e88ac9e5308dc1534f27856e3c9639487e7112222d2791c5f50e613c8633d8f0c8a7b14d429e80f69e3f1bb437a86830d0a1a1c3558f1d8e223c6e39c8f1991363c5e45e88ba9e2b04e40d34f138dda1be438945518a9e154401c4f118d4e0c443684f0f86620edc1c44f0d846e0bec13744d78d4a135a785c3110d4e0ada387c6ed0e1d) (ReplayFast.packedGroup 6 0x18d4192832701ea02d429f51458a9615c28a1c5430b95425e08b9096a00308947fc8fcf04b10976800825ca283046c192513f80e2080c07b43ff87fe1cc289ec03d09a644ee03f9139a0b2028284bc1f7212d44de1028176a24f0f741ef83ad224d44d617c832290e701c4439513381e2085a898c3f9225f0bdc822512d8ce61a7a895c5f90e6144a61c382e90f561f5c8948013052509163b687c3048944a61c381eb0319449e19983a4a24b0fcc17b8324a2470f3407b512185ee081c8584f53840e3d4a88fc5b7223b152c224511b88361172868c20300e2434288cc52321f1445e1a3825e9ea70c147a95001a002118a88ac7ab031d444e38186eaa2230cb41c4510f89a60282886c33f0fea20641f2510b82d63d7c3a9510985a21cc2276c10f03b213b405c5107a02622b2881c8390f1a1dac41b9102a20b0fdc398510381024406004845ca1ff096c3e8883708c143f62b081509eeb3dd412550fb835e057a87cc3050d6943de0b5906b031d43d60f4812506e543ce014824aa1e308a47f087d704b20a4c1a390ef870a0f5a876c385031943ae3b78080a1d3190439850e780aa3d2a872c34706f1438e20d8464a1c318d410f50df87ea0de286ec1e9024a05aa86dc52101ed436618283dca1af0e141f183d6a1ab043c27580baa18f089c863828ea1671ca4856c82107cd10a621486eaa14307b441c508d860a0f7a842c79902d541de3b48736a0e7074c398505b80a63d2a80bc8af10fe188a3f7c0fd008e0acc3f74ffb909222ba3e6c7cd1ebe05c27f9c70b06d90dce3ce817086d70dac37383729f8f097c45ed00108c922e609281708017024400547ef81161fba45bc08b215922d60358fc68a9301ac7f945478a8e1522459c09120ed1d2603687488f630ba43d8428d811e0a32458c1030a5d22ae04890a091530bb484648a180da405a44cc5071ff52256045905a912301d48594889811642123e4c2e70f91221e02f824a8103019c040407d80ce01f2041c067010501fe033807e810b019c042418d811a063212cc06b04b1028e04580a2851f023c147418f811a063a0c8c08d032111860368460813f022c04f44b3812212ca22ec06d08b91196036846488c701b4231425d80d60972130c06b04c1096e035825a84bf01ac12f417180d205c20b6c06902d905be034816e82d301a40b444b1812212c2050c08b0141135e29484d686871bc41a143418de20d021a2c6f1068915a637785688acf1bbc2b345658dde159219fc6f1067d0a4e0478292896b024425a47118dda1c4238ac6ed0e29158e37785628523023c148408780e2021a442c8a11109200e45088028fa722843e947a591421e92440c8b11129211645888448fc722c43f147b991621ee23a7c8990e9d1e5644c8794907322a4839474791521d1a411c8a91071208641188209023208c40847fd90461ff23f5c8230fd51f0641187c08f53208c3d4487f910221fa434c88110d1216644088589093220442447bf91021efa083c891020d21de4488886908f224442346e3917a1b8a40ac81510ed214640a885090572054415485f9112217a3a5c8ab0e95209e45588268f8722ac3e1472991721ca2457c8b70e51225645787288f1f22d4394475b91661ca2371c8950dc5041e3c7810680331d6c00c47538ea600623a7c74f00311d2e3a580188e8f1d1c00c50d3870e07ac17483c69f8b01ac7e24fe3824a01a47f1503b80e640ea80fc6f1203d3dce04b8f72898f026426340bf812602fa05dc09301753c860398f2084cf01cc133426f80e609ba135c07304d509a6039826884db01cc13642a7812e0a9a794c0971e5105de03881768173024c05c40b7812602da05ec09301793c5604a8f14834f02540d341a5812a06920d5c09503553c360398f0ca1a30c1480d50cf8b2a1baa78ec0711e3943360fb8fd580e23f523f3c8910fcd432e1d782d2a1931d0c79141dd80e207dc0bb41db83ba1cbc0ed4f578b7e3d5a863c7c50fb542ae03881f721551ec604781eb070e1ec40c650c58e860ebc7914f1d80a23c7282bc1eb00d60d2482b50c383f618cc10c50c18ada05823d8c7b1052521d630e87dd8aa6179a3d8c7dd0f61204e43a8812882b1cac397840e881b1054396840c9083205442050bf8eee1eae45487aa8f9f022c07e82b3008e027a3e2c8990f8a09123abc0190eae1f3a85ec2d92177043419250b980e607dc1ae817690e707dc07b478988de167a06cc0d90f122224439860c9edf01547b750b78f1203627ebc05100de3f5a85ac0551e9942ce08d851301ed42c608d90af8a2a03da856c7c7014542ae0bb801f1e3942a617c8324a14f2c841dd8b1ea11318cc2cf482da11220b2418c08f1fdd1e1e06c8787113220c484050a59fbe1daa851c7ad105d1e1606c883b0f09428621084b4a13f148c2d14ff39fe603627e2c2e71f894276417883b915620ea84dc09705e603da3c1c06701b21e0c454876b0102001c7e35099822e086284bc405042d425603982f501ed424e3b688ab104e10da846c1eb011a4232848c0e301ea0c8a847c3490ee54236092908b86923fba844c8a9210f209421b5085807a028a841c0e3064941de080850520ed41fe83f80d8a103019c231507f8f0e1dbc040478d8f1a036283ec0df20f703c419150798ede213a83bc2830ea3019c3a85075888a)) (q (ReplayFast.packedGroup 6 0x20343f386a72361136617f8f7287d317c40da8a29011a023c398874109b227a40f1819d13a20eec1c688091032253c1f451db8dde1e3a723c5c3235113662f881b514520234047873f0e8228844f48e4712d202d44fb86a52322210c80984d9033a47ca723c1b514521d044f4873f1442022c04786a706220aec3f087eb1f121ca437791db141132ce2f881c709b30234048808f09b212fc2f28e470d360bfc29186b489b3187c0468091011627dc352852909b221244578cb319621444900c10f0a7d47fe3e081ba9f833f044c851fd8de21e3a4a7c315129d47ee3c787630da147e608780baa3ef0cac3fe833ea37f216445751ab8c0618928d4c5ed0a9a15ca8c6c6ed110140862a59020836b06d48d5889d1136218c78b918d144246a48df89f723ee28542a991f0a3ef023404891870ba228242a091eea3eb15342bb51f393a247461dd838ca37f46ac44f86ed23471a943ad518da3562274422918d13ee46663529190a31b46ac44e86ed1102468c04891ab113a218c04681b523b628248c38a150bde229443f885510121ee40479199231a247c05a91f3237e47444e8518d811a022c8c681baa3e717bc05a819d03c547c62f786f5097e17848f1d1e30d35476e046809123b6477450a85ed089e15da8f7c4550aed47b638585a2a3d71c2c1b751e9889e479e2a58574a3cb1d0c32251ab8dea46ac38851e38d56180439b51e18656477e1de834ca387152c2b94ec788aa19724dac4bf22d1233630785e2836b04f4046808b036a28848e189b50376247c4c888cd13a23b1c8e2c80b1f833dfc81148cd8bee2334044808d0116023c1d687310d4a1a9c4fb91c512d1197e218865e936b26d450a813d011a02443dd8fc10f6d470e4da8a15027a1bb40468091115a1d6c7e0cf891efe174437091c2936b154c7e081b5144204f44da51bd853a3daa4dac6ed115e1efc2f586ed011a022c45681bb2026247c76389d1136a067480691978c02178a7e0c553036a28842f5860f0bc21a9425f89f6936b0ed42f583ad033a0e841998731136a1d0c1de89e89d8f023404791969cf3084c2084e5b876a0e826cfc5ef097e17826c1c7bf115d23de43d8622836b06d437a88f70b5a18a47bc8f90836b46f450481b50b4a152c224852913ed351e2278656836b04f437a808d0122351c387889d11361ee43fa88631e2e06d42e7873b1d8e28541da891f1322408c4e883ad033a0e841948340836b46f4504886323b61fd43dc813d011a022c3008603142a06d42f685e3123e06744c8902313a1351e8de8a09119a0224045808f23be396c50a8fc10c02367c2f6854d0bc61784030856f084e04ac01c8e791b0635a411d823722ce1bac6bc839b0e16366c4da90cd0692351a73cc12b00c2071c27380b901be042c0d282a51cf1367e4668089011a0244045808f23c216dc6cf4fc18dea3e4444d8f171e031af439b4ec7827a023404581ba9cb71bd404680910c06462c2e74d9f9d8e3c046cf8e5b0ae2016409581c70bbe154478a81ab05323f028f0c08d011615b42f685f90bf6367c72d8059017204ac06f81a6a3bf1a1c8de8a090a4a0244045843123be12a424f80530a9615c422485ed0bf616846d381090171477e8de85b71411477630185cea3b7023404885410a9a174450a51bd8a4a04f42d391d7142a46f443d88550ad210c42948f7d13ed476642c88a51f21475e0468091230e150c8eac86523a7215c2b251d18dc20e3a8dec5a7027a0234045808f0c4a18043018a150aa6474444e87b9101221540dd8565123e1b842f8838f237a178a8e8c5a7239f1bd47c851cd889613e28e5c2fd07b9472643d887d10aa227c2b286db1f21471e29486a509b1471605a872d053a1a8416c8d4b097a092412381990071470e1a08990a38312f401c51bf8b4e158c21884f90a4a18a28dec19d13a146ee0ce91b98aa6178a8ccc08d011e0eac8cc51b787561cc28dad03f07cd46ce108820b01ed46c6045808f07620ecc4f48969235f0c4415d51ad829a06ea8d5c68f129d46a604680910bd617cc50a91871411469e1da83e6a34b0a7434e51a38d4e25a28d0c8690ba1467e456832d20260e3a8ced0370e1d466e14e839ea33327448cbc991232b0cb41c751918122022c8c85193a06e3e428c8c52909b1463e046808b0371462e8c58864a31b05344c8518b913e3e428c4c7430e610e4619883c10721461e2a185d0a30b01ac41a90051f96401c007825aa307024c08580f6a303007c125517f8bde179a8bec05d017145ee3bc882e9a2b1194684d0a50101340e68a8d0305e23422857c1fb023242ba8bcc06911323d840b851778086040414180809a2b0b941718d14a2eb17dc0f2517380a202e28b8c13103b945be30c85530bc119360fe81310349191e326872b0c8d45b60fe8176a2d707bc1a48168a2d3154c2f5860f0bc1459e09581f5037e06928b2c0ff0092134c0515163834a06a409c85e083ab0754398516183ee0fe410f515f82fe369a8aec0df0645456e08d83228cf319e437551598afa1baa8abc117039e016405c81610bf245228aac1d703aa43a28a9c5fb0e61454639f8730a29f20dc22e4755811e0ba43aa4fcf9f9e096a82bc34920ae1e7c12c514d80b23fa40e784ed059e18d48a4821aa2970bdc1f99140a28f075c8a391498816100c398514783aa) (q (ReplayFast.packedGroup 6 0xd244974ff99ff21dac12b8838a21b0cac88653658fea20649b1c31507d54d8618a89a0a6bf09c41398d04a6b703bc075807500e24d6a9aec07500e2152c2cf535b8b3e154c30e5359904e10d299ec8d1267a237a9abc5bf245603bc075807500e2187438185530b3d4d56038935300de339a9a9cdc902f238723e6c7cd04c14d46013801b02b94d3e07580dd269b087c1d8821899d701bc675534b8df64d2a510ca2110f14d2e31188791e2e4d263568736a68f0f949a2c821118d341e1388d069f830ecc7e053438be206740ef53418fea0d0299fd33512994cf612988f4a5fb03b406e8324a5f74bec97e533b8be21cc26eac07300de37546e3827b19994ce69479022a66f09dc1398e9aa66b01d40398682a6673d2c0108266a6631dc4419845d001201fa3a4c74904b54cbe09b812d03bd4c6e19983ab074142fe07f81ed0362172488790bf26354cb6112932b85de096a994c15d02ae17ec2b850eb8a5e43ac4275327905220f2992c67724b94c8e07980e3043d4c86358867ca63f139c98ec427098d4c6e09181b1031d176e2ed8804a6333ed4133521d870e0ab498c818d000a004c90e53198f663f943ef877d051a001c04f5317875a3cba98ac5c90321487616f921c917307a445c531380d207c43c553118aaa1baa987c0dd01b6109c0308038a61b17742d0530b85ce0982984c1ef02e14c1e2f784b722dd4c1622c930380be1972980c5bb0c8a48ac29e52ff876607848ba812b100946c61d491b0a5fb233c475814d11b54bee97d8903028e244a97dc14502862602017c07304d200bc07b52f98b9a4bde43081b8a5eb0ea439852f38dee1c3a978c54b25df1c2c37552ed8e863d92949c6db0dba4a4a975c5f70c954ba60fc9214a5cf07840ef80590175136635084d90d354b9625f84f6a5c70a5c34e52e18d5202743c7884709b94b7e3858598a5bb1cac25c84f4a5b700e42a8857302a6085a96cc6030b954b5e7fd84d6a5ab0ecc05a82d6a5a711042298038a5a30ef41f352cf80ba02fa966c6f125454b2e3a08f56a59311bc34152c78e021c863a08720a58b3dfc19f4fcf9f9e0202713ce271d560d2476552c38d26195a960c5bf24e54afe04c80950be2179295ed2170c494aee2de9272a57340bc38852b78d0e196295ac5fd09e94ace35a86a2a5631aac39c52af89a6132c6c952ad913a1fd481152ab86821ff44538f90a55317042b852a78656050c1a0529d86560d023c4c7070f114086120832b253a0cfa257c5f3204112b625684af0e994a9637683c107b547fe8ff8728a5473d6c80f52a1913a4a7e3fa901ea53b1ff44539298a5371bb481b92998d1e1c4294bc5a9252b150c2b252938aca4a461a0928f8ffa216a946c54d0bcd4a2e3c787630d95223e447878ea5130b5c07380db06494a1e3c787630d9d4a162688566a50738040d88d9aa5031a94457527f8ffa49a23b3c767114d49f604c80970d4149ee1968f76a4f3180c2e65277807a01fc82c88889f431be419883b71f4149d601680e502ed1d963b28564a4e71c0c3915271860e1b3a937c7630f1d474e8e9875aa4db46fc2b1526b8e5e105a934c8a70e21499e0d88d68a4cb0bec11b8268a4c70bd492e526180ba02ea92fc23b0dd549761188268a4b747e41d980b8a4b314142108465213a12d292bc11b0a7d495608b8405063d494e28484210cd61192928c66b08c5493e1418ebea49b0bb40f990069d1f3a343108e8ea497043416180baa49307fc1cd81a4a48f1bec39c5245822e490e0fc80f6a483045c91fc1fb01ed48f61798322a47708cc15348bb9176226a91cc5430b9948ae038922aa45b133c2658d32870348b41c0523786223cda91ac6cd24671d8c451522d8e0607e491652319a7605f4690522d843e16f439f922ca45f1cfc38185bd245b0de4391522b80ea166a914c119021634e2913c4ff1a13342423150e587ea4392912c03d099e0282911c5c909614876156921ca443017c0ae521f8eee027a90ec09f0efe414a90dc1e9024a063290cd059013d485e43f88aea1fb013487e5215812e0bf407b52138ac216ba0a8c56102a201fa3c9c121024a348a0a8c79302a1484609b88048e971d2c3b64fd980d23f62907c0630071483638486eaa4170c741d780ad05ad482616f822705560a3a903c50d0cc61192902c1ff07360bf41eb5203876a0a2c1cf4327821a02ea190c32701c20c828f9cf7f103541ce8398410a3630f24199839ea3230f047898f190e753f062fe80b503c932ce17b83e09453148c79f4a219e2e1cda504c2531d61274626285e892d31d04398491f8be615c21f4c12b0349056e0b0801f02b506d60da87bf01160fa448f808d037106d64b48a090dde22bc0da86a513a128562258656836b06d434b8a2887d30fa451081b5145227de39f89e887d30fa450a81b51452023404891dd10ce211c34b86570862112c26b89f693d31a5c7ab4969836a28a44a7c44f0d2e195a1f4c1b5145217c44a787310e8227a439f8a210116023c1f489690d4e0c4415d87e910921a5c8c889d18cae112c4fb43e9836a28a42f8894f0e621d044f483e9027a02340478cb313a20eec1c68fc1101532ce0ce81b5145217c44a787310e7e28841f4808d0116023c659829d1a953dce17e83de932315342b8494f811a023c1d983ad12d226444e8832d071e) (ReplayFast.packedGroup 6 0x169ca6ec14d285d536e02d80b8a9b30caca6754d78b4e50be949942ea9ab169496f54d38aa647b2a44c3bd2911534637085669f533ea438754cf847e0cfaa66d1c90c51532e0c291b8a99347fc2b354c78de2464aa62c49f00ae129aa61d0ad118d530619983d5073d52fe7b5839f03fe069a9bcc32b26f152f605982d6a977022c0468d5d1aa251fc046808b036a49943358d48a9731c1c3755409a812166aa5bd4771f2152d607983de92d30ebc4b454b3877a514aa58c6ed0de22652a57c189232952b60ff83dc91ef218c47b54ab830a4652a54c32b0685529e0a38340a94b1bd438954a38aaa00e282fd05f1f211c4e0a38712a9431bf41de87388d0b1c1c3424f959f2a444293dc6f124f53e161dd902d1f0a4442a4fd023293b3ea48164f2b9e56461aa4dc4270cad462e37a85a7231651d2a4cc68926925136a2688c0a5e71a2497954979f2e1ce2a4ac44b25853ef635686891f79524e0fe8131034d50be7c8889d0fea2154a1754918dc21592a47c23f291b10c432e548ba6f21c52a44c7f7253908b6440875b113a3dfc1168710a8ff1a44a3f54879b0606f2a42c14d0689520e3488656a37f46fc2b353498df64d22a40c7030b7e1662a3fc7010cf951f67bf8344a8f73d2c2505479885a00d438185a326220ccc0bb5477a7122272a3ac54325b13e1e2a192d90dea3e1aa39c14d28d151c601c833b28df155c375546d82e651ae2ab813aa8d34a748f983eaa8cf0fac81f8710a8cb3e2443c54639efe21927c3cf870e2151860fa8412a8bf169c2b4545d863a0b6aa2dc0f1043d3de67bc8714a8b346547ca901e917722ec7c854578a6e1714322545588961972a29d1b51e25514622b944f84921972a26c89f2059512e40594499efe0d02a23c6ed0dde3022a22c6ad248d510e0fa80f6a883115c27c543f91022274816543d87764052a1dc6f5253550e61798324a86f16942b4928f068950d6095815ea8671bec1298884843b07d410e5431a0921ce2a17c56523ff1b841a050378dde05348ff4e8f8dea464a745d0370e29373e2d28dcf0c423a3c2b08dd29b9f3a2c2b08dcea85b169c2d48a70a1d7040c87552ff8bee4bfa90ec2e32439464637e91908eab07ac3aa533182064cc2926c06b2499489e0819226a2f307c48bc505785da415a8b0c11722c14eb602393aca62b07b498a52e58bde4b92928c50d24a1443e07f910ea48b0bdc922513d81fe44f2146c2e9051950ae28288aa91430bac450489980da226244ac03d11290f6e37683daa55317cc95454218be25082258c4fd09614e36100938ca78f08049e353c3895e4f0a9bfc5fd26fd50a617c8f44a84f0ef47d15425840e423292dc10f24b546ee2f891baa2db04c48b6488981f6222279ac6ed1e69176e10085daa5771cfc95d44ed80b213b2794c2fb1e51508e3358748a84306742f2541f833a50762f186e9074945162db9144a83702340479194a833148ca0bc2ff01ed505609e8344a827023404885410a9a174450754118d121c42a07c89f0e214bae10992eaa81b08c4133540b86660db2a04d2df2199501e17a826ca80b08c41355403898e1a82919c6d124661c52a00c1010e914ffe3748370a7fb1dac03f438187ea0e029fdc41b08c14fe608780bc8e9334543a4530b84524c2a941d2831cad499e9338e3ea7ef046c08b8646a7eb1c2433e5219807a48622edc1390bb54fce3cf816ea7e308941768258a2e704248b953ef8a9a178a1f4c20107d14fb607f8503116d3eee37a8fbb0e6d12c620e84cb09614fae1f083df07520e9290cc0fb243201f29f4c1390bbe20127fec1f702163ff29c6c51b27193f260988fc8a7cf12f434d53e58046109c99453e382520d540bb53e18e0e19f29efc20307bd4f7614e82d2910b1ab439c88c1100622141a586df0cdd4f6e17a8268a7b3017405b53d789a6012407f84ff0836446c4179005104e213c21a85a90a5d1d36046812503d21d329ead00508b94f4e10c92ed042d4f4647885a726ae23e2995c66b26554f3e2fe81e48f8b1f143bd53cd838202e29e5c5430ac53c6639b8f191f214f2609e84aea42f485c31453c78bba069a9e2c34724094f0e03880750b3603bc07591a90c394f063748374a77f04840b553bd83e205aa9ddd03f0e294ee631d92eca76f0c441f550f3803643ca9dac2c7016d4ece2fd91c2a17f013485f53b181de03b435a53af8e0e168a9d6c2b301454eae30688150f454ea641793a7907612ca1ffc40707fd4e9635683bd248d4e8e1d681a6a7431ff41a2539f8dd21b9c2d1539d8e223ea41a0539b820209dc17088391fb21dac002807ca73308a445a5395804e006c9ca4fed85ce3fb2800c27320014e5e45d902ca72b0ecc0ab53938a96247a68dc2a70d41332668d84d119914e460ce938f86660e82116c6dd068108ae116822b0dc5341e41990051ebe401c006816a99ff341c67f538d8bba18729c5c2ed211d4e263fa83449b2302846c853878a9617e48f753858e0e4cd29c1c6f50e6d4e0625f869aa6ff02d427c537d87763eaa9bdc42109613f6e0f48fdaa6f322743fa833ea55b4ab438a537781d6037410f9354a6eb1fdc8114d15802e001c68a5343875a4d0a9b9c043212601fa9b8c8270ed94dbe0b381650e994db63b5936b9fbe11728bdd17b01411c8638283770e414da60a38568a6cf)))) (q (q (ReplayFast.packedGroup 6 0x77c09e920d068a1fe43f987fd0ec63c5c45386cb0e221a94a9f94a118f14836af487111146226c3b18f170d961a945e994a117d9400e352929a8e2f0ecc14e869d2bb21c5c0ce85f1283a0e8c1828207224d1c5e14e869d0d421474af384c7084e195c01580990e2e1a4c1d986b521f20384aed83a28e2f4f7caec829d0d3a1a8428e95e7098e10b42138657241a16841d987312bca1d1437394830e2e1ad40789002a7bf0a7434e86a10a3a579c263842d084e483432e823f006a00ac9ef95d9013212ac35583b30bee4544af2832928660b3417c8325236645d40f0813d030a5784a8b93f70c02173c43288691efe23141a187370dfa2f72a19d5d92bce4f7c14e86a10d3a14742638427085a195c90683b30bee4544af286e70056168404c84ab05ae02a42dd9432911f0c544475517aa2e32146078b7b188a0c54886543386f61a1c35595e3074606140ca80f70d6650ccaf583a3038239eaaf5d53f0dfa166430087372056173aaf4cbf7062a2cf2a19d51719522deca198c44abcf576414e86a101321a741d980b50bfa514496a84bd05b20be4123832501ba045c01c819903c157862da9220a89b51349c153df853a1a74350851d098e10b42138657241a0ecc9ef80350b4216ecaf055e587663dac1cf81952119578e34990f8abc31a4c87c839f0dce5752906c29d07660ccc90690f9073d4f7e14e86a10d3a147426384270cae10b401585a127be0384aefc6930d694f7e38695d9053a1a74350851d01321d148db95db1ed61b9c38683b30e8a46dcaed83a3060a3d4c9ef85a2abb70ecc0ca81cd01ee0be416b55d9853a1a74350851d01325764aed86e72bc2577c14e86a10d3a1474aec83b323620264263802b22460e8c0ca80f706360b5c0e681c112d20dfc20655df853a1a8434e851d2bb2576c373809928a24b5425e95432bbe3cfaaf0d5d9076606742f8941d07463d4c88c95df8d264cd2891c3cb224557762fb92ecabb702641d98f6b073e06540ce83cb01ee00ac263931707f64b52aecc3b301520c7416b55d78e0e19faaeac59f226e1662a62c4a7298a3d2a90cc2b32431574e07080df07bd57460bc9000ab9f0ef41f255cda68a1ce27c9c7010e7e17147d945338a7614cc07b444388863e4aae5d11f176954c61da9530ab9306741d055c78dc2173272dc543113a226c4318f171cb6173245dc6f5117557161d6819d2376186c7b955c38b6e470aae0c7e3103156fe2aa94b8ab7b180c93c902b1f4556ee821852eab73208c3bb55b785163c2aadad28f0acd56ce1de8c40ab6302c49e754a78656529aad7c6ef201d56b62dc91c2ab571a547ab55a98b521892ad3c6db0b9952463ad8f7710ae5242392c5bf0e49569644095a390324eda510ca210c495686a13959f9f2e539aacec6f1201e1b747bb559ba3e60d02accc2530cdd436e03a90daa51b17ec0ce928caa930674aa452c186f24b02acbc1df03c201640ae531986064c62acac65700c6092a78dcf1b1f21564e08c821f01e614faac8c311061e2d72aacc6a70d121ab4aac558f8aaa11a4217558d8d1e2d7a747c6ed1d1d562e188830f16bd23de47b85caa5971a5c9655589861e1b32ac3c30f246556167e6882eab070c44447528786224a1aac0cf9d279555fe18a8b26aabb5574abec05d03c555ee21893caaaf34b4c32b55778652533aabac357073d3dce1d28f73074155ce18886cc975b55cc5d68315165155ce188830f16c155c644088bf0e7955be2a986eaaadb1a3c59b556b8a4a18043115569828e4a5a964c7072591559e1208b7aaacb4f84ab1c30304cd55861958f76a10f16aca7c47478e8e421aaafc46f27c1476637c91d927953dee7bd8f90aabb077c0f1810b017554d61e49534a3271ca43fe833f0dba464a93cc54324f151062fe80b12881556e37e8738aab30c3ca955557861e0ada442c6fd1109555619586f90695554e3a29316aaa30c341f24025812a0094aa3554faa860e7aaa6c1191f61552e29486caaa930eb4aa083a103f2077a745c6ed1d15551e1d083a3012e550aaa2c095012e0e8aaa1c339067600e27bbc6f11eed55060ef81e30216087aa9fcb4d062a30baa9ec31107c954ee2949016aa731bd495551ffa3fe1732a9bc6910e4954d6385940aaa6354c42e6553386520cfaa98c185074154be9a38738aa5b090419f552ba46a40b2a94c6ad0d121b2aa93d4a1077a4d1aa92c13d270d548e0a681b6aa430904a73551f910220641f5551da8ee1c52a8dc5a5235154660a19488aa2f31141de8c84aa2b1bf41de900ea8931bb4a2455138dda464a8cec6ed233940c68188f90aa230ccc978550f827a06eaa63c13d25395126a63875b0dba5122a86c33307a60e7a72dcfab030a396a8fbc6f123ed542e1de8f36aa130ccc38286eaaa0f1d843885505877a4432a81c30707d53ec62fe8fb0aa03051c2b254ff828e52daa7dc7fd29f553f62a1926ca9f71b7419f54f9828e50baa7bc10b016d53d62d284a6a5234a442b454f38dee2f6aa78c5a7182153be37a94c6a9db0ccc3848370a6f3154c96f45df8bbe1baa936c6ef24d9216e9bc8f128f53216c3d48180a9d71c1c2378598a9d3169ca6354e786560cfaa0fc5f1075a507a9d0d3a10e51136e04e84daa3ef47dc39454e587520ccc1e483a0a9c73c9415e54e1813a22bc42484daa9bf) (q (ReplayFast.packedGroup 6 0xc6c07b56738286408ab38c5bd0e3d59be18a8f36acdb0534811566b8232406ab34cfad1f033e0481151b5a36a1c42b33c14325553b363448ecc9f1f150c0a285651f1e3eb2b32c2f92481566eacd95feacc737e468881791c5959863018fa2a8bb02a4a2e565fac3a0c8ab2ec3bb2a5d596e049809909ed596604a80990bcd578e9ef95e2acaf0d6c37556558dd247aa893c6e50dce04ea87ad0f50f5d00961d68095012e039407391270049594e08480baaca3111c32b521d81fa48722aac5f10aa9159e2a1856694e70eec539564f840e0f722aac5550bce45bc10080f6ac9b1c24341564ba39607e40ff81e0ac93091c32c564783ea2012b22c1e503c204ac9105643866e2012b20c0390332551ab1fc70b262158f61dd9497203d58ee2d68c8cac73183cb1b81c30c9158de30791b8a6a74d4c6735635865a589aafec2412bf958ce36e873aac630a2c888546f8e0e51bab17c1f92bca087ab16c095012e0e92b15c72d03c9584e04c9612ac53081c1d04b93877a0eec5c9562787760e2ab12c38306d9588e9ef96209d9f066c76756218aa64bbab0fc8750bc90c7e07a831eac3b0bcc17c869cac375104831561985e60a9aaf0c6592bc2585e0318656863f038c18f510f8092443aacac2352b295856a72837ea30300cc8c05613884e00e2b08c4c70a36166ab05d60b1ba1583e5b88253193d58362d38a7cac17387c674c17919d1582621684c6ac0f1fdc19f56059a223b4c13b8ebaa88f1bc4a235603a6b648aab00c30104d1478637e91e0abff0eec1f355fdaaa247cc80f55fb898a1a6aafcc387148d57de0cb85e2abeb1c24aecd3df0dd5412682495d8a66f00fc03f506f969e41bc5a04d019a0233c499b8e94abe70c3415a55f184820a12af7c241203d57b664083bb18d157ae1b881350dd5579e103859aabcb038406f83dcabc71c2ca3755e18d42418c32c55dfa7962f129efc3352bbd456603980ed27bd435602e90d48b1316248ac559f8aa61552680d59f1a01049e093869cabbf0cdc01c4b4f877a0f045a755db860609a278dc6f51e353c6637a8f18a73701ac9cd55d998ae0f04617559f84fa09c467c5541a15e166aa9fcd131daa09dc75f5517a5a653563858557066e1baaa45c5fb0aa200e40a98572a8f71804a265433816a4ad2a18d2df283b1c2c374836ca7f70eeca18838ca7ef1a948cfc6f1233d4cbe2d38c1aa41b0eec1c44d019d564cdc680519d80c20572884cc4f0782309a824c3bd0776308a7c3c3bb0712412439e4ed9990a180c6434ec38bee454273dc6a518b1392e096812f0dd5373e2fe91cc996f07e41ee47b18f623aac13d8d00919b17f427b45558be21782217c555085d1b8e196832b183d190e950902c83b3567ca50412783b21964123865700c61a8421381270a3a02641d986430be21b8c3988745119a1ad407680f10072066c38186eb025a5502466c5f10e021acc99a86eb007204b4997813703c6178c0fd91828c87109c28e80990766131c98f85fd25aa0be419280dd022e00e47e0812b03c10766321865525861a8428e86b5024e1a8428e86ab0766038407882f906060c140ec85f10e621a5c3a241d987660b5c96a853f0d4212ac38b84c70c3a00d421688cd0d424b542d083b305ae195434384ab0e2e1a5c0ec48f78c0623da197c3bb2889076611f8745221217ec0eb81d9065e1bc465b8e4b203e0cfc6398c6f18d2318437086031b9e14a447b4e4b8fe61ff47c487290d4a32546499475192132de65b832925dd32dea6a948a865f0cbc5f595e917ee300460983bb0a523b62197d02d065e3b0c44e831510c62ce459b94751669233640282470d0e0cf437586f30e064b5411f874506f644242fd81d7119a392ca8b8cb71cf60c54a9f8b7f0c065682725c711113a1fd480f94e7183e30747c38c1a919b0dec90695e9065e0c5459c8b371f0e2cd2197cbf317e23e1c5f741278d42147404c87170c86091c1248e4b024e233432b8427098e0cbc38486b3266a4672197c657084e147426386e30bee0cba466c6a10a3a190c32a88cd25861ad29efc07101d60f741b552ff8d4a1ca28cec5f7076646cc01c919d03364a8e05481e0a33b17dc07b81970c2600e4767c55b0bc53b0e45188a70ec6208436686a507ca0eec5f048cd8d4214741d985f70e62190c32a87171c96049c124824701da03c44668ec29d9b1a948ce4ec3898e00d42d0842d100a4aa476148cd8bee026426280390336156c4664ec38bee16ec96f86392b2d392e05a92d5097e0be419280df04224bfa321c3b305b20b4c05490a8824f1c5c1d985f70e624544350851d01320aa41238249024e195c21384c70dc6190a65bc6f118f2315c35292a28dc7147404c86e50ab600e407693350d69190e32186b30e0e1b8a3d8c279050633e2371c5f70dd64cd419e91b3265d049e28e8099024e1314371855b007203b4aef46e3898a17dc28e80990c861acc33886eb067a4cbc01391b28c8717dc28e832f81321ad4076803903362332093c6550d0e0dec11f83d90a3a1aac0d785a1098e00d4216833d0dd61bcc33894050d6a3cfc2dd80e101e220143218ecd1d9e3b0c65b8eab1d96392c9068229051a1ec43ed832f0246049c802834327f61fcc334c6690dc548367618eab1d96392c1c38be9165e1b2e1298bce8c8717dca3d85250c86) (ReplayFast.packedGroup 6 0x169c8ec56dd895e17cc2da80610ae15b6e1e083310711177e2ef83a4adb31be494c4e3b9c763592b6bc5fb0aed5b5604b82ff2cd5097e176825e9f8f199c1768fc698ab31541e08c2ca8471434a1156d3880a42a2b68c043083a13448498fa581f6020276acf0f076e3e9274dce9b1d4a3b541388ebe9d373a6c13f82751d553a6e74d82791d29569e3018f171f12569c39b56cf8bf215e29a2d34525a15b3632281190c915b2e3778880ad9334cc6948d350a1a089420d96749c7706c471d47c5808e0acc3e293acad670104b5956c785060212b62c26d04d20d7c7da56c3807a027ab60c125031d5afe1d881e0ad7b497c15356bb8a36177498e56b98b8e5ade28d931cad6b08dc33a82688fe3171c0d343198fe20c62b59c27d00f95ac63b8885f0b5d5abe01e807ead5b1694a8956ab86620e2ab54c20103495a9e9aa88cead4b023c0468d4a9b47140c2868da2ad4720ac3c056a187663b0ab4fc11103ee087ab4ec73f0c9d5a6e11b82fb04cd5a66a06805501c23d2ab4bc111043d46168c284650022005c45a5347a88a0c549a3569585f2420c79f569380d201ac1a75691897e45fab47c30304d92b065018ac0acf31cfcb3c47258e061c92b46c28b0d3d5a2e28d84c6ad0b1ba4373859c94bb5a1452e85a714b15a265e18bcb0b52297ab42c5ad0b562efab40c60d031e1eb443756718d5a1a2495255c98aa215c2ae2c8771185568626285e0aa93155c2cf54f98dda50faa58c0632c25480627192009e0321ec45f8f010c45500639f9670a7df0b84a0053b1a15e144c2cc4ff583ea025408c8ff4a6df086410b85f5229107560eb81d48ea7107402787529fbb07e47ee5367838e069a83fc06720fd4d460f893bea69f142c88d533589fe446a96bc09705f603da923c5052337108422e513b89a244ea818c131278d054601f815087e30ff41f887309e3307c40b84ecd8836158421a4e5b821e144427180b90046131a719c5291f31281e50388189c5f17b49f74e219d760d247734dff820202026e9c6010c490ee61dc83e499d720a421b48e580e233ac6e981791c41151635292d684ab1c0c4788dff0a8a16b412a88e511e237fc2a285ad0b4a1c2c915860111be236c1de95a1205e4e5a2a2c99504aa381c2a289210e1626dca448257029a282a2a2c2551c0e1b9c07780eb0a8a180430e870b2b8a26dc4e994271c4b4d14aff4dff84aa37fc703935701da03ac2a285810e1626dc1ef83bd06f63b9a2a2c6f30e161c1c9158a270b6e1512703c70313d537fe12a802700361c346ff86011c0e2394385922b0b6e0df40ae93769c0f1c2c3798f91114e2084386825501d60374039807100de0f9c10f83eb06fa339c7398e1d04ee4d9a6ffc6f3206223c26fcc5f12a9137960ce8dcd875a0e82511c50d044a59d2504c4ab0d35281e40489e29407053494e49e3865a0e2a4e5c5ad2ccd26be198834a931f061480e498b80ea01cc0388e331c4a19ac717466981d6009c97a87310762069212ac25504af03bc07585b724561874227899084ab1c0c37988f104aa48ac3008257132a232c4c0425784aa1c1c47882570cd223d4915860111d6169c3568f189197169c818466991e2095c12a922b0c021bcc2d6903084af03bc075825524561874383870b0e061b9c47880dd00e201bc5138a0b26a223e40a385a92c16095c6fc934f0702572410c42558e0e1c2c38186f30b0209545138545932a26dc19588f1141652c407580dd00ea01cc0388027003623e40ae814704ae151450c91bb04324a743f98db71b9a371c78b866b0692491a2a2c1470c0655a42a18de51c0e19a44294257936e03b4075807500e6274c1f0902307821fcc6f08dff1e2e19ac92342558b021694383870b0e061bcc37388f101da03ac039898b12de26044c78f91113a229442a87a710fe09541d8825707c225cc1e0892906fe282212bd1bb130a180c72d4255804e006c0ae88db11e2260446580eb01ba01cc10c92fb0aca517c31285450c0a18a40c081831b8e010c081825704aa4dba4c5c5a50e16262c4d394f911bd262e3798707131616947c8889d0fea281ca5388f493170cac37985a511e23e4444d8f17113a1fd42c0868913161ab49a492a50c0627044fe91bb25f64a724c5c8f10de616947c8889d0fea0d040a386f31f22226c78b86e526923b3430188e923e223b24a3c5b726b91d2e3a5808091e323c44a347658eca1c3a4b2c331076e0d2a478c98b11e21a4c50148f193c6288c347898b11e21aac3738709135e4a941ed968313960ed44b28a1f8756466a501d3351315278e4c5807500e61c0434a868293174ec4478c9e311e24b2c51148f1ad02287c37b9299113a1fd435696832d0a262c4789023203e051c11f8a032d0f113c32e568592ca46944e556838d1e0c3c353952a93c7278cb40c07300ea1a124f1c9e3143e4d5c51186f7253259fe453882126c559f622792c2acf719ecaed4757844a1d5c9f854578bea515a998c4ff266159e63819670919b02d446652eb8e864baa9eec3ab27b94eb607e93acac6f17acb1b4ecf8be23b3a4c8c5ed13214f9621693e49ff301ac7fc536f80d24dba256c0910959409e37690269fe301a47f85073876241ca8a3c10f228d43c617390f09a0f01a468356778096106c2b08438aceb19ac45e932a9fb702347ed431d863a))) (q (ReplayFast.packedGroup 6 0x5d6c69488a11a825ad488d803b106a34847e590ab068e42d4bca8d26aed35dccbb59768af2b089412c82712f2734bca148d2c84c307bc03483490f9a401c7f787cb002609823e6c00d001e1f32bc8c2dd05ea0bdc6948d3104520d24130879f11715e3e14586b30d390d9669083651a615e3608b8d24a1af13fc2808d351c3a34f2829c1771a410c6616f82ab0632435c829517183e207b46908d2322e23492790cfdf2ec23c847868d352f17198423157899a5e3f9c6935787802a005c0b5879f04b55e1641988351ebe3f2c0b5801304b55e0e037811301ed5e0604782e9200d5dfe1398d2f06ba34a2907c429241d5df6697835d1a415dee3648d3ead6b0b7416f82e105ca34ac69496b51a815de63608d2caeef04449148cbb04fa3d36020976e8f870ebc16c474d87e634ba121c231091211f432d403baeb634a4170806d092a34cc20d8d2f216a3d34693803b093608941388d3909fe041499a874d105e20d4691900b0f863f2c12c8347069234c412183f5240a34aabadc8a11a820c0c33a826900423d32450c6ab11423484bbb975b1a595dde24a8d330a1a446c41a8fcb1ede349cbbc82f52eed5de669482ef0cd608941308d2f069210148978d3091435d646a08111092a07dc22d8da31a5a3dbc7a68d27003a228407a9777a08a5dd62028d2e914301bc84a909b1a525b244508d2aaee7106c27f845d009e5dcabb6c28104fe32ecbb68d2caee720dc3ba976f19765db4bb8c6c91a595dbe0818080aedb34bcbb682f902223d0abb6c6bd1a815dae343845b0a4a169424f80571e995da669d84931a655d9e1ae8d2eaecb14342315763810609ec1408d29281a349abb0c3571a5d4e660479398aebf1afc69f575d84f209dc69f8cbb2eb71b04bacc49b1a715d5e335850d200a1f2cbaac465002e4caaba9c10505de09dca11573f8cca3f3cb9f57519a42164c69e4fc99f9234ba7e7c003001e3f3a847cd212462423aba7c3811a5d5d3613e8d26917b401423143819a4a077409888bd1a4634b40f681eb1a7a34c41fa8381284a48a46d1c6c11a8122f68b68d2303d634946988117070122864508d3f04ea3dbc69348a1892a34cc244849b1a6a368c335841b117a22841a390ab1a49486e335841b0a1a1192121c2270556090c8299089a38a278a835d0890b4538ee45c906b2435315633886ea98430ecc05481e4947755448f9952c946f28dc51d85a7147d2e7671d8dc88b0b31541de83bb184115ee2c2857b0dd52e4e5c98b9507822e7270ec58b0b223ed2673ce8519ce05f470e532fa0925d341dd8cf7077a4cbaba6d1090b4e30ae61583c118a536de0be817f1b6d2b5e1d58ad6ae97169c5f985a7029a2beaba4cc8115fa05345fb568994ba5a222cbc5970dd55d1e9ef91ea95871c2c2ce4a5994b25d1c561814715795d1e0a181451711296652c8a2f029a2952afbc5f12bed5d162fe84f09c135d1470484d11a715d1626984cb1a6d5d0e1c38292ae83106c903527781f649da9d3d3a710995cfe177827b0f0554fe5218a4b029a28b28ead26524c60b627b5c38323d53a967ec8d071a27005422e4cf196163a9475f82731a252c2e585827b04ea33c2585ce95050233e256bcf6b03fe0e7a53aca3d1616051c56b47b18f6254fa539ca7314e93a4e2a191d50b9533de1dd83bd183d33d630e961f01ed33be09b81a499db33d467b8e9319da33d467b8e9319dd33de67a827f050209d467b4ced84f233b2b9ec6a90579139627285d32d6d53460a694d11eed5cee1dd8f36ae73152ca5c573788ee195ab9ac5290c515cce0a68f76ae6322bc3df81b6a4cf499c6e8572f8b5650bab2dc5f908aa596ab96c6f51f6d4d169a29426ae57113c8a2561f81d2039404c80952c3d5ca604980970e5a0b62b16c3a92c59566e7c585d0a46f1a9c91b44dd813a137271cc1791bdd3716196959a9abf357c71c81b11b8937860bc8de09d2709ec14182811d255c9e3bd9725a00a491ab91c097012a0ccc7b552b381d2039c04c809725655c862a585b50b3d428e04b809507520e8a44cc89921464c528bfc0350ab245fcb5485e0896f12dc30885e0834700d414e833b234a1a847b5851d0346131aa27c459289d4f7614e83ab27ba5c7e16c810d01715c761238ec6ab9b0eecae695feae370eec503ca072bfd5c66182869cae2f147487c57158c02367ab89c1f923d55c460d7917aae1f0fd4a12570d824205b2b85c6f924fe539ab58d6b100fd5c267ef885cae0f0674a725705a14a491ab81c2130c915c0614e91b0adff18042cc56fda14a020ab7dc61f0a7d5be67ef88249e8313fc7a09246adef13ac8be517b81fe491c267917aadeb07bc9df56f3822e0b6ab78c1031fa55bbe11994b0a36b1be48da56ed993e16b454c4aa38b4e16ac55156eb961a051c56c56e9954e051c60a4ecd809a3b32af8c6fd07823edaaccc6ff2b3140d681a95f0accb45fc1f485e085330a647b5562980b202faaf1c11104315086af180389d5f148cb324e9f897e50824d7c3c10df21d9e34689af0ece40b274cc2012c5133fe2a99608935f094c4d74cf59d3233fc67a4e999d3209dc1398e9e9d333a6413e8eae86335acc13e8318adcf180c9c156e58bd617dc0d356e38e5e0b5aae4c5fb2b914c9e20e84b3264e10dab29c0512ca55b862a591c30ae25b7e0308f6ca3b3) (q (ReplayFast.packedGroup 6 0x382485c841d274d4936281850d0a1234e469a8d3701322242897c50305e2401a84bcd3103e634f46928117212d43860358d2b011e34c43b5876f1072493469e8d2f212f34c40f78d2103d6348c0988d2504ba0e04202909706aa087c0e1839f0c1e20127e3c2f31f8d37fe13b8dfea173435c2928d371c1213f4297501b85f2406a165c2cb21c13d163558d2f1e8a0bcc34e47878f0e07cc6988d250e9a44ba840d0b91a5d1e1e86b850d00da0bac04790b710721e347af876b106e42043c3866b1a52498ca038d27068e010404095411a42344c78c4787811e0bac286806d21ae1e1a840c06d21ae1e3441b9080a3ab0bac1474a298cc228a469482f5064a0c8c7e1c3af23a928a6330866b14523502683cd0708b9097e1a493f304bd22867e5930a84db3f4c699425d84ba34e413685012f5109b61368d248f270bb41304783af26349a136c25d1a72435c7e1826d1a52079c45081f703ea07e465d8d211a461e4c698808d05da0d243c18ff104ee34bcbcc8d2d2852350286bc1032bf13f0e7e195f89fc74e9c2974fc39f8609b4bcb8d289f873f8c69a826d1a525d0cbcf97a31a6611ec69f827b21ae000c7e157a3af3e09b4694806b03ce010c7e98fc30ed6094c3cc8839011a0034691816903fa3482ba1cfe31a6a09b469481e7090a11e469f8d3304f65e740218d4120fe4fc604780912efe34aa999c0431a653f8ebd18d2504ba34e427f826d1a5222840fa81f91976348c698810311510976afc93332f46097469f8fe3092e5e7a7f1c26d1a520d240f3816f04da34a407887a11f963f8c13b8d2d1a5e456e7a28d24a0af3cfc6a04fe384da34a41a481e701e24e2c9f88fc50202349c6958d2d1f8f0b048ad425d84da34a413d8d2503ee07d40fc8d211a4634c41a4825d1fc6415c7af80070ee2020a12ec26d1a525d0c69281f71a4207e4698825d2f4a34d212ec34904f6199c7e3801704b95e5e1769333a66634c286bc26d1a5209ecbd38d3d010a1dac3b78799249a435c6984fc3af3e09b4694806b03ce3f0c0468d2303fa07fcbcb579d84f60bbcb9f574384da34a413d979d1a820324bd38d3d0a1634d4ba1876b010a5e9623f979eaf3b032406b826d1a52079c287979b1a7a08141039797a11e34c2bbfc6991a6d5d0e3eb93331a625ea406480d704da34a40f385071a6e11fc84781fd1a461a6469582292e855b4e08095f99a4a00ec65d50d783ce080c0ff90d71a413f8e0fb81f51a423f8c691533383f23492136d79d2d6a09b292ac67704d109b61368d4119765e64999426d9a4203c41368267068e349469781f503f607e469187931a7a34c492a8f1884db08c411b8d2b047209b406f8d2503ea07e469183a71a6234bc1c396d32bf15df6081850120fd57e66958d271a5a0b541558b1ea4ab1e6c3d1900b106e57e41118231046e349c695828d05520aac92a8d2cabf309a4b3d86611a6a142c23153339a4a07e469881fb1a7a4cccbd287351a814cce69281f91a6207d4691826d047208dcafc8d2aa1af1e4c0b5426d81be03c4bbf826d2666435cbbe577fa1ae348406f80f12efe32ec7a580212ece099abbfd0d71a4203c4bcc8d411a5e5e5c1ae940ca1af03c486b83472d6a32ec13697991a823494bcb81f503f608c492e87931a7a59ec3308d351e32142cbd050d781be03c413380210462435c7a58cbb2f325e5c6a050d7ad6a09b27a1c50d1a8109b60f380f119763d0c92e826924ca09b469397971a560d1c13e977f1a82023c1758d2d1a425eb48a08d391a4a435c08181f50f263fc27a1cf432f475e746904f439e8634fc33a8d410cee34d428697a31976037c07882670462349c13e8d2d064a5eb665d8d2f04fa34b4bd5c4051a495e8e69a866103ce0d1cbd14f439976037c07882831a5e34b47a18d24af4b5e94bd4cd3d2f4f07ec69257a5acf634d407882670a165e940ba8d20abcf080caf355f9874e57e2bcbcd27050209f469f97971a595e960f380f104d2099cb3d8661068e34d4bd1c16f2f431e8c41b8462af3f48c4bcec1f71a495e6669281f72f323482bcdc50d0a1e34d42bf8d3caf333494697816324625e6469f80f11e8a34b436084971a715e6606f80f10d7e3d0c696579781be03c433a9135064a49943e15795802234ac232866124c95e4e32a8d32aee75a6c0478d2aaedb0b04191576b868e099ab64c07524fa03dc17b96c8adfb198cb7e8462aed3040c83f575baf1a34b2840c66121015ad601d8d24aa830bd4931826d2efe349a87fc11710e542ae27e841d0965196e42790052235090e34c8d2a807700ec69f82431a6a42acb5a8d3b2ed634e424790b50cb542ae8558243114200ec69f927d00de42d4693827f2eda34b469c82f509325502855c8a12ece42aa121d0ff0486350401d8d3f2ed22284121975b1a81090e45082432cf55da6289975f8d7a34e2badc03b1a7e49f408890952d931afc69650ff914203c4121846f04d12286694803b1a7e04444508d4121fe34b47b78f4b1a4e015c13a86bd2d92120c69c50ff80765d7a450cd29007634fc4508d2d21fe34d424186c91a7143fe01d8d3f04f25ad469d976b1a72123c699841b0cce0b8485a8d27044a43fab5ac03b1a7e126485a8d39090e349cbb48d3491430be40889775064900ee2448d3511423504bc9803b09fe5d6201dc4951a66) (ReplayFast.packedGroup 6 0x1d3412e91208f6705b49cc8d348e9b05b469a850d06de34a433581351a4207a404687b5023e0d1c7f7867d82da34d409a8d21023e009c016825d01f2435c07b8d390a2a144469e91791a6d0dbe019836f0cfa5b4c9ed8d2c8cfb06141b7867d00661ecc999467d82da34d409a80330a1a3504181874d04dd0dbe019836f06025d84133436f826a061489380330cfa435cb698d391a5a40ec17a9141066e5eac1b7467d8cfa34fc33a8b7902da34d46a093998a1a4cce09a8d21011a07a4995c11f0f6a3fba5bcc3471e8919f60c2816d1a6a04d4013802d04ba1a1c33e830316f245ae27d84ff280e03da5bcc13502da0614343867d06065d9c69081e9011a01a43da90b71ebe2de445c467da24e19f28a5c5131a7144861f983dea1cb0bdc17e8d2d1a565b4c13b939882db11bc0b64f45ad361a722cbc1351a42009c016825d2242046c6989095069234a2136c6c1223235020b6c16d068e04d46908d2f1a4a09b4694834921ca34c21b9c39b1a5509b6019826a82db04d469087b5023e05b427d851f0a32144c69e8d371a7207c404890d71fdd05b609a816d1ebe1dc4b5a8cbb04da34a41b98d2d18aa48c423c84850b2e34ca62ad6d31fa65b1c62a4373806609741b982f51e8909b6b5a8cbb02da3d7c3b887a11f961ed4869826d1a5a03241b9426d826a1ed47ee827b1a7e121423d923104d93f767ee8080a1a709dc6ff8fdd800e09620b6c1351a423f740f88d3d1a4a00ec65d81351a42047c2bf923102d93f7609a8d21023e05c22a4c27b1f9e15221b9c1351a4201a43da811f1fba0be417a82f705e635046948d311a5607bc0478373200e435c69c847f090234fc332930b1f96120c3d08cbb246245aa867c79f26153f76013802d04ba3dc6bc680f69e8b49346a0867b04d12de6019976a91571ed408f80331fde1ece1a3826a87030c0c33d83808e9b0cdca354597a2ee34fa1c0c26f068e22e21b4c7b310261f7c3d787cb04520d241468259061a434a09ac133026a0da42cb8d3486d30da43a68d41060634a417f8d2b0f6a0be4696806b0262348c1828d31070e5b4c0998381011a04d408f88ab03223f9485b850b219e34f2455c01f06d203843a68d41060634a417c8d2d0f6a3d2c65d806b2da60e040988d23011a171c455876d20c2141427f8d371a7237fc79c933291570da43a68d41060a04c417f8d231a6234ac1c3830316f11d363a688aa96f334a411487b52f311d363a68d291a5e04cc09a803306ba52e4135474daeba5b4c3a68d3d0a1e2de41c0806b0262348c04687b5200e40143c58fcb1e8a34d433597549e8b0e040988d23011a1ed483f979d0086315669f847b1a651d367b896d30e992de665d88418d7e1b04bac8d3e8e9b0e0403581311a4602343da90070b265d5c69a438186d203d407081311a461ed4013802d018a07b40f58d3d1a4a34c47a9803b248a0c046a08cbb1a5a34a413b8593284634d21b4c3691a6a04d4099859686d30da46a0874d005a009c12e838101ee3f7469487b51a4a03e401d942319750da61c086b504ba04c409981352a8234c41b48d370cc219e44208d3486d31a641b486ea90831d34016802704ba0e0407b80f91fba34a43da85051a4a00ec3a48cba8e9b00b4013825d070203dcaa08d311fba34a43a68d412eba34b4697835907e6574a3a6c02d1fba34a41c097971a7e04d40998c550d690da61b493ea8bd31464290869a87030e04aa08d311fba34a4098813521ae5d9c69c8d410a2a14442f4874d108232ec08088ab9a5a3d1469248419a46435c69c85111a6e145469e85c90a263504420849b0d01210669490d71a72144c69a866b16f11d36bae8d2d229634ba1c0d5411a621d34697835907011d3627d80e32a8234c47ee8d2900d604c4691808d0f6a1e2c803878d1f96401442088ab1a825e4c28c8d350cd65e7c00b932b2eba34b43a68324af3f13ec23257938262348c04687b509f63f74694806b0f1a210434d88ab89f61484291851d1a6a34f44558d36aa833f74694806b0262348c04687b503d65504bb3979309f61484291851d0f1a34d469e8d37108222ae2e488aaaf2704d409994b92f255e668058292af2f097413c827b1a5a5e0c65d57938d6a5502bb3c027005a097407c90d701ee145c69c5541804e00b412e8d412ece03e486b80f71a721454aa057679a8204c469181eb1fba34a4035808d0f6a3dc480390052e8649469288d34ae87164caa0c7351a793dc609981310a1e143469e8f711a693f76bb38fdca80f48a469247b5a9aa1ed416e8fdd8066099a3dacd2905da34c41708d2d005a1ed401392451a491ed669482e11a5a0bb469882dd0f6a3f7469247b585de350428e8d370a4234d421085231a7a0b9c69582ed1a62035c08f83850736348c2e493150f6a210425a53f3a46234bc692835921bd415e0f9838106b234c240ac6210a02435c42888150a5e13242d085c71f921832121ccbb0c42140486b82431a5a415c69f847b1a663f4c7e4876b0eea21b4428860d1162171c26485a0a0af146435e90568487090c69990f988f65dea121ccbb00ce140486b8fd321f21dbc6988fc90d825e041218d409f9307c40f681f31a42348c7e48d30a1f3146436090f91a8142e603386210a02435c41c884b116242e426485a10b8e03629d3c2370d39382628185251a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e34017416f8afe34b42c98e1d1a4248c462a876b0f3209ac1348347060205bc0f78d308f9b0974bc690948f6b010407c80811a4a09f408b8d2c8f6716949f947a384ee0b84b69813504ba1dbc3e5808521a648c43d0c34702ed1e0e69f86731a8119f63ba85a504ee0b84b6988151a7a164c317826d1a6118be69081ef211d119669f8d2f06d234b42328d248b2f49f407b44658a2e097401d81191976119413b8d29060619d4017446582325b4c28b85970cfa34ac3b587d70c5e34a418184648cfb00ec65d8081008601043c1462f826a09747f08fc5068e077469083491a620c141fa90f08b2f00ec65d81190a2e097404b82ff2daa21cc03a8d35092e48c404290a5248e5dfa232c25d00e619d496b925d1a56482469343699a5e50a469240c786d2348493e96d31a5a435c69c825d00ee097c4488d350192031406385971a7a42c428a80731a525e5c33397872f0a11922cbc3691a4249f4b698d2d21ae34e412e807704be224469a80c9018a165c1b3846300e6199c6944597906620dc7af877502de4ef41a380052ec50dbebba8d2486d33494b698d2d21ae34e412e92312eea404212fccbb2da634b417c82f505e635046948d2b0cca09ec7f687d1106e494465d96d31a5a0be46a082f71a625d0c69296d31a5a435c69c825d1a4234bc202825f202248c212fd6d31a5a0bd469482f71a6209ec17c8d410cca031412f436784ba03e486b8d3924fa5b4c696901b1a82224407b8d350a22481c2108d3684c33f7c92341718236406a0b6c5910dd504d601a816d1a6a0da4691813509f6142c28284ff1a7a34dc69c85dd098e14dc9c641359a4a05b469a867d1a5200b401382611a820d9c69e8eaf1a5a165c01d8cbb27de198409a8d210f6a01a40b8836f27e2440c0f791191a61165e1308d410cfa34a41b38d3d004e00b4692803b1d5e32ec13b8d2c84c334940b883671a7a098469681351a4219f4694836f0f6a05b469a866b0c5d09860b68d350cfa34a41b38d3d02e2009c0168d25007642bc65d97531a7105c633e8d2902da34d409a8d210f6a1e8c0b887b31a8219ac1308d3105ee0bf46968d2b2eba1b047f68d390fa220dc929921b1a6e3ce4699417181ea19f469483671a7a05b469a81351a42047c06290d72da634e4696859705f20bcc0b88d411a561e8433588a08f6719f469481351a421ed408f830505fe34c469581ef069220c23d1c67d1a520d9c69e83691a4604d469087b5023e177469b80910f461ecc6a083051a6207bc84547b386d2348c1b38d3d0bba34dc2e3867d1a5205b469a866b24b11e8e07a83671a7a04d4690811f018a435cb698d391a5a165c0b8879b10761e8a33ec67d06d2348c09c813729711e8e1b48d2302da34d42e385dd285634da33ec67d05ea34b4b6981351a420c0469881ef05f634ac04788aa8cfb0da46918139006a007c013802d0066099cafa826887af187c297436f804e00b412e80f921ae03dc28a8d3886cf00cc1b78d2907ae0c04bb5836f1a520f5c18081351a4207c40b68d3506d2348c09c81370f6a047c0198f190f4620dc33e8fef00221194330826f06ce1baa33ec0330cf90f5e1b78d2900660f5c3d996d31a5a0bd433ec67d0cc209a23d9cd310f6605b469a811f026a34841eb8f190f4620dc3ce836f1a5207c41b48d23026e01a43da80331fde5e040088d2b08ca0bec33091eb04dd1ece0b68d35023e04d469083d71e321e8c41b879d06de34a40f880690f6a1ecc7f797812f291ece1b48d2302725b4c69682f52d8a198433e43d786de34a41a3813502da18041b48d23027200cc9d7826a86df04d4690836f06922104698436f86de34b40b68d3507ae350433587b3026a34840f887b5023e19f43e68fee90830dbc696816d1a6a0f5c6a0866b0f6609741a391211a5d1ece09a8d21023e0bcc17b8d2b1a620d248678f188c5f09846988d2f07e641121ebc36f1a5a04d469081f106d2348c3da811f04ba0be4bb393f11fde0d1c1a48d251a620fe408b83d70332085a1b7c36f2bf1155e335975d23090dbeb6981351a4207c40b68d350f6a09dc8c2866b0cce350469f93f1026a34843da81f11a5e047c7ec8fef24620d1c1a48d251a620fd48384369805a18bc6968369004e0974b69855701ee05b469a836f0e9b13fca03436f86de34c4016862f1a5a0da4013825d026a061401a801f0e9a0d1c1f0954328d51d3604681351a4207a43178d2d2da64caa1b7c62f06de34b2317c74d1a82009c016825d05f25d9c7b885578e9a350409a8d2103d202340b68d3500d21ed427d851d0f1a34dc41b919a86df0da4b69836f1a5204d469088a902da34d4013802d04ba45aa1b4d6d30e9a35041b78d29026a06148938d2103d205b469a87b5023e097418282ff1a6234ac1a4838706d24ccc0c8850b09fe171c69e8d392032155c317474d86de34a409a8d2103d205b469a87b50cd614343a688991a5a5b4c42087b319760d248728d3091331d340b68d3506de34a433581351a420bccbc88d2a8e9b05b469a836f1a5219ac09a8d21023e009c016825d0e9a2de407c90d72da619f407b8d391a5a0d2428a85111a6234bc69e8d3707e643bc44c4b7982da34d4286836f1a5219ac09a8d2103d2023403487b50f161e347e5883716f234b4bae975496f304d4690836f1a521ecc69783491a62) (q (ReplayFast.packedGroup 6 0x3540c542fb868e04d412e816720a500ee01d8d392d6a32ec06396d3005e34a417082770e920bbe33582fa8317062c03883650a0a0bbc69b4365807634e4063802f1a520b84b5a8cbb04ee5b4c8c2855705f7199c2328d4085df00ec69c825d1fee00ec69c80c7005e34a417096b5197609dcb6994231a82119417f86671a563fb43e88fe1106e1dac23080091bfd062e063802f1a520b84b69818b1a8214342ab418b807634e4063802f1a520b84b5a8cbb04ee5b4c2328667116634dc34c8d2b1fda3f843b5808522ee48c42458d328077116c063802f1a520b84b5a8cbb04ee5b4c12e9753007613fc6a087490cc2062c695809705fe03dc0388d2105de232417d42ef83de0dbc698418b805e34a4b5a8cbb018e09dc17084ff2da61d2433097531a82116c01d822905de34c4182836506de348489f80950132348c69b81ed084234f42c187a30fb620f4149818b09690dbe0f891191a790d960178d29011e13fcb5a8cbb018e0b8413b96d305f7019c88142ef805e34a4114808f09fe5ad465d80c705c209dcb698067220613fcb5a8cbb018e00bc69482e104ee0bbc12c87d11fc21dac6ff8009229d0bbe0f78680805f00bc17d83030d390b2e25586a2805f01cc06396d32d6a32ec033825d005e34e47fb8d3701220bbc69a82cb0a0a1084141827d08ca349c6978d4124ba3f9ca06835d05ca19846988d2103de117a177c02f1a7201cc12e85130b2d0b2e0178d3900e609741658d3d0a2a165a165c505012200bc69c8073018e5b4cb5a8cbb059611946a082e506ca1d4483f86610082497469342cb818e5ad465d825d24fa03dc28b8d410cc60b947e488b2805f031c183802f2ee234fa017c0c7005e098633a8da2805f098469a80c7060e0974bbc8269108200ba130c8310cee0974290802e818f34b40638d3f05960dbc69c82611a520bd433b881484c30dbc69c8d2d059601d412e854904c2140c27e8d411a6e0be404c80f684c3152469682cb00ea09741308d4105f2165a130cd2d04c20bbc69582e706de34e486b96b51976019c3c3808f200e1f2c985878b0fbe08a423a82f705260f04698478785de34bc6969125212d15261778d2b04520b9cb5a8cbb1a5e0dbc69c90d71a5a0b2c03380f509f6147c2908d3d1a8211d482b81f11a4111d6047878b0fbe2262177d6b519760bbc13988aa85df0dbc69c90d71a5a0b2c03a826104ba34bc2a4909b08ea13ec28f85190a42349c69e8d371a820894048932d05de3f2c3e188b48a9334bc1b78d3921ae34b4165807504c2031c69f96b51976019c12e8d2b011e0b9c7f687cb1f9615243c380f709f6147c3c58d3d0f87415c9898d208f0f026489689508a9334ac04790d72d6a32ec03382f905ee35046989097225d11d64508d2c86df34b412e80c70596144c03a909b08ca1a72165c36f0a9234d40638d3f08ea1234699841b08ca35043c38d2508ea5ad465d825d04e60c841658d268f0f1434b3a8a230452349c7e38d2a8d030d1cba78d208a93410469444759a6a34e427f96b51976435c23a826100ce0dbc2a48d2b064a34bc17b8d31212e22f4bc0454984ba4bf484d447581ea0dbc192426184c234a41b790a91a8219ac69a82611a52031c69f836f21523504177825d00ea1204242847b1a7234cc2a4909b0d0234ac69e808f08e91a0612e807521365ad465d80431a72435c1308d290a061a0404c80f70b260bdc91890e100fd1a0669c825d1c12187c10f8d248a93147c28c8d3d1a6e024423ac47b1a66121469d96b519763f2485c43698a3a1a82122c273044a0104122976e86cf1aac34d42618cc20bd4931926504c234e48a087c30645098633092651a5609741308d4105ea00bc1b48d352d6a32ec3c38a291a79098617a91351f860c92063d6b5197649f4063866118aa0d9c69487cd24c63ed4693804106d234d43318d41010214743b582611a6d0da617a881522950d9e063927d04ba19943338d411a6a097e17c90da818f34bc12f80c701da41a2063d6b5197601cc694827b00ea34d403880c704ba34c4176862f0e9213fc6978d391a4a1014808425fad6a32ec12f827b1a5234bc17a915a84bf0da46a0927d0d0e5ad465d825d106a11d4694868105de0d9c84d80f71a56097c17b8fed1a623f843b580852e86348491881ef06925e6c2a44475906a0da493e868704ba425423a93e0906b49f412e88351a521f3417a92631a4e3ed46848d351122205469c4fb5ad6a32ec09a80c71ee342046924f199f6a09a2684d6b51976010427d8d08906b0da46a0927d2d6a32ec12e82ef06ce426c07b8d2b04be0bdc7f68d311fc21dac41a8d350a1a1d2241ad6b51976021404080432e8634cc23c923086cf0bbc93e96b51976097407a84fb06ce1d2469a88912ebd0d9eb5a8cbb026a09740638367106a3f2c88b817698ab5ad465d827b050234a49318d2696f3015c7a548ab9a5a349c450c2f32ed9226619182a923a920fe28e82f92f051e8627f90e2807734d469482e100da435c27d86c11a8214742918d371a7a0244210883f026a09740f88d251a4200ec65d9247106a20dc7e587750f423f72420cd410a3a34dc2918d3d0842024403690d709f608dc69582df107e0d968b881f103e60d9240ac8150a42350441886bd1a7d20c69d39254902b5e3412e802e82df097428f816f05ea) (ReplayFast.packedGroup 6 0x34a40028d2f1a4a0d5c86f4007800a34bc00383f51a49001eb5a8cbb04ba001c6938225005e03e40708005002604d43b58fe104b20d1c00787d7023a34b418c8d2b04b600ec6908261240a3fe40f48d22801f001c6938225002604d43b58fe104b234bc002802f01f25ad465d806705f6349441c83f5001d04d60038d272d6a32ec020801306c9001e009802f01ba5ad465d813504ce3494914826d0ed60dbc69980070fa23f2c41b82ef011e024469596ef1a6d0bbeb5a8cbb005e00ec6908d25245248c407c93131a7a15fc69a91012edd001e009802f00765ad465d82671a4a48a4136876b000e045c69680051a5e0fd49188259068e41c4bbd4007ad6a32ec003976e84db0014b5a8cbb007634841338d2f1a4a0fd4009802f01f2019c7f0800f10720bec0f48fc51a4634ac1cd95e4801f023c046800f1a56348c9e2825884cf00141338d2507ea34ba133c11d1a5a004c002803b1a4200bc07096b519760974130826703d207c46918d3d1a4a48a4177876b1fc209b469a97531a8250941a383dd1f8a0dca136c02f00763484692922903e234f400286c90d821e0c13642ef805e03e4b5a80851975099e08e8d2d00763484b5a939b1975098601d8d21005e03e4b5a8cbb011e02340668d2b1a464f143b94013805e5ad465d82772eb50016017975b000a5ad465d801304fa09dc2308d27046234a2009c02f01f25ad465d80670076348469881ef04c2401c3e5879d04ce34a41a4846500264c22133c0052d6a32ec17780411a4e08c401780e104cd0bbe002803b1a4234c40f796b51976019c01780f904c220e43b580e1281a116c6934261800a34c401d8d21005e038406e8135011e02440078d2b1a6e09846938233296234cc23082ef0ed63f84232940d1a5111961a4825888c300bc07096b5197609dc1338d2885df00bcb5a8cbb06de501a130c0050076348469896b5197609f41308d29069224c2130d773000b34c40028d2905de09846998135011e34ac11b80911a6e00bc06e94b11a4e003400183470076348408e8d2d08b61dac3cc930888b75ad465d827d06cb00bc07c808082d305a47e896b284c300bcbad82ef011e34ac017940704c23f7cbbd8237005e0384932925506c90986b5a8cbb0ed645dc69f826124c90bbe01d8d2103de00bc07c80e12d6a32ec0338839200e1dac802835f023a0bbc6968d3306de45dc13e8d3f1a4e4c9492e83659a6a19843d0435fa80e00ba177c03b1a4207bcb5a8cbb005e03e406e80db026a04746968d2f06a60d7c1218d27008209f483f42438462483a08ed78d005d00161a3803b1a4234c40f7802f01f25ad465d8067023a4e2c800827b1a4e34fc12188391fe21dac002807e848700bc01d8d2101f25ad465d800d02d219547af8d3303171dc47e9411dad6a32ec017803b1a423494918824d06d634c407c813504ba1c2c45483751a460ccc0d2820f018f16fc1c1403b805e5e340638d350b2634f42c38d3b2d6a32ec696803b1a5209dc01780f90f46213c08e8d390a02188429790f90d9248b43608d331a7e34dc6a0836f0ce619f208ec02f02323492063cd2d007634a417096b5197609dc063876b1fbe3f8408e82ef04b6005c230411d818e1dac7ef8d2d007634a417096b5197600bc13b8fe1026a34e408e84ff08ba005c12c834703b9031e09a825d02ee5ad465d8d2d007634a413b802f01f2037406d8135068e1c2c0638d3d0b1a1ed40408d270086116c7ac920f1a65031e17096b5197609dc017850b1a4a48a4bb790d30012453c3e8403b826a3dc2017c03b1a6a1194017851f1f9234f2017c03b1a6a01d4b5a8cbb018e00bc69482772da6097423a8d31242a34ac0c586611fda3f843b582430b0e34ec3d980848487097401d8d3500ea11d469892151a56062c2328d2103d2348c04a978f01ed062e23a8d3108ca062c69c80c7048634840f8826d1a79090e23a8d31031634e41b2803b1a6a00bc69480c72da65ad465d85870b2634ec69e87b30c42090c3d18d37109e14bc87c922c88eb119401d84751a6911962328d2b012e062c69c803b1a6a01d4063825d096a03dc17f8da2896b031c01d8d35031634e42908da288cb0d94063802f1a520b84b5a8cbb2da6019c04790072d6a32ec063802f1a5209dc0c58d390ede0dbc699803b1a6a11e43d1436f80865dba0c5c365007634d403a80c7005e34a417096b519765b4c033825d0a260dbc232927d01ee0bfc695808f096a401c3b7818a896b0dbc01d8d3500ea144c12e927d01ee0c14698847583de07ccba8436f9a820d9401d8d35018e00bc69482e12d6a32ec13b96d306de34c4240847f1a7e18bcb9f859303e634f222dc13504ba05dc1aa8d2e86df00ec69a851304ba5b242408d3e86cb097401d8d3500ea116c27d80c7005e34a417096d32d6a32ec13b836506de18bc69892150d39116e22d8d3d018e00bc69482e12da65ad465d827706ca0dbc3178d31007634d403a927d1ea5116e063802f1a520b84b6996b5197609dc1b2836f0c5e34c401d8d3500ea0974280850f0a0e34e46a08d37060a3fda1b7c03b1a6a0dbc69e850108fe34e21b7c03b0afe34d21b2c03b1a6a01d4b5a8cbb018e00bc6948277026a09740bb83470b2634f4280850f0a0e34e46a08d3708ca3fdc17f8d2b1f8a3f843b5818ba2ee11dc699403b8076))) (q (ReplayFast.packedGroup 6 0x48045f08c5915d648160a69488a4034c1c2a984bf2d223f0c26c864d240a3f4a80ac553189a4c1c25f8d9f2d223f0c30d8cef29710dce61283ab075e1cbc1d991930d4a425490083c118ee2fb457a9015029a18041b99022a4030ecc9005015a372061432690150b3608fc902c65d08f6196284acc25076e1cbc9a2860125a246e440c8185212947a638386eb026e45c2612c3af07560ecc3529193240230946188bd315be47a460c5201889609b28f4c14d1b891fde19583b70fee0d028eac6012995474e1d78382a3371c0cb70859ea32f30046308dc518f10ba617682e91d51464e397972aa30b09549ae517f877622ea8bccbe726fa2fca8bbc64d23713fb60c291968f3f5aac1c490dd0f3e3fb28b8c1ab0bcd45ae1e08fa2a2b71a9cab947cd866e1f3225dc4bb22fd454e1d8945ca1c717dc871514f83d648728a5c277249d44fe282937aa26b132c85545738be615ca80dc743203520fe04c883ea02307dc80844b78bd612da899c0fb2d5d3e9601e8fa4a25b1444900512782f64d42892c07325ad44862db91e8804b00c401251198e7e515a45ac1cf116922f60df88bca22f022cb5241fd8a965b720d6c1fd0359440e08796f6a2030eb4b2045558aa6155287cc3372bd543de3789192a1e31a9c94350ef885651e2872c6ef1eb5438e396963899d305ec6744025803a0092870d3ab277d148634d86a10a42505a86fc3a92a8d436e085917ca1af1bb43788c0ea1a7042c9e64fa780be3e9a867c2ad2d8542e61d683b32c3134ae0ff921487df0fbc69546e58dca4ffa858c44b09e13de62d68f790c4942beaff903f1a6d42a629284ab2e8934ce6998882a14b17b4b9546538ca61d1a84bc6ad2515425640496aa9f7b0f047de508f873a52f4aa1508b8bf64512840c70128fe1a0c838c6590606503215fc7e7057d41a6355944ca0af49941cf50538d4a552a827c265047915ce2e18572a08348d43884f838bee3e0a81dc6ad07b51d863b09298a0031bd494c9001114d1d960a28764a0731a9ca7c501b8bee5c0a7d9c7011f65400641095ce9ff31aec1f24ff18d4e1d6a7f7d03f2bfd3f9e34887209fc31a9caab4fdd829a15a27e9c7070b3d3f467f981769f97155426180f71f93186cafb4fc7813a3c9415f4fc58e0633fc3754fc38d423ed634d8f9f85fe1ad23ecc08f0fb13e5e08b821e9ee3167c09495d49e870c5440c904a8cdf1ab4a2295c50cdd3c86152823c9cf30cb41a14e718dde474a736cf9f069539ae37c8e2b8dda40e2704c6ff069537fe19888969b47154c6cf4d838c424d226a0c6970c3e5a2269fc81907cd34f619696069a77012421a96a301411b6636c8d39a5621a7269bc5ad239d34d62d694ee9a672084aff4d31910234be40c95fe9a5b4a848e7475980da1d62695c3fb0e6134a60a1814715ed349e2a684bf2cca15da692c11726dd348ea28962284db0bbc32e92e500b60b1c1364d218cea5a3a68ccfab1a2f22fc40488632b8e0e2a0d5c1a5035608042f04d0f9a32133c68b4a9981c244ca53aca75153205140a68a6e95332a640a18c069a13042c05e4ce58e864bd2671c06320c533862d08cbb0941336e140808326e210e265dc511098d315609181509547141c9114a8daede13fc9b64a7383c201640ef4a2980be016c0f14a23825e528a510c3ab053a068c38b94be92a3360c7d648bd825607d40d348b5821622ce02c80b89157180c51048a999261aa45e44899a8ca172a448c6a105b2210628e931e906b00dc15382ff27cd20c6418883519ca09cc738483584fa09c467148319cda338413b8e6a8eb35d042868758902b0a741d582d88fdf1a94a7c47d18de23cda3e6d4e523620f24098926506e90a1e3479299209e0a1a3e5c3b303bd1f0e9d1839e8f6b00d401181568f6705140a38ad48f471e1c583814318051e1e0a2814715a51e0e5e5852917751dce55196ec8ea3026428d923e8e9b14dc11047499c5637dc0bc8d0e8d470ea4208468183ea578a33ec3332c8519deb3186771b7205fc66d467782fa05ec66a462f951a2a442d38a928b2f576c34e45578e860ec473c454985ca1fba287c1f50431090e0398242896b1dac7d24475829a4ce42b444658d525382230c6a9013a538a22dc6ab0d390dce7cb8fa286df3d6ca9043698d4e1ca21b2c2a52af10d7e09290f686330a7435042fb86b60fdc1ef42ef897e1a82136c0b7021e3df2133c3ad22a5098612a960284bb14040f9883884b70c14921425982564d9a0b7ca73077a0f0453c41358762104a08ec72b2c5500ee02e9612805f0da435a4013821a0b0c91e400f89721a6a003c4e724c100166928005005e045c69682e31a620b7c69582e51a820b8469480d7000e3c843b54007805e045c696800505c634c41708d292eee5e22002c03b005e03e4b5a8cbb000a003c69a8135000e349491485010a06004c69e8d411a5215fc3178d2f2e1e34c2003c11d1a5a5ad465d82771a52047469680052d6a32ec003974c826b00bcbc68005068e04d4694835f0a0234f40078d3501aa00ec690802f01f25ad465d8d2d04ee1dcc2bf9230826b00bca038013801e34d4b5a8cbb0a02140c69e8d410cf605ba007c74d005d001e118802f01c25ad465d8269000e34b41418d3f264a19d47a18d34800f00bc070825d0236493469c8d4109fe19ec69a4005800e) (q (ReplayFast.packedGroup 6 0x5b3432493d303ee07e42cd8a3d02b63cf4914923195f22bdc6948d34a453372c7cc900d890259e279ecae9184a36ec7008dc11c770ef471d4a3d8a963cf448f4a35946628d451e900ca43b11ec8cd4a3dacf20eecaff88171e2e1a44a228a3ca2f30a2c84ac4ab0d41403651a8dcb147d3e66589864d161a34d45794f018d76412a69ad33925291b8e57c8af715fa2b34a528a3487d30ecc397872d2d9a19240fa93d286e70dcc2dd83e88c9b1934b75814502863022326ca9b147e053453843e98e5a1cbc1d58373076658dc326860f0aa619142cd8f3d0902195a1b9c72f2e560fa438586f31cfe0ebc1d5837305521b8ca238d350e5e2204456881920263e64780900f0c0246e40c2922913c63a3c2d38c4e9a6b511c69a8f99a1663c06824932f1d1d34d65fb8e8f0b4e2fba371c3ab1cfe0fa4383870b0dc6304c6088be72ce22f62371c3e90e160eac1d983730dc634d4578973318c934d61f4870b07561b8c73f83b306e61c1c69a9733162e2c5457189af156d34d61f4870b1cfe1c1c6508c9f187626bc5b8476984fe1c421f4c3e90ed2464c39785530bc639fc1d783b306e60aa4a23875b1efe34d48ea8f469a6b0ebc1d583b306e639fc30094471a6a3e64af68f009f330eac1d983731cfe180469a9447110221ecad48a83288e0eec780d571288e3e643608f369a6b511c3ad8f7f1942304c639966d162d34ce7bf91d48ed31cbc2a983e90bc618041b986ed0dea34cc4408d35075e1da47808d330b5a169c5434f019a661da4397855307d2178c30083af07560dcc780900d0b5a29e2806c6ed11021bd469a4f0186e63c0409e91a90b4a3a3a780cd330ed20ebc78085ad14ca0cb41b98f769e0334cc37a86ed0e5e154c1f485e30c020dcc4408d359e023a2a699c3af0ed22fcc1d58c53065a0ecc57d872f06e65cacb998c7c8ed31bb4397855307d2178c30083af07560dcc6998d350ed245e269acd330e5e154c1f485e30c020eac1b98d350776403269ac6ed257a16b45314d338e5e154c1f485e30c020eac1b9900d29f20eec699868f16ad34ce2a9872f07560fa42f183730c02403437a8d3529d20eecb958a7c87d30ebc1d583b306e6154c0c2864d212a18041f48d330dda220443d88bf243a405491894ef0b4a53e42cf91a908de48fc2d3868918e148fe3448c66a46345e431285a50b4e46a45f1521d86e634cc37683af07560ecc84a860107d2220445f9231243a45e474785a50b4e46a45f7523195f63a3c2d285a723522bda90ecd3306e61bd4b5683af07560dcc1d9909507d234cc0c286010bba48743768881117e4e0c37a91a92a261aac2d38c4f2d1a467a90ecc53065a5ccc747951b18f934ce1d583b3212a0fa430081851cfe0ebc1b98d32a02b0eec456900f20261b74b134d33a47e46a42d290151a662fdc19692309a6748746098d330c4948761dd86f124394056639901517d548fea2388810eb622b445788bf1efe404c3df923f15e62faca918c68a47f47541dd9235ac66589a8ead74920462fda84ac3b3075619340c28e7f075e0dcc2a9859d0b4a16dc91a91d524620cb484a8c68a3ab2fac8ea8c08a46b154c1d983ab0c9a16742d283731d1d48c637888ad202648c457e963515e548c637888ad20263ddc0a18a8b2c6a2a0a916d107203948a69148c232092278a914d01d25a23d1a911c3b72d55487688389e2a41f1ab48295201847e40a28eac6ef2d96206443d92010e521f048ea95ff17e547568ea95ff14c9475639781450c4a47540db5201abfe2b3284ac6ef184a524280ac6f125793fb637786f117dd39fe39689e8950b1ab4af843738e5a27a41b9462f989a18ba4c7cc590b4e31721b9c373131e183c30083ab0766464c35283af150a18bc7f68c4d8b5658ea542d0951cfe1bd47c8889d114a1fd443f9015189a2a14b398beca02b45fc3128c5c86e71cbc1d583b3202a0dca8cbc3bb268d42565758af5159e2c1419686f522fe4aac62c814d15d540562a984bf29aa45c27f6cb051cff3244600814d232d263e2a9872f06e60ecc1d591b90c9a47b456184850aa61cbc2f083b3075646e432691ed085601d4b2c92ef0cb209249ef437386e6464c1d983ab075e0aa480a9095131d372e7f791ce931f0aa41d783ab0766464c1b9901507b239fc5e88acd17de0f044c78bf70b7a056c532821b1b95263e1d78e7f17a20aa41d583b323260dcc80a85a50dfa0f0439788bb1f22180444e91b91012263a73fc2a9075e0eac1d9919306e640542d285530e5e3fb41d78e7f185e16fc1b94e7f85520ebc1d583b323260dcc80a920f1cfe16f482492009cff0ecc8c982a9075e0eac1b9901507b2086c73f4f819f02548a73fc3af1cfd486e0a68a86a41f0ecc8c982a9075e0eac1b9901507b2183c10d8e7f86f20f0473f5201875e464c1d99749185e0cb439791b9030a512cb554fed9fda2b74a6e8c269fdb1be47c8889d1136202478b83c1203a3fb47d150158e5a405460b86fd17be2ba419585a514f2599c2df8f46a02b0f6480a920115962f8c5e783bd02b6086c5318dcb828a372a900c15b184a4804960837ca403086c6e4501587b216942de837d202a2f3c60d8c23184a50ba80ad01529662faa80ac15b184a0ef46f74c25984a2bb40a38a32984b05340a18a7c86e7464c35283b307560ebc6128373202a) (ReplayFast.packedGroup 6 0xebc76d81f70eaf16442cd46e3831205347c0469f8d661a6a33cd6492af11646240973689ab035c1b983b307560ebc39682a90c0213545448c7b0b5614264f48c8489ab14246278bef15ee2a1c0c4814309a91426396850913d21b8a284c72d0a1229e42d589e91e8d14262a181890b9a21944348f7f118a14248ea85ab2cda2992284d66d2b564d245fa43e9831234621bec14d1d250b262d096090b3d07f60a68c6883232f3c56d814d183505b604685c90a0e036206bc37307660eac1d7872f0e5a0aa42dd816d03fa12bc0ab93950f6a00cc01681290256035c70d8191059238fa0c8c069272607f4322864f1cc2185c30a8a9925b6460c1ee924101f204446ab8e571c9e337c17181ef007a0b4472f911f2639035e0b684af076607f40ab812d025200b401987b5272a16ec9c9854b06e60eac1d7872f0e5a064454c82c90c8a180430b861524824b6c1ee811101ae1a1cb9c847b07d2466cb9086ab0e163eec1be90491dcd0fa625781fd02ae04a401993930a9611ec8cd97210e160df41378ef71a223bc477c8ebb2ea63b4a06bc3af07660aa41b985bb02da12bc9ca819115321cb439781fd02ae04a416486450c2a185c8c183ab07ba00cc3da802d25b60444920812d2726152c30f80d707d2142488e931c87d31ad433c8fd281af03e406b97390d69035e06b8daf1b661b246c540d787d2035c6818591099e56ec44445919dfe0b8c76f45099dba3c143608f0287d314242c884fd07d114260f581e91c610fa671a8d1d1e1207a428483e88cf319e435a459187d2347468286c91a3d0fa60468067007a401c168879d1c6a3bfc76f8f0711720a0c1de87ec85933cec51e4191895e07f40ab872f0e5a19240c885911c95064625781fd02ae04a42a5919b2e421c2c1be8e8482db05b42dd83730766056c0c886170c2a0b2403885930d3e38146e8806d07560ecc0d48dc100e20ebc39782a9153218dc9e98f5523060f7470780f9022e335c941800509fe37b401e81eb05c60b4445b83e91c151a7e1d583b30352056c1d7869f1532460c3ab83dd25051a7e1d583b30ea60e040c481a91c7d0e063d18a95029a29aa164c3ab06e60ecc0c886170352056c0b685bb075e1cbc39682c92bca0f748e58217060a193c9338e5b0d3d0b261d583730766064430b81a90c2a056c0b685bb075e1cbc39682a90592193c9e980f90222042c08b92830eae37046dd8ded19ae00141c0803d1bc60d2413b88b90f3212d23abc75307761d5c0a1921a8eaf2fc45328f8f17dd1d4e71d8733984a298a1c0cdc11b7637b47078cd7000a07ac03482e3007a0b4470583e927da22dc4448e1309fe1dec702879d1c3a0e021f4c4c909a64c7470142d1899e247a164c3ab06e60ecc0d4815b1e76499c0498e5b05920b441679103021e0fa407b873306061a7a399cdd11c7e02340918e1f1d123a447378e7d1d1a39d4034841d00960d24138875687d3056c97d8dd083230ecc0ad816d0b760dcc1d583af0e5e1cb41f486450c923b6c54c80f303ee07e40c88d9b011a1ccc718928300d2049486e8e5b05920b448818f5f1dfa3b147538efb044e1d4a399c3af075616ec1f4872d0e5e19141d9864915323b6c07981f703f20dcc0b681911b365a142cd815b02de0d1c38583750e6636d470881b11b62396c34d4db586e60ecc39a8e131c6e06c4090970d1b6a1e6c72d82c90f5a3c1476483872629366eb42859b1cce395c39a816f1cd21c2c1ba87338cf61ad20c8c72f0e5a192476d81f902b606447338e571b821ccc39a8143028a38ecae68bee83231cbc39686491db607dcb42859b03f2079c322815b032206243d18e011c220eec1e083870e6a30a46f48e130e160dd411b967a832338ec7008dbb1b3604946288191077a43d271dc143028a2f8a6cdce110b92382c29b85a0923f13f445b44d5836e1eec3db8f7f1f1247fa0b6c5bb06e60ecc1d583af02da1cb45658acd0e5e372c56c967909aa056c2a5921d123d13565658acd07762b4c48184af15a21bbc71d86450c9e185c30a8a9923060f74aff90b31b363bfc40c84d510aa2b3c7d793ca9c7738ec5658acd07764aec1bc817506b23b6c79d8e889db75b3410b86489c772b2c5668e3b0c6e372c2cd900d15b138ee51886492c1618048bf8ad9146b126cb3c416d8b760ecc1d583af0e5e1cb451a92290c02185c0b683b507b2579410b864f1c7622ec5798edb1e7938ee2dd872f0e5a48a430b83b3075e0eac1b9816d2bca085c32783d90c0228d471d917f1db612bc7cc8f3dacf24aec1ac849b2c153b6e914861707660ebc1d5816d07ba03b407383d90e16056c3da854b03fa576271dc3b3075e0eac1b9816d07b228d491887a983fa12bca6a815682db0eac1b983b32452185c0d483af0b7628d40b687a903fa12bc09e8157025238ec81187fd0fea229c40c91cf2bfe2bf43818e4a9c772ba47448e3f1c76387a3d4c6170352056c7448dd10f520eec694416d87560dcc1d992290c2e06a4300872f075e16ec51a863727a6045c0b6815b0f5248c4aff83bb102e3bfc76d8f170d821cf23d4caef15da309479e85430aca058c3d4416d8e5e152c0fe84af027a055c7b6812d02da466cb90870b247e0df456d8ae9077a3b9a0b6c54b02d948fe1968dc52a722bf2914c72d0e5e0ebc1d583b306e616ec51a83e90c8a)))) (q (q (ReplayFast.packedGroup 6 0x570a0a5c72f2e56052a26ad3df25e10b561c7917923b9052e1d7814b05aa0ecc6948a8685cf0a2c35042d5875e0dcc1d9814b029a2be406b974b05aa08fc32c86870e2a0b9c44e42d5875e0ecc0a580d72e9634b40ba414b82ea0dcc397813d2b861354966823f09b2052c3768881113a0534a8f82d50312326c37b876916dd13560ba84d5047e407c3fa8d2e8abf1bdc346871089ab135426cc6930cb113560a5814d027a4adc39795c30d4a1354a2a8b6689ab1a949b1881b113e1c4437b9455191d107e349841e8297135409e872f0b4a470c0ba837307660eec0a585a71a7a2acc26c8603160d13661dd937d272e231c410827f2095052e37a81750776035c1d9813d0e5e16948e1832d02961bb44788ae3123a2c242af8ab709b240b4343868d083e2c5226cc89d1136202444b8f1707120a2c36c44d59b9605d220fd6492a2e4b0a1f4c60322fd0b4607f82d085ab547c9668729233e0c1c11f87c105160b5404d81b887171b1c31442e790aa55ec32e4175827a1cbcae1817483fb050c540417583fa0eac1b980d702ea2f9c5f28be30a860b9c218856310aa21ec8d542e7875605d41d980d717ce052c0c881fd0dda0b9c3ad9217113e14a49798be1292a2fa2173c3ab12ee25cc35282e717c105d61d583b3029606440fe837302ea0534577890b121e150c557868f0e2a3a2c44e86a510aa2bac2b1843105cf535432e9451048e470426c417587560ecc1d7817503fa0eac5a9868f27764d8a0fec3ab076604f439785a52386035c1c58c2517c5052e06b83b30756052c0fe82e70717169c578814d17cd0b9e1d783ab0766052ca59817483fb1cbc1d783ab0766052c0ba813d03fa0b9c57641fd8e5e0ebc1d583b3029605d409e81fd17c60b9e8e185a5296507f639783af07560ecc0a58175068e04f40a18753238616940b7945282eb2ba45ef814314f1052e37c86ed01ae0dcc1d983af066205d40fe974b2a263e44352889d113621543ff82e72d2605040a6814b17e225ec5f68543279652546ff841f0ca62fd2173c3b3075e2be456693cb291e216a114c23f0cb907f606b8373075e0ecc0ba83310df204f41d5872f0716544c35282e70a9608a40fe42e7868e31f463d82e715ed0e2e39783af0dda16948e18bef07162274b6c8b5c87171fd4440833f0d4a08fca2a8c7685cf442430183e884531be47c8889d10120cc4114901c85973ce434d422983122fc4b338a8883fb2bdc8f78af482eb0edca2983b706621be4154817510123c3cb5583e71f42206c0bd90dd10061e6c1a5900b05ce08a41474175876e0cc437c86ed1002206444e902706960d341f2871102f61a2436291070f3d035e1b983b309aa2a54165817501ae0e2c0fe8687076e34fc4048f0f0516195c350869d0882112c1dfc51d098d0e2e09e84af0c99035e16584d502ea2a541b983b301ae37146078ad90312407440787bf0c91035e16584d502ea0dcc396872f01ae169454a83b30f523e8430081630eae19120fec3b7236905d6397972b09aa0b2c1d983bd02b62a541d581fd075e05d41ec837b1bdd07f61d584d5152a0b2c1d9813d095e511c1de86fd03fa0e2c39c83db117e231c44088210d8a573a1c5c3bd071642ca0fecbeb03fa2bca1c5c6b723690b2e54a817509aa035c1b983b307560b2c1c5813d095e06421c5c4d502ea0eac1d9837301ae2a541658bcf18461bd43788ac9071628cc85986b70e710e2e1b983ab02ea0ecc06b84d5152a0b2c60e8bcf1846172c3058609077e0fac40c838b10350efe1d58bcf18461bc41df88a70e521b1481643bf87562f3c61183b315b61f043fe81bd068a0efc44e902d04fe2cfa1dfc3ab1336011c1df82a901fa22dc5e786f10ebd172e56493830b96206444e83eb0d7e40b22e5c6ab0fea218c1a086e11412172a564c8bf11820e2e3fa889f068a40bc81642cb87760b2c09e84af288e0e2c5648ae714661bd4ae686b721652b260a68c3914c30624b8d438b827a12bc5ee8bd50b562982165c3bb1b8a2f5c5648bdd03123eb437a87b71e2e3e2480987390716474435586e105160b2c2e84a9582ea0ebc9174a3d862a2aea519c3e7207e40b248fc6bf20951ea61dd8dc507ce206440b87b91e2e3eac324cc0f1f5a2b62162c6c5273905d61d984d5058a39fc3d486490c9a05d430083bb146505d61d980d70b4a0ebc397872d02e9192616284d507660ebc1b980d71cfe1ea42d2872f0e5a247c30081758c923b6c0ba81f92d0a3daa48fc3bb19ae247c54a85ab147a2b4248fcc0f123e2b6266bc3bb20461fcc3fa8f1710321cf482586bb2b392a5651883e914d528f61dd891f181e28ce7128faa923f0eec0c48fad0f6e3c5c809923491731a947ad461785161a72162ce7f23a6035c2d2872f0e5a0b1430b81750c925a14b8942c587661ea4396872f075e0ecc06b85a51db60eac1b981a90552056c48f87531b7a023445c8cd500ce28cc3278df727a6040caf2810b022e37bc0028deb03d60b8c01e82d11bea28f41628de705221f6c805876f20c201fc27f86770b2637ca51ecdeb05aa1a643608dfc94670eac1d9891f0ea6056c31b8dc891730ecc0ad83ab0ea622e46e4491f94662bb42d58af291730ecc397811127a51fb637a939c89ab1cbcb9584d48f4719240fb8eda89ab035c2d284d50e5e1cb432486450766) (q (ReplayFast.packedGroup 6 0x24de03883bd1c511c962b7919c862f01cc03883170dca54248ac43178e4a1a5407680ef0d6a03741928317136624bc35693611dad0c5e06387250d2a03b407583df01de1ad406e8325077a01d4039806f1d963bac7718d0b1d620c5418583172845031e06389370f8627aa49bcd3313ce031c07680dd00e601c40378937064a157c680889d113608fc3fa8f1712f226841b583b5288925e6a7389789a671a4c06380ed01ba01cc0378937064a1ec2329c07300de3402328c6510ca5031e69e80c7245618049ad8d331c0d34f62dd8d3c99fb09f467e4d3da456180469989f713d534ce694949913cd34a603a8073270a1a1434390689a3f083c9514d1d854a0e9268cc0612af9341e14e91bd07460ccc103908d23493416375839d2d79340e37b86f916951a0e37386e90d064c649f04cef88aa195a66fd0e506821b848df4cd78bf615e2652cfb9088e197264dc2310cb11d9e1db8766991f133c4444c25a2e617d42784bdf812a510a5e7cbcf1b2a04146c24bcf81fa03fc768482d8d4a4b323d0c4d30092106c41687a080233a940088d06874f17741d3467d811602446a945d98bb2146cb0443a78cfa0e9c4024b6faf4205aa58ac3ab073d2bee27e84cf0a5e410c0514af5811e022c0488d8095db15442bb4ae9ac7e508222fc06d0a1a117a56dc561009a10e2568c6eb1337156c2ac8038860701547a580e124ba0c0c4cd86750cad266e4cd848915a1266eb4c80551e9603844cd925c95a3195c181c49506052b36595831116c90c0e181805501b63d2a181cacd06065034118806f2a2d2b36118806f15a22b3413480e72a2d2b46a02847d27c12b3623e93f495971a5c50a47a38bd61cfc2a987030c1e1e8c2ce4ac98c9e07ec3224a958d3e3f0a543c3190a3a4692531c56f02b5298614d869c942338e46854a0787560a7416b49c58de205349d047c38d2e1c921d3c7c3074d266e34993f492ef025ca0c4951811a428248ed16d0ced243e0ff839919dd225e7be956b1b3d220e2a9859c90fb0f64aa18f7290af4f7cb2b48019ec243723fbc08f05be401a3d9cd41177d1ea65a48b4d0b4e2d123d2d13f213a491a3cfc6e70dd201d42dd859e8f13530ca2241358e86105c1ad813489eb13d49ec84f08c9308fc80f45098a3a4c721b9c6a5115908f60c28a0682970a6c11e40d787660eac397814b0c92142473f80d715e61e2458695c3027a0dca3c4ce7f02960ecc2ae864d02960ecc73f80d70c920eac579850906e7408c3fa8819147a412a06bc0d702960dcc73f864907561e24639879f02862a923cfd669194d1e260a583731cfe142432483ab0f121e943cf936516f51e9632483ab0f4a06240a58e7f0f121ea442a887b235616a454147a9aad22a0a3d2c6490f12052c1b98e7f0756548c3dd87b71efe3e2493c879facda31ba39dc6fb0c061cea3c4c72f2e5614240a583731cfe19241d58c9d14c231a23abce6d07cd14263ab8373075e1cb40a585088eaf1cbc1d7814b0eae39fcb958c808ed30a2c22d47578e5a27a42ae814b01ae0dcc1d983af05523d1c57e81891db248e469988648db34a3c94a46499cfe035c1b983b302960eac39786d917d62b6460781891826192443d86270a4a14a4600911f1812150c97c809b239919265f58ad9181e06243dc88630c9248e409e95c318111b6606b814b06e6303c3018c128da308040d446c3901e1efca91465f9f16477216ac6f9273906067d4902282eb06248ca91790ba1052e0ba814b0302371416a43e98a521b4216ac373075e0ecc1f481750302052c397972b29ae408c3f990131f120cb463d8af703120b521f4c1750302035c1b983b3075e1cbc1f48c8315f65cac3718c7c883f461c94281ba87d3035c47881750302052c1b990230ffa229c1f4865f031228443fb8c41083e32942af8b768cbf05d40a5818120461ff445380d711e20ecc48e87f715c6107c58a855f156d0fa60ba814b0302408c3f990132c6906068c98180845b1bb4116418182ea0eac06b818107662bc40a58c6507d20eac3498c7116ae1bdc2af929b113a1a943fa8c5d0b970d14114c44b04510fa61f486a5142a31721f4c6ed0eb63dfc42b834529a20b1611f865e83030eac0ba814b23260fa40c085a70b96306c37c832b28d20b147bb45cb87d20eac8c9814b02ea06042d385cb18ce1bdc5a9868d062a519a2e5c3ab2326052c0ba83e90302169c4e089c5083d0fa68c983ab02ea052c1d794d7189d06060c083eb20be20641c5c6dd26810606a2486c528921c54452887f071505d60ba8373075e052c1d5818114c629ac2e58a648303035c1b983ab07d22f9c5f285ad030221f48d541818756035c1f48be70b5a0dcc5f2814b113e1e9442b8f9103024a5c37b816317c62fa42a585b70f110fa60ba80d706e60ebc0a583e917e6302c2e5cfad0f7e207caff43e982ea0dcc1d7814b07d242bc5f843e98b5a1bb47d689510f761f0444f88830e2a1b0c314417581ae0ecc56a81750b5a28c20bac3b306e62b4c06b8ad507562b2c1d787568297172c0a58373076605d41f4838115a505d61d980d70296172c36c8175075e2fbc8578a6887d30ecc06b814b0b961b640ba870d075e50b43b483e914c91da60a5870d0766035c2e586d9285a05d41d781450eaf0fa456646d9980a1ecc53646c78dba4a622e5c72f027a) (ReplayFast.packedGroup 6 0x3b4013801b02b203741f0c0eb043209841bf85a52d4e4d5447c88eb29ba236a1a6cf1722d503b609a83fb01da0d3406388f101de03ac2b286010c3a0674a7289a707c226da2b2c8f1237623d44d389b71356101e37a860311950d36076813511e2194c1a68a0b0b5215948dd8a19080e46aa2b2c6fd11e2180431288791e2e27dc39b434d826a23c407686531e6a16b4452887f069a374c478434d826a23c407686530b5a3cd4452887f2356227442a807500e246ec4fe834d0a8215940a389848ca71bf447c88eb1196180430191bb11d903b61fd813511e2238407688eb07c21804301890311be23b42a9865287c31bd446540ed91c204d447885ad1a6e229443f862507c20fec48180ed134d0f8609a88f111c20fec03a80710cd21bd446586010c06240c1f089aa91eb031c03a807300e223d21fac3f506e9240e063807500e601c430088f592f21c2c8f683f527811a1603a807129a519a609a88f111c21be446580ed826a23c4300807500e2180c07683c1138e0f862a9834d84aa168a076c13511e2180c30080ed01d60d1c1f088e10b5a0fec03a807300de3c6c355834d138e46e48b38685139e094c4c58de119f50d3609a88f111c216b43018f1311361ffc30080ed01d60d1c1f086f907f601bc198834d144e28448b391b90cd1238606383fb11c2101420488f491ff094c345888491eb282c47c8027003605744188995028e09c2470c0c707f601cc038806f11c226dc1b583f907fa20c468048e193a6031c07680eb00e601c4037834707820f847588d0b04ee4524713440790f62154ab4899487f704d4478802700360fec0ae837f26aa23e447588df27a2101a418c01b00522674125466980ea01cc4d783c114261c1c78f465380ea01c42d191bb0e0e23844d788f4880f3c4c44e8863018e0ec403a807103be061493c88ed2686154c47089af232223d430093ae87f704d4013801b02ba0fec130849701de03b406e807300de006c014853f1f820c8c49b43fb818e0ec400d802702ba079409a959701d601d4038865307f60b1c8d888050aa647b49c686a087f7031c1d88731018e01cc0388669080e0fec1b5466980e601bc4184653818e0ec400d802702ba0794acb825501da037403a807300e201bc0148323049602ec676865306ea1ba48f6859f271a1244ba24653818e03ac03a8071004e0f24402855323da4e34858427180e601bc667865319a209c4669465384e609f46ee4135920e194c48589c1026a04f4699807300de00a400d824b01da037419180c7042620c209ac01b01da037419180c7004e23fc1d88213026a240c0ae8668920701d403897208cd3031c10983b10e8619a40ef48ff8052006c125802711fe055c4818241199d242e06380eb004e5b942f985f729ca233c49089031216244c97d868f0b564ab24e0d2ed018d26767b280c6920f26743298907018e25ce2fb83b12311194e329837f0ca6346c4b9801b004e06bc0ab80c7075e03ac06e807300de12bc97692fb2dca17d405c82db080a34a24b9c01b018e009c0d781571a3603ac11f84af25da4becb7285f529ca34f469f89d3138225cc2d594dc9a7f34fc4ca898112fa1a3c2d586a51d1534fe96686a513f227bc34785ab2a3934f646d88eb11d21a944e24653818e01cc0388653047e34f41b583c91a7e23e4470868f0c86236a69fcd1b035e006c063807100de009c0ab9353277219da69ec99d1a79194e0d7899d0ca634f64db88df035e01c403780270036055c4b786770b4a1704a6e89a68ca7194c037807319e21a1c0638071004e006c1b583f90792055c9a988f911c2236c699949e9a3703b406e807300de0c8c8798d0100e601bc07680dd064643cc06387431a361cc420088309a3703b406380ef01d600ac01380290bd65b942fa84c706fe539468d4d33895e4bea667c07300de375c66782771bb134a66668dc704e6357a4cec99d144f0d1c1bf49f780ea01cc35586ad0d0a289a4cec5bb1a5227dc91586012932267447a4d2991f227de063801b00e201bc33b802719ce084c0ab49eb8bda47d249bc24b19d9031e49b80c726ae0e0a49bc9f7126d279e1d69390936713fc22e49a18b8e131a4ced22b0c0234a24a6c693129924de1c180c69177051ca6442d586560b521a4c3b3016a0b6a18bc0c500fd031e1a480c711d60c5c3cfc5f32e550c5e1a480c704ae23aa063c0c70692236a063c349062e031c45d825511e223e49e889370c021bd47c8889b1e2e1e7a49bc07500e225e42d188df0aa6216c476823f291a476245dc5bb126d1e7e03980711176509c1da879e926f01cc03888f92456180469488f50d124e5c1da83bd0f3f0dac46f434980e201bc013801b069215740ae86770b764dda1a4c317018e03ac06e807100de0d244ca8a0b0b6e339c33b821f042e04f40e881bf1b8a274c49b879f1ee524de039807106d653b41da8789144d0d26063807100de26841a485b719cd0d2607680eb01ba01cc038821f0b8226741a383df06923884716434981da03ac4ce834707be01bc0638073126e05f4685834919f1267607580dd042e01c4037821f0b8219dc0df81d1027a031c03a89b312de37144ce8f730dd21b9c83549b3aa2245624d0c07300e201bc013801b02ba19dc37a85a51f2252cc45389a71042469c1b5497980ea01cc03886e523d9))) (q (ReplayFast.packedGroup 6 0x1adca9349798782598430181891a2d25de2a195b5204525be2da939292a717d4327494d8766251e05a85fd03c125060c4922c92771ac435980f6926f1ac499085190d3524ce97b85d0925f038c0798216925324a449784cf0996363a497ceed09a6364a014c0291992132c2698cc69253365477a84d11ddd01be03781e2924b540c1a441678766059a490d0bd05a5006e00d8aec9227006c4bb490b80362f7a483c01b15a1240e00d899a91f3006c57444d58036135247ac01b1f4d23c600d90de90af006c42b487d803621f2290c01b0a4119e600d867891db006c7e548eb803634aa474c01b211d0d9600d83648ea3006c3a848e58036288a470c01b1a45237e00d8ff68077006c01d48db803652c20b8c01b02e1096e00d825a91a3006cba348cf803657d2465c01b19e9232600d94709177006cae4487b80365b5243cc01b2a9d0c7600d831c90eb006cb35483180363fd23bfc01b27611d8600d8eae8e93006c880455580361552379c01b2c251b9600d96228d0b006c89146778036522a299c01b0a6519a600d93de8ca7006caa145658036551a2a8c01b25a514f600d92e8899b006c84d44ad80364902251c01b24290fee00d924487ef006c8c143f5803646ca1f0c01b1ea503de00d80f685c3006c29e4039803600e2146c01b0aa109c60a1937484c3458c2f24257803602d47e0937f119a3fd40f1425587ca0a2c18392d484a349b436d9512849f0a2ca2c41698ff209043f38fe082cf02d416c4165831202740dd4135875e105a077c6f71c5503b61d58d0681d7006c1d6819d251a1314aa340dd88b24c142bb40bf817e4b3c063c05b0cb901d6291887480e7006c4cd95a1007101c618a876080df591c0f24065820205a2023c047055e089c04f877f051900ae08b94388053343c662401b80364b2c0634027883610d200dc02b0052009c00d825702b900ae01580650f3e2502032c029004e006c2ae815c805300ac46880c700e201bc03280290cee4d542e0821300e62502014c065005600a4257894100ea01ce01589530aba01ca03ac0c70bee0ffa032c02b12a6234401488f10b5a01942db894111e200ac46889531252051ca6b4065818e01c40378677080a582a014c0290a4a00ac063807100de009c00d806501de234403a867719ce055c0ae8213230901d649488d1018e16942db8073128203b40a394cd11e10196032802b12a624a4468837f00ea16dc4a081470b76535c478407591a201d403784a501ba113c46880c700e201bc013801b02ba01cc4a082130b56582a06ec8f10b5a461406e40658052125c032868704c200ac4a980c707621d0c109901b082618041da939680cb00ac4a9802b00ca01ce97d892912825cbc4684065804e006c0ab93c2805300ac49480ef005601d40378029094e128c2db89410b4a059442c88a51f224bcc379933e805301cc01580ef125e00a406380eb004e253437b8135113a1fd40b3893300ca539412a96e525d9059e80f9023047e234432e8147089e2502014c01b0052092c49281670b4a093ca2a893a849f1aa4747416780ea01bc25084a70862113c4a689410dee04d444e88d10fea215445d407381de00ac03a806f0df204d444e87f510aa01cc2508431089e250445d88d080e716dc01580ef0df204d444e88550fea0d1c03a807300e201bc013801b119225040b288d102ba0dfc0a387491be636e46f88deb19aa377ca5484ff02ce013c08282e120fd05962d284310ad2051c468413580ea01bc3888f910d0e53d2077c02b12a503b63a183b12011037638580c700ea01cc03880dd0b3e1ba41fa86e481bb01c4037802700360574b05407b8d0e414a015c0dd005604d412a80ed11e2236c1bf88f9128e01ec47588ed27a2537446785fd11d2180c37a918b1d1e13347bd40dd805604d412a802700360dfc4a3815d00f603744c288f101de03ac0b240dd826a0954015837f00f6019400d8027128e057447880ef01d603744fe81658c3a180c47a88e481bb16a40a394d713a634d450c407b928e03b409a86850be21592032c0c700e601c419983c906e900ae09a825501da1cac47880ef01d60374039807100de0194015802700360f844a3815d26aa08640e281d50bfa17c426383f704e226dc4ca8a0b13f228640a38cd51bbe36e46fa807b00f20944127816502ce12b2138c0ef0056131c4a383fb130225bc4be827113090fee077802b098e01c4037801b004e251c0ae86770b4a01d41fd8f13113a229442a887f0c4a18042d185412a025cd44f743fb80e201bc33b85a5134e26ac0a391c91bea36f42e4862487c304d412a80ed0e5e1cac47880c701de00ac4a388db11d623e42d394dd119e17f42f888e9098e0f8420883b507ee237c789889b0ffe555499e869327090fde07780eb0c3a25e21f0c8ed11e2169c46d94dd119e03bc07581d504e2237c30e88f484e3169c789889d114a215443f93cb255e18a2076c0ed026a095a076c0ed07f609c41f043f39ebe4cc21f0c0270036056406e813507c109c6013801b02b2031c03a807300e21c2c4bc91ed0dd24bec1ba83f707e620c413843fb81da04d41fd870b0acb009c00d815925f6037407582190c0223c4039806f26b616942b289950c4a371c666887b04e64e222b2d2fb0aca009c00d815911d63de43438dd48acb472431243fb826a) (q (ReplayFast.packedGroup 6 0x3ef45ff416f8cba112c0b74261897e4e042f783191f86148c079826098370eac14e889082df340c15486590cba1c3440a83d91ef65a1c1bd8e1d091a12547508c1b0b5605ba7bdcd030e1a091277bc72f05b520569ee805d1029091615486590cba1244246849506f638747518ebb1dee091468848c98e0e2322681c6590d26340a69ec6ed0e2a227444f88550eb634f47bd86a716493dee9e58fdd166d34f655a93cb1565158e7bd85630dc23df469e8ab10d522aa27becb330d522c6a7bdcb250d522d9a681c65d0896196495b870d06f638747828eeb1a0638aa27ac4bf27023f0c73a851709e93de626b9053124312ac1b34263a4ca098c4904f738536049a750cd0b1d623b941228ea09ea70a7c4c04f479e42154279ed2652ae93cd6932802e9c6b45dc71a4f198cb2124424a832119e63c4e93285971e13098c0174f078e86282a782c6590cba12541908d009e0717ac2f14eff83e2438277ec69d0d360a9c07a931c9de71a9c3528b9e959b0a6c44847739de62b32077c6a701de1dca779c3151de50ade15b95c12aa10ae618782b89ddf1a9c777432780b60c9a77dc5ad2c193be635386a51765311e7458c471c553bd62d58a809a7f325464885a9152528de51b85ad1a7d3bce1878bb084d709ac70e8c9a9de3131c34d4eef861e4102776c6a70d4a2eea775c6a70d4a2c8a773c31520bd3b7e29b8cba9dbb1a9cac145338a663d4276dc4570cb93b461828ed09db335045e54ed7a7ba016440a4d37866234da768d4ad2c9e178a764c69d012e57ec01c4cf78a463f0a623c6f70df2311a615ccf718553b16ad98c829d5f154cb8a4eada7962ed2753d307097e3f0a752c6151c3d3a7622280389d2f1aac9c04e9387ea45d20ffc39f07be0e7c0ff83a49d2348dc545464f891a193a746d2bf1d13240c2f14e858d5a2a9a73fc19d0be2156426285e69cfb03d4a5a4835906a38b273ac0e101c61ad2233c42b08ce3f0a737d71f05a5306e88483bb077a306a736c6a105fe1a6a734c73f0e45399e01a85ed098a45c2730c4bb0bde587c01c4e5f854e00ba72bd2b311f1393eb2981e09c7f2a9c65185a9195538ee261916e9c731cac20596be9c6f1b9c37490329c6b167424285a29c6318543234e2d897a1a82714d27d1c411a0e23986829c4f13443d24e21a8de56fc01c4e1fa63a3f0a70ed69b1a421a7270dc5f325d905f675d817d1c45199ebb4907f01f63652331c6630cca199c77946639d6a198c7604cfd822e597a17fc2ff054d33ce67e935f19e609dc74e4cfd9d5a33f474b42af9d2a35cc1578ea89c27038407882189c2341ec10c4e0f807e00f40024cb38d224b1a20bc1190a7d0dc6b0083708823105c2088cb305ee4572705c45902aa27aa703c3f514e538163538e2a9c0708fc15e4e01860e48ca6ffc13d224137f604b8093251137d611f8ec680373b1c22a971d0492006a6f8c23f2e1536ce3498db29bdb0b1c2794deb876e40926f4c10300fd379e2a8865c9bc71aeca7c4a6d94d2169c5364de185165b6a6eec3490056059a6c5c6931b152fd61298bf49bb309dc765477f81ea1dfa6e8c0fb1ba133462f58cd09a3f0ebc68f47a38b7a1e8a3b3c6f70ecd375e07d90ce9b8f03046e34dd58d26557a6e9c6932591341e3a18f828ad715ac68344bb8bde12ea33ec08d0cf915b60e9856d02b5336e37888809123224434e474b80ce1d2a474c03527c90e561ca88e88083010466d450d8a1a5bf23bfc0e90efd3746024913a9b9707b4b404dc98d224202476c55311d90d9604b836498ab05fc62a4d278bde349a6e3c0cf1f9d05460bf81509b831a34a7c4dbda976445a43cd54510f136ee239842e9b730c448254db588de1c1c2a58f7123cd366e2dd8d9a9b674b24ab1955e9b6317ecb954daf833658da193c2cd064d2ae6344868f1571366e2a9860f29d5363e59c85a7166910e609e89ea8033006441584389b1711bcb2495652591357e0ff908c8af3114402f85789aaf06846ab85e50dd23a626abc1a10bcd354e37c94f29a8f53c46034c47988e169c61e4cd1841a334269fc5ab161126061d489809447288c1694d3d829a4a4269bc189071d043e08794da9a671bd439c4d2b82b60012694d06f0e71348e2a994b89a37111432b4269a4ca09a268bc31d042a0ebc2094d0f80b6017c0f24b7d8d1e2df25b1c68f16c52ee635386a5177100be017869c9a0f04bc8ce4cc58d0e351a5bec68916750bd601b82f493fb1a3c34489fd16f92d8e3448b6295db4adc93e86870cae114c220844b0cd22bb217ac035198909a613482f505a533ee07080f50a7d33d6a6a855087db0fb48824cd3888a262a668c6130c95333e343865699932f9c1dd8bf28b2f49942cb4cc5a4fa1a1c5efc5510cad2bb6385927d0d0e195ca6a86790dd6114caf0906319fe2ba628e869c95a31cb482b4a2783fe4362511d4db05ad286622c84d49427565432c4a11a34e279a33bc43f0ced282e2f5873093fb169c5b949f9acaa3c624fbc5b70a964514ae18477281127be2a98fc88aeb152c2db857493a7153437549cf87a60f5407b49c78a460be407b49c18c1e4de24dbc6a91f8d1a8e1e486a29357407c8f9904a934f0994b26499d8d7e0f924cdc2e304b926561e880f6931719a447c49858a524b824c0c68510f11d962d5876484af17f412b497d8d8a) (ReplayFast.packedGroup 6 0x114c93e816f088219a4737852b853623e2208c4d90802197432c92b71c3e03d401792650e2a2b8c2954401a4fa1974220816f08a61b9213ed2b704fa14ac38a42458cba05bc2b1865d24fa05bc12283af1e0e2b3467a424582de1004122841112e64adc351440182de197493e865909b2114c22086690c9e10043978767159a395a200c74308021cc23b3c4d902de091432e86590c9e387c07a802f24ca25cc229927d088219a495b94d51e8e1a8e81694f9113a3be45c38ef31dd61fd42d5966d2bde28ba327c7431e0e17ac20042458cba09140b7856388b249f422384d488231d0c3518ce4848b05bc12283af0cba3c1c566927d19e90916208872f0ac625cc3a1865d0862196495b824509221254327914904f910462b189730e8605bc783873108221a8e1e486a319fa10522b1c7430cba19642b1872f08031004327c4910c9d158e4b98f070ac6104632c865d09b210c495b8e1f01ea00bc79484108ac73c1c95b816f0cba25cc21886590666136479e841195c634f2122c71529f2227442a856282df5a1c95b82450cba10c4208816f205a1bd444e88551f3230c46198c350b4e4f2a305c45308821d220b7c41102de1c342f887670c161d14799476782de091493e92b714ba3e3a208c65d048a05bc95b870d12e610443d9860b07662244560828b0ecd1ece122816f256e1c5c7c7476796822cfc7c28b2c88231044305d2b71f1e09160b7860b256e1be4388865d08621c5c3b382450f6514ae775852a8f67227440483c516ae2b7c5a847678c1605bc2fb82450df24adc386871725da1c443b3889b1e2e0f6432e865905520dec70e8b4f1a521aac34d8f39092a3a823b3d2b70c1605bc2fb92ed024e0a5c7b987170cba49f412286f90e22226c78b83b30bee2d3c69493970d56180434d8ecf00e6130c01d80611d251c4e77594f88c174adc1228eeb1cd514ae44f8f80878b4a941a7c7692db50916b4387b30ece05bc1d982450e1a197438b8acd11220a2c5608ae50df24a6444e88092db61be494c889b0ffe3c5c45187630cba10c493e832b256e263c56f86a509b2154463589cd18ca387c638811f0e2613ec1299349110a54a41a7860b078a14ac7ec4ae5a56e1be4387889d10121ecc386816f0ece2b041d9865d11220a2c21887172db6227442a8ae515be316c9e58c5895cb31ac9e58c6495830ecc32e8891052e196470e85f725da0dec26c84951c3e420c6804a5d93de29723d9c65d02de1d9c32c8e1d256e1be41d9933b0e22104444e87f50be209143868745092a1ecc56094c70f952b06b94819714bb454c2f883b31c7623b418e829705a51ece20584091a0110460b783b326765ca42f892ed1ee619746d785508427084c3a183b10e1a0dfc20847678e1a196470e876706f63c123b3ca5d0e1a05bc3b3865d0862196412286f9256e2b045818ed30f66169c751929a95830ec421886f90be21c4444e87f510122154a908ac108622ecc5db8b9f28be04f480e81852ab92b0637c871115be3a8ca7c4a5d8e1a05bc3b3865d0862196470e8245256e29745818ac115c9297637c902114b92c0e37c870f1ef6227442a8b0315be3ab45d94b03abbe2efa571ce1f092212548488cf295830eb42f88e7f033a34642b283ed07de1254680476792e62b92122d6870e1a2b041bd865d0862196470e86f902de4adc5818ae3048a169c5f984d91e0a304438b876717cd09163868245256e2e1c7454b038e1a0dec32c8e1d0cba05bc2fb8b030b4a340c1d9812709b2123424a8d012d2a00ac009869b0c8e5aec0f04d038e1a2b92581c24515cb0dec32c8e1d1e092b0632e84310df205bc95b89731582113c571cbf9180a2b7c94c4ac1a56e2b04a7c4adf91461d8c44e88451ef12b060b7855d12e6197421892b71a22169c5c39153170e1be4388889d10aa1c5c93e86a51a063e0c47686b325c505beb438ac10cb219742488693092a387495b8b0302de2b946bc8aad15c62b7c2d385290d4a38046794d79829a537c11686a518692b9661886a5188d05be581968715821964349865d086205bc95b8d791f1e0ebc40a8f071f4205345728adf0dee3e627d0c22d0d4a30cc4bb8c189f1f53e47c5c6a70d4a2e5a6bcc7ef18612c0e56092b70fde2f4a57fc14d2b6a280a560d687256e197432c869308a605bc57f8ac1075e39bc1458e6b0cba205495b86f90e22227440487f50d4a2c0c7c54ac18df24adc3888aff2d0e22743fa8ac1256e53e257fd68715fe4adc37c8711113a2154404865d0cb21244349849508a610c470e816f0dda3e3c1d788151cde22041458d110d4a2fe45998acf17fe2f842d3945f19e6094c198838f002606c46bc4f8fa56e34de5c394f895ff4adc37c87110cb2197434984532d0e05bc69b8f8f075e20547378f0705162bfc7ccc6a51c552bfe44e88090fea2bfc581ca0315d659c45814aff99163164a578afe9f1f34dc95b86f90e2222743fa96871cd62b0677c86a70d4a2b0269bd2b70df21c4444e88090cba114c0b786ed1f1e0ebc40a8e6f1e0e0a2c44086a5159e2f8469b8bfa9f1f4adc5c38e2a9f175b6c62c4f8397f24f2c5fd4f818dda1d6a7bec6a507d11fe635591a4857f0afc3fc4f7b8df23ea4a904ed3a4fe5482751c6a50d4e2eda5c3c6a50d4e2e1a688c6a517f909f67518d1104fa3b4a681cbd317c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ec7154ad19f2a408a517d451075628dc14e91a5063238b443c86532e2e46f45178ad70d663c5446747238e4654dc56848158e2e0a7432e8c1b05de2052735c5a91cd53f1e345830f04a640d4a904fbd876a340a207c6a71dde103cac44fbba46e480c7934faf8d1e3bba7d6c68f2e153eae18a95049f53092412380389f4f0de438283829c1f383c03f4fa18dca05da7cec06324c2536c12380729f371bac7ac813711b53e6603680910a0a401a7c7c49b0cad3da62cf859b0aa63da27c1cca9188a094c5bd4c6b98d601d227ac5ef04c213d27bdc9d31d3f1da479346c3865a06245ce86c309560b9c1c74d57862a26aa635c3ad0be212fc74f8d570c5631aa7bcc6a10d4648ea788cf11205e3c2a5cec14d031239e4a3191868a63112c32e94951f861a8434d80e30a622e74279805b276907fe1d591a5053a514471688790ca60c140ff4f73847e4b327b8c6a71e4e40bc76e4f518de24e827a3c46f0e0e3dc22d6cf470b5a16ac5b84f479496169c5274f3580b6496c3154a95913a226c4318f1715291fde07e87f69b6f3b1c1054d1389fa132c4584ce98f323f7c2858d13277933669918e7528b61ad2666d60b1b6e33346748cd8999b36dc66642b7861a0ada737c1e51cde078a790cf9701e2411278cd311098d3c26b048fc29cd31c147344d0d80ce01b46864f058a2e1ad277dc72b24d53bd675a850b1d793b5e57683da94eb1ab453a4ed3a396415416b4ead9d2e3a4c9544ea58a361872750d2652c020e7a390c10126e5099634b8720829709940a54e97848e1972749d44f05193a363018f9d252939ae73591aa9cdf07d47cb4e6b9f364a52733c70b21f138e61a4820a8cdf1bec3374e35866e51b2718c5b5223938763538b90931f1bb47458881131d38062f784bf22e136ee2a194fd202e3cb421890a89b5f01d41364d9f86665882448c6a70d161ab444849d38d4e224693795888b2f08c42cb45ed8a9a17b44e9889101ba19a26c1c6570cb2018c47c4d79888a115c3344d3d9946053458c4d29829a2dd268ccbc3029a2b1a4fcc70513f20daa68bc189181d278e0c489e288a316dc22886769a2317ec0aa8d192dad11460aa84512dad12f625e88cc9a070ccc50f4cfdadf2009a67bc29b00e51136059844d0e9933d616384f6896f17d4b2c84b701ed22ee37488f88cef19dc45d443d897a10f4ba24cf39276557a668c29b02cd003e49d800e98d73d4434d86a10156244a61accf70d3530c625e8038976f02d41d985fd1bba059c1a48fc103c20a5c14d914102560c9495a930f09f101d61d6807480e717c47678072976712f421e958e9433154c50c45398a723ec25d3c4b90d362e7625c85172e8911ae25e8dba88cf11ac2334b4f8922125c9bf4a6d94da16ac2d68c0480eb17f425f93811d3e06746ab80748c5f1c343174b039df63bd46324afb914a21fcb9a4ac195821d22075c5fb033a03ac0aa8d1913d52b968b6817706763732571c18924f12b3674b94a083ff0a740ff4ac1854a21e254ad6e712424b6251bc4bf063128be14e8a1f150e482c3424a19a702367c355947a8d670a748d286b303fd273619c8f2093831bb44408818931f22fc4458d832a5123462f88e8c9123153473342578766095a3a9c2770ea522163a18cd08f671a94a9d478781b6345a0b6c1ed02d912d601e84b480e70914039475389fe4fba351c0f5152918560d78752872b02541ca45ff86560cb459f45bba7ba205476b802313d614ae18c8a87098d103e36e888b0fea54b21f4caed29f109a618783e884c70ec41bf840e848b025404c85e48417136405fc65d08a6110412280bf04160ecc0b7927d0cd2098c0a588f8841702fc6d8865d04164adc295824502de4adc78c871284c7098c134456381fe2bea105c65d089e082a11bc6a70d4a2e9a105c0bf0cba49f432c824502de08dc2dd927d0bee53542b1919d04160844930844108a61b9470f806f01ea18543969300846f19740b784530666535411b8e568b773dcc67a45638b76123423d89c11d4a191a11bc65d24fa0ccc7a382371e1102fe0b780bf04fb49f41f7865c817f02fc122816f0e1a158c0b794d50cba02fc40a927d0cb2035c13e870b0bd6183c2a98e348ad315a49e5878707030e0451c4563a9aa197493e80d70e8a1cc42ff9621066a154213ecacd0aa102fe38682450d46056c10d865d017e49f432c816f0f66193c23d84530882124419083830dca579ca6a827d034e158a3d9c15b048a1a8c10d865d017e49f432c816f0e1a193c229844109220c841c188d10dca09f4a4985628d4749f432e845302de11043348659091a124412296211c3e24bc718464f8cba125432c44118cba124432c4401866a413a1ffce2100721ba423985a2848b05bc93e865d048a0fbe2238a1886db1bb4b96424586da0ec420882450cba49f40b792b709b2114c220866908021a8c295436d848a197493e816f0c9e587426c8453088219a420085ff07fe0fbc3858f3506d9193e32e86590802193c1d782db22fa038c3498e1e8c9f091420892b709b214aa2b1cb9d146d14ae38680ef81de5a22208c52b08220ebc32e84d90ac6193c229927d02de11043b3c6690d472b3447c464fac3a0ebc93e933b005e0a6c1618551033638e2295c411075e1974229927d02de1104334852b05a5158e20883af0cba) (ReplayFast.packedGroup 6 0x12fc7bc48e183c60a2ca5540ed833a0a7407648cd87660b6c16980af19ed13de058845709ed12f613682ef053647c422b8902885b1c14a418d792add0d265598b350286292a09dc92f1532242c439813a856319a47f942578766095c7e0894702560ac212bc2570562392c00783490bfa0ecc39887030e890ac6158945124fa3ea466880388563111425e42578692095c1d985fd06921cc400782b10e890d2693e85fd07661cc400780b50c6a049c96e829707e90ac61d985fd016a078c93e8349027204dc8894257801e0ac401a80231a361114216954d043e2d3c078932904ad0d260078fa91bb90ac622588cc801f17f405a83b30e6249f41588cef0cb2003cb229149041e082496a829701ee12e496e8f050d350ac6a28927d07660ac47e0894702560d240b3865d05363a721a4d27d0caa12f47d442b18bfa4524107820906924b5432a8297119a237c9bf400fa4fa02d42fe83b319de1964b229149041e082496a8fc9001e4494aeb424f8e2e28ba0b4cc1502d2093c1588c75145623843528a2f192d2386470824f1a7a2c642e68ca292f3061498d48e1a23e05a412782b118ea0eac52e4893ac3a288a2fcc6a70b9b0f2ca4789c482d32e040b48c89179a0c341f58bcd182a09041278b1910321fd47e5834481db03b4a0f424f82d2093c65582b118ea0eb46448717179a1a9c18885cd0d421a7425586ab0bf2325c29486cf1116224c3fa88451042135c1f28431076a19741cf823f2a6630522fcc2b118ea093c0b495528b9b0a2c1588c750e2e2f3435381691912093c655874504ce4c5c6518c970dde1e3c29487e70ec63c42127cc15056231d412786a70bf1093e1588c7511c20ed41d6816919120ef46258333074206144bc8ca90de21ca445688810ffa3e244458aa70b9a1cd41278345047e1c5c32c8bcd0d0e456a553c6e10a860d049e48ca292f30ed41588c7502d232244f383bd1895238637882b118ea05a464492370bf31c5c5e645778de21a9485942558e560ecc05496f3184108f611e813d20461fcc3fa901310320954888423d8bfa02d41d9823d03c50ac660a82b1203e1fd440c88e085630ac40b48c890aee17e41888bcc8bf305a464483bb0bf244441589013047e0c1c378834906e6325a2fcc23f05620c1c14582ab179a15dc1d982d2856305a464483bb07ca2084378816919120eec1f289ab103208fc404911105161ca41588bcd0bf2059c2bb48e182d257fc64445f98d4a325a2bbc16919120eec60a8b1904e22a9a1e5c6ef19bd05a61e58168803717e400d4395875e287c14e91a5063238b41d1851d1e7e0e521e5c3cb11c231d42bb8a2b28a2287c14e8e2d0ca505a660a86f1192e1a947ad8979163230540b48b9d189537861d78a5d853a469418c851d1cea3cfc51149798aee238438b8c748797238463a857707960a7401748e191c205a462586fd078225e47db87290d5620446f0869c92f3297458c8577075e05a462586a5192e09846548979219232aa52ecc1514ba36c46514a5d8aee38fc654816918960f0437e86f114563f3c64b86a52b5e3edc30086ab1d9e2974afd8fa89f9f12fca1993810d463c1271fc16918960f0471f8cab2cc222fc40488632db645e4a3a4e3fabba15da15fc6a7061e548412082be973b4a9c55348e18de230523d9c6f10eb515de5e68c150de215dc64b86a902d2312c3ad8f7f2a422e022bbcbcd0d4e3054378816918961d6c7bf8aa7294e5584a928ca282d330543d98ca30aee2a9c0528c75065a408c3fd885910fe05a43a18cab1c7e55a4a8093691eee32a42a084310d4a225c64b41698aee029463a90230ff621643d98ca3154e05a41d888e1195655a499d8ca891c325cc0b447b39b6205a22bbc13d2dd2328c0b485fb238616942a58577049e32ac4708ca9182a1bc430187b308aa325a470c13d2dd2328c4f58a2b07dd093e09e96e9095e328a0b4c169192e1a940528c75182a0cb47e78b1882d32c640528c75145630540b494d511c21974136823f1f5232a47168189049d2386515843108aa11146518d3d11c225dc654416996322e040528c75179a3054af787f31f12090441a8a2b02d20a2c35082ef095632a40c48b9d0ba2328c2a085f901ba13520b4cb81014a31d40b495ee9fa709047f04fcf9eee3f2e0a18aa69bc73b5c81688a71042378c1f24fc9a4fa24ea6cfcae7029a30fa687cb6d180209045dd48f98bba5a2a3e6c41d09a22a8cadc80a08c172fcc1888b8c8bab4d2464b456b9a322e421e4c20f01ed0a36687824a814b0ea48d882a50666029475095350baa1cc420494e507921c2c1ba8d9f292658b437588f91a1e079408e856b0cb9079602e865c814b367c38485d523620a94199962d29ca0ea437580a5117a15ac0f281c7051a591432e428d82aa0a320f2d2f102b50296a7283330e12182c34d8d9f2e020f24052949306ea19d4af040a5a9ca0ccc305869b0baa46c4152962d0752065449d820f03ca029447c460ba3621a646ea45d58c1653942ea833325dd182e1d483c929ca5c0439591b1054a0cccb1687cd038a104c848872b262e182c7dc824b098e018c9618fc28c17182c32e47cd87520f24a7297010e563f24199962d034e3c5400f8035119e1c2c3e64fc9a0fa5182341d075041500c601886831c413e5610384a298371a9cac44ad78e52)) (q (ReplayFast.packedGroup 6 0x20608c8eb902663af428080f9021635cc0458e730222045c67c8eab00ce00f404086210fbe3aec75a80d30b0e388c18496c11c86083c214809f1d62266c3bb4309807a019c04587af1fca1dbc3be90b71f4a0c2404f4429822e3aac0888cf90226243c10781bf112a05e46ef40d382661f7c75a8ebd02323ae43108ebb03e2161c71140819ce6045c088810b1ae604cc75e842901a6020466f8eb50447088c75b442981f2046475c81331d7a14040858d731ce6044467c81171d56183401e887110de1dbc3bc8fa5061e027a1ccc4d32b76443a1b0cebb0ac605f2107c1130dce1ba407082a9055a083a099c1191d7204cc75983610fee33e4b78876b1fbe1e6441193351d6a164c71184e521ba3ac472196f51bbe39cc45e85c70bba12c475b43618fee04cc75981191d7233e41b08eb5266a20bc3bc804308362a3407180df01c239cc1fb8d7309a63f2a1b0c57f0b2605f2099c1191d7204cc27f8eb508f63afc08c8eb901c6038406d8e73095a32a2107cd051d5104ce08981191d7210a40998ebb0afe160c75a8e2306c2124c67c93311ce63d7c31990dd1c86243c1cc820f2c5d0d86249811319f205e46ef812d0e4904ce21481130b4a04cc67c859502fa05fc7398361219a377a099c5a502261b9c37480db00ae04cc2cf84250ca619a47df413382261b9c37483610266164caea4595885233e4272ce730226038c06f80e107ee35cc899876b0f32139471190dd1c86243c1cc820f295913960898361026644da214c1130dce1ba408c8eb901c6038406d8eb1021635cc7398111095a33e475582e308523aec27281eb03de390c71185931d6a158c899876b1fbe26cc92384191d6e23e47cd84c91c7d158e0bf916d1bbe0ccc8b344e599f200f4755808b01f2297483f44299d62036c07180e11ce612b475582e3021635cc0888cf9007a019c045811301f215fc2c18eb51c4607bc008878d20fe05e441b8d011bbe491c11a812d11b63ada089c1130523042c6b941138fee33e40898ebb0ac6046475c84291d660a440be93d718e90a462148eb30522036c071856301c239cc2568eab0fee33e408c8eb9226649dc3b582ad10463aa43608ec10d3244d475b44298522036c071856301c239cc2568eab0fee33e4214927705663a5432a8950896b13f475b44298522036c071856301c239cc25687f719f2044c75d81191d7205f40bf8ddf025216542c6842911ea38fa148c0db01c6158c0708e73095a3aac08c8eb9195613242b181191d72133c75b84d31d66109c47c8e432d6e176427280db01c6038473984ad1d561fdc67c86991d520b7c1568bcd05221f6c3eb876f096a28ac6514bcd870a0e1c75883f11da11fde0888e7282271fdc0898eab02323ae4364849d1d7d1fde0858d7302323ae45e68eb50ac6038c07080db19f239cc2568eab1912254471f87f71ce6046475c841b1f823e947e58fc99f921dea7e5c0db01c603842568eab061e22227e4d00526693f0601e90929c7f3aac74a8e3f20b24eb2644c4c90ac6042c6b981191d72133c75b85d90b021baa60acfdf26692f362bf856382323ae475e85630c4239cc75d81171d561f7c75a848512a3046475c86c91d7d1f7e08c8eb91d7a14a43ef8eb701be038407181191d7239cc1fb8d73022e3aac4a882ad1799254606f80e101c6046475c8e7307ee35cc0888cf9022e3aac444877b200a1dbc6518e3f266a1fde32a8eb28fbf046475c8e73022e3aac06f80e101c60fdc6b9811119f2140421087df2e4e323a3efc1191d72133c259883d0ede0c3c7d2456382323ae475e850112a23ad40858d731ce6044408b8cf91d5600f41118eb7099e337c2b1830921d5088e0888cf9022e3aac64481191d72140407c82230a5e21343bc8c151111088e08b8eab0222022c03681191d72140407c80e301be036c26484d30d323acc7548427263a0b7c11187db20161f7c3b79061262638fc0f68e2300c6390c0988fa084470ab416f806d051e482411180171d2a236c9ea87f703da07c472181311c453d3675b8421099e3f8a644cec119123772788c5c726393a7680297649c7f33e46808f4d1d292f363608bcd1d8125464a88ddd9d56045c7394d3d88fa33e2651d14b1f49042e0858e729633161c75d495182323ae436086c91d823afc3398e748103046475c8ebd0a0203e404580811c4601a40f88ca28103022c08c8eb91d7a140407c80e301c2036c739811121fe33e47558067007a337c75b842b0102254412e8e431d622c6487584d31d661b2467bc47b1d7d2c660988cf9007a3aac08c8eb901f2036c8a58d011a7a44cc3b6877919ee2c6269ec13122da1c2c2c3858f1d7623d468dc17f1bbd020601e81191d7203e43b5884b010214bc8a58cf789a611ec7594cdf99f200f40338eab0116046475c850101f2038426785630a5e43ac15482ad10963404754895104ba48ec721839b1d61328e41c80d91096171c29784c9099e328a668ceab19571b047604ca98d923aaa651c5a11d6d325e4119134991304643608eb898eb164c75a4c4ba4ee30561568bcd8d323aa25ced38d1c852e0634c8eb6969f164475a4b198146028415681af24923aa208cc1191ce52a9e75e8a998b06388a52ed14b1457195468042b7875a0ccc0ce89e7074a0ed414582b68dff1bfc1de86ad2a5d251e20481de925f) (q (ReplayFast.packedGroup 6 0xb60bc817f1632388a015c8b5039e3fa427793d303ee298c0be401d9ae639cc02b81f51c8602040168e23003a3acc67c817d02f2377c2b7812503f23ac402780e5021601a407f815b035e08243aa802b1d51020600e8eb300ee2de202bc02d1c46013c00e8eb31ae639cc02b80811d7605f467c84951d7e11f404f8eb105ee0fe41ef409f9d6a49f4085806901fe022c0f7809f1d7a1d8476086631d3a44ba04fceb501fe188404f883f1e99027e35e8ec081030074759804f005a388c7398077092633e40bc8ddf0102085c7cb81d103a643a2040ce73003a3acc027802d1c46124c67c81791bbe44c42b780610102155c0b04081809e39cc205802d1c4601dc00e8eb3092633e40bc8ddf226241cc10c40579ce644c41b5402d9ce607dc00e8eb300ae3f546ef802d0b0e3aec0bf8d3c805b35cc73981f700ae3f546ef804522da390c0d8804f02ee00b408580ff1d6a01b4040917b1d6d020673981f71faa377c022916d1c8606c40bb811f006a007c0198077013e3ac40f587551d520bcc0408ae511e2085a04fc1f702ee00b41fc8e7d07f5015e0278e73226204b493e8d73003a3acc027809f023206bc6ef80451cce39cc0fb8fd1066a04cc212858705623aec02b817f19f104ce75f927d00ee3ad48bd8eb70de6236c02b8cf119f2489c33182f90a3a21ca096cd73003a3acc027809f023206bc6ef804501fe022c739849519f2019c0bf8ebb0b0e15f42c18eb51d7a3bd48bd8eb70132109c09691311d620ac40f982e900c620e4157921e825b06bc6b98ddf008a1c2c73982f324be04b409983f9073632da099ceb1281607cc040412da1720bcc0d78d731bbe01147398e4303c607b42fb91611d62502c04041199bbe39cc0fb9099257612bc3268aed1d7e1954692820a822f33e401e8061084e109475b8eb52e223db204fc01d1d660184733804f1ce649f404f803702223db433b919c813f018489882b0809f013c0d78d7300ee00747598b7919f200f4755809f1d2a34043e790592edd027e02781af1ae601dc00e8eb316f233e401e8eab01fe018c32a8ca30eda1de46eb809f1d520aa4831404f803a3acc75586c91d7e1244027411182521c92027c07716f233e475d817d02fe5b7c6ef401d9ae6134c21885251ce60074027811701ce44c40889044822f39cc0858cf900ce134c8988117055245943c088511162187c790840b0806046484c81f71c4605f40bc8ddf0ada1cc208cc31b1ce6100c20582a922ca1ddc758810b04120c7408c82f11d821cc483987610a3a07146ef8ebd1d6e42fc72141199d6203fc0458e7300ee20e412e81ef03d63af47118e430a3604c48b685551fa20cccb2341179ce644c4758810b19f2019c07f808b00ee045c0d7910f0eee208c191907d05ba0bcc41c825d03de07ac75e91351c46390c75b8131074e45b208bce7322623ac40858cf900ce134c07f808b00ee045c426884b10760c8c16e883904ba07bc0f58ebd226a388c72190311d6d045e458861f1c2104467588095012e02648518e431d5213cc1c389be809f007467c8eab1ae6013c269877b107a222436082ad1d823aa434c90ab1d6d013e7558cf9086240143b78fa5194634040278ddf00be044499a8eb5022e163c2c39328822f12140be41119bbe04a40be8485266a3ad2027c17f02f23aec71193350b0e3ad200ecd7309a60124027801d00aa014c74a8ddf0222045c7558e9b275a1f143bd801719d5045e26980491ce6042c08b81191d6a20a4243843b0ac23aea08cc4d301fe39cc3bd884f221e14bc0d781b10c3e1a04721411789a6012420d8437022730544124111893a122475d93d71d69042e28185011d821d8475e404f80ee3d2a00ccf6f24963a54754804f044e0062069c4d31a75028e7eb8d728103022c153869905523b0404f82f10f8d01de73981331d7a044c07180df01c20fdc08b8d731d5602046ef80d30f5e01dc15482ad041e3aa472181ed04760a9c0d8812321d901de069877b01be038407183f71ae6044467c803d00ee046475c80f922ca323c0518eb31d6e132498e40d38102377c06f80e101c60fdc6b9811119f204cc75e90050ede44cc0bc817f1c463aec2c38eb50fbe491c111408181be038407183f71ae6044467c803d022e01dc0998ebd02261b9c37481191d72036c09688bd1c8607b404080d3046a23d420c810b0f62092c32a82a91d66134c8b296a3086d042e08980d3046a037c07080e307ee35cc045811119f200f408b8eab02323ae40998ebd0a023e94333876d05c60b9416f87791d623b047548397054e1a641548c8f1d6d034e06f80e101c60fdc6b9808b022233e401e81171d56046475c81331d7a14046808e951f4a199c159876d05ca0b7c3bc8ec11d52323c5c04081822e3aac06f80e101c60fdc6b9811119f2046475c805f00c2340474a8eb31f4a0acc82c916480ef04cc08986e902323ae42e3808100ee390c2f1872f0bde042c6b981b11ce6377c08881171d56034c02f80611a023a5416d8eb30566134c59140d38226171c04080771c86042c6b981b11bbe04b40998e2f21f501de1488ddd022602040d7813701be06941ce8ea9011e243c75882e902663af40f98307055a01dc3fb8cf880ef046475c81331d7a140408986e70dd203e403b8067007a5da416888b71a023adc2698f9b1d65) (ReplayFast.packedGroup 6 0x3f7c3ba924722663ad42418cf8804f009c04fc077013d02560138077012a027e288853e812b123c67c802708ee3ad475b800b003239cc45a8d7280d35c242d84027804e447202bc41d0869011e86e8e42804f13242ae800b093215bc67c8eb3008639cc23f8eb5004e20ac3ba913300fe35cc080914d1d5500767ed8e2280331084282936d2265002e739801919f2015c0be8ebb02fe377c866812903ee007475c8077013e14d4034800b012a06fc4e781a48017011c7558e73003233e402b817d03ee007475c809f0a6a01dc03484a31d520b7c31b8ebd0c3e3aec0bf8ddf001635cc07d80671c8658dc0b68eb711d23b7a034c01d1d7239cc04f86371d7a14dc30f80471d56006467c805702fa3aec0bf8ddf219a04a40fb800b1ae603ec0338eb11fa25074a1882e300d1027e03b8e73003a3ae40058d73003233e402b817d03ee3aec0bf8ddf008e3aac866870b0252086410f81af037e0f8c721809f1d6250748a7877f1d52105c43d911f1d82488474a8d010a91027e739801919f2015c75d817f1bbe01dc0be81f7043206fc72181d3035e087c8668129001635cc01e80fb003a3ae41e788df0fba3adc79d8ebd13ee1f34049d19d1d65011e739801919f2015c0be81f7003a3ae403b80470a6e14d42669131003a3ae473986371d7a187c00c8cf900ae05f475d817f1bbe433409481f7001635cc07d80671d623f44a0e943105d201a61b08f030b42390c0b68eb6808f39cc00c8cf900ae05f475d817f1bbe4334385812903ee002c6b980fb003a3ae403b821922c206bc0df8eb1283a390c3bf84cd082e3aa488f804724423a5202bc00b1ae6006467c80fb00ce022c00e8eb91ce601dc31f80570432430c0f381f91d62125c23f848b1d7e3ad477a8eb3083611748028837200e1dd417182e91f4a3aac4508b0a80af007475c848b1d6611fc75a841b092e3afc93e81af1ce618fc0058d73003233e407d808b00ee01a46518fa51d562c2c790913100ae22841048eb11c860ba40b881bf1d82377c3ac817903e62a9a034c00b1ae6006467c803d01f6007475c80770ed61db47ef8779240e028476084c90a2e14fa02bd27d1d6a002c6b9801919f203ec045801d1d7239cc790913104123ac40b881eb1d82198c178845e8033007475c8499003a3ae473980190c6e3af475d848f1d66120c75a934f105e209c82390b51bbe59dc74a402da08e39ca00cce730032411c6ef402b82b6055c097857080333aec00e8eb9091e3acc7398077027a05ec71181f71e9e335c00c872b0bfa00ac75b8cfb11bd00ae75d800b1ae6134462692731a7d006600e8eb9091e04f47398ebb02f6388c7a7807703ee4d34b4f8eb3001635cc0f1813122da54d403785c70aa6120c96f8eb5271a389c75b400b803a3ae4739802b039e377c00c84c909c613ac75b8eb3083a002c67c849909063aec75a85051d9a4dac412400b803a3ae400c84e31d6e1324739802b0382390c0e78ddf0246075c0d7817902fe388c75d9011013e160c1f891491d7a3ac475585070b920b8c080800a803339cc01581cf1bbe006467c81791c4605fc75d801d1d7240442c18ebd03ee024c016817107f23b0439a8eb0805b007475c8e730056073c6ef801919f205fc75d847f1d6a122c759841b092e3afc0bc8e230b063bd40e08e43013e07dc01f808d0246024c75587b102021d2c83f8d1505ba21d43314019805a39cc01581c11c8602340e78ddf0246007475c807700a2123c24c849b09063acc75d8ebf1d6a1584036841b00323aac29f85170d7e3b02016ce730056073c6ef801d1d7218fc75d817f00ad00ae00e8eb91ce601dc7eb8cf90056086431f8ebb02fa05fc0168dde80573f5c67c8067003a3ae48818eb31ce6079c0fa81fb03f207dc7218ebd1d62388c04681791bbe453445a8eab0992138c08082e31d6e107428387851545007600e802b00af3f5c67c402b8056015c00e8e7300ee01a410c863b0bea3aec4598d1a80d300ac02b801d1ce607e40fb812d1c46086c0bc841522ae377a015c07700ae39cc034812d0056085a096c01d1fae39cc0fb8e2300ae33e40be81791bbe04662da815a805701a430f805700563ad427f801d1ce601dc106808119f2040c08c8d0929ee132402e852f0cb63aca08cc0771ce6015c034820d27a502069e9875c80d300747eb802b1d6a39cc03b8057043207dc71181f51c8602340fc8eb103ce3d8c10d8e1309fe01b400e8cf9020605e46ef91571d561b041718ec1200e1ad4802978a80af00ac75a84ff00da00747398077035e073c0e081d71bbe390c091805719f2040c0bc817f007e388c75d81f700d2087c04f80811d66106c2c18ebd02323ac422e808d105e40143d69007225e063c16e8ec10b920fdc28e8eb68233075c1f8409f83da160c75e408199f202341f891491d623aac171976914561ec2034c01d1ce6073c6ef805719f205fc8aa8eba80af3f5c00e404f9d6a491c2318eb71082198a015c01d1fae00aa016c05920cd00ae00e8e73005a377c7f481cf116a01dc01581f71ffa431410c402b803a39cc0168ddf116a3fa40e78cf900563acc021852500ee388c0be90c3090a3af475f81f1009e13a49e981f503f2390c758808d19523ffc1618cf105d25df2027c059039e22d486084f0805b00b467c402b803a39cc03b802b1bbe)))) (q (q (ReplayFast.packedGroup 6 0x1de40c780091bbe06c403b81ed03d63af4758851b0a7a0fec02b40d98b8e3ce2064c5110c3e026403b8e7303ea242c16e80c903e63ac417e825b0d3903260458511013201dc06480fd1d5605c4266869c8193142c036900701b240142e3934f1e723aca024c0091bbe187c0d880a100923aea050c0091bbe048c285800b1b96171c79c8eb3013f4d3cac290fc810b4d447114047a4fa01dc36486bd1d56097c7604043ade241e468940098012010c013896f02b500b600580188013002475c848f19f2010c8818d7300c2002c899876b0ee21e6442f802d0aba057c094812b008e388a016c09f1d76009c30f800b0b5d00260048eb50086002c03b802d109e1dbcb928eb7010a35cc899812c810b139c459402d80123ad404f8ebb09fe1494013861f001600b467c8103010a14bc6b984c922661dc4253885f0caa082c2d940099a7a002423b8eb8801300246b98027014213242678eb7013214642d080c91d821af467b40c98a4a01dc23d8ebf0d923aac17c80f7110a41b2050c00b22661dd442880fb004e187c297850309fa3b0475b809918963aac0858e728013010c00580771166440c27384c91d723adc27e847d19f2040c042884f109a1dbc41d800900fd021602191031d7201dc45980270c3e040c042409f804e0464021c0430265021e2478cf8810b132427384b50a5d010e0218e7280af3aa46eb8eaa808700b467c803d00863acc03081af004e002c0df8e4300ae388c09490cd2c6e021475c811700b2133c75b809909aa0572042c0fb00ce187c00586371e723af475b801902da172475a82dd11de144c1fa4057824a07a4005908519f2002c3b591328087010c07d802d19f1010e0d780270c3e010c75d80570932121c75c8eb509fe0e6202bc1af001633e489e8eb9009318fc7394043835e01dc0218e2302fa015c2d28049004e002c02c913d1ba2132475c8eb70a2239cc31b90cd0e1633fcb1b85a10b31015e0438cf88087009c02481af0016015c419877d0086028475a84c909a23adc2d085c702fa390c0f4835e80af002c7af90dd02fa390a021d335269e3ae475e86371ce5009e0058077010a015c759802702f606bc02184c909c635cc024805919f2120c0438eb51c46027c050877b0eee1e7467490dd173a3af204fc085001605ec0d780430992009c2718d7300ae3acc024805919f2120c75a8077010e388c064911b1ce620cc0df8f5f008d016689980fb2271010e042809f004f010c0138d72808701dc021808700ae33e47598eb7083a002c07d84d126e5009e0888059004e3d24021ceb7010a002c03b8e230086120424d8eb519f2056400c92471ae620cc4598f5f099243743d28e431ce6171c0fa825880873adc02b8eb300860164029805f1ae633e467896d08087388c75b80850016010c2418eb5248e20cc7af90dd1c8604bc0bec1bf1ce504be005808509063ad492388331ebe437472180272869010e7118eb700ae3acc013800b19f2010c0ac816b0ed61e6486e812e82d733e4005808322661ec46788fff1ae5056602b8eb3001606bc6e881339ae604460e78e7280af0214005848f08ee33e475a81111c46015c75b8019248e35cc41991031ebe071c023405799f23ad402b809e8223009c088408582663acc75c80271ce60444711808509fe13f475a8eb708f6026475f810b19510446030812902b9021673981331d66018401380851d6a04440f48e43037e50d2042c0851d7a07ec0998eb300c23ae40058077084a11f428f8cf924fa040c07b82dd1fb6390c09581bf22ce08747a9803882233ae4005800101261dac0168de919f1024e7ef879908ba00540b54009801212ca042c027010a388c09481330125021675c850102223aec31081331d66056467c808502fe39ca0acc11102c6180409981591d650216005817d010a33dc75a417f83e2002c3cc886d21ba183472185c71179021608186210ed62174042868f0b6505f608181f1000233a49fe415988fa166a099ce7300ee05f475c81331c4610c400590dd02b23d7c75a87712de233e42448656826701dc0fb8087043204cc67c4111822239ca0acc8012669044675c8027001601dc0bf8eb300c2124c23c8cf91d6a044486181591e923af408f8e2307e64ef2088ceb919f2040c75a800b035e073c0df8d731c8600f4899876b0eda1eac3bc80a1244a132475b87250222047c71181e919d2063cb5c8ebc82ff05fc8238cf882ff009c0ad8133801606bc0e7813282fb390c0df850e82f7009c0ad4133a27a35ca097d4351c85015e00584eb09be35cc00c8eb6804f04bc2db8ebb004e3ae42ae800b223e015c75a817b02aa054c8458495087e33e49988f5f10be16bc3108e731d7a22d40fd81bf1ae6390c00c90dd1d6e388c04c8fa1026505ee01385b7025e015c75a911f1d763ae42ae800b00ee22cc6b9817b1d66125467c933110be16bc3108e731d7a07ec10c417ba66a01242698cfc80af447c75c855d001601dc244847b19f23acc4c8908b00865bc42d088b30eda3adc494882700ad04be2db8027223e113c0974133898e5a2c07984d51faa166a097cebb1d72002c75984a91322127c2d08eb709962a443108e731d7a07ec84595e2825b416c67c4095ade2132c20e93590ed9009e04a80271d6e3acc20e855d001645142768d730092134421a88251056) (q (ReplayFast.packedGroup 6 0x2ecb2981af004633e487e8c55098e1e4406285c72229015e0048ddf01863acc02680451c86048c04680111ae6002c03b82a900ae014402d8cf91d2a019c739875105ba0a5c7548227051e1f6c3b7874f2de2106c5a78eb880af030c75980091bbe01147218123002235cc75d800b00ee02e40d790fd0f2239cc0eb81af1c86026400480770f961d4414b80571d51030e00880131ae501f60898ecc80af44a475883e10d3901160088d73013201dc03e8ebd0a36177410080f7008a06bc9e381a9003e04dc05b8a1f07c24b8a022c0451d723aec0088d7300fa3af428d85dd263e3acc0048ddf0ac201341008077013203dc00580c31c46048487e87910f2e1f5c7ef882b266a3ad42d084c9086a005c06480570da1032616e838505460a4c75440c380fa3af42ee851b013201dc09881ad226e0ccc4e78ff280fb00446b98057018600446b984ab008a3ae402c8ebb0c4218040048ddf22e6139c2748eb32d9e158458486470c8a1cfc03e8b0d1566388c34780d31d7e122475a40c3802235cc25580451d72016475d86210a0200246ef81af22e613242738eb3009a1584061852f109e20a421d40c3808a3ae475d80111ae606bc255805922e6139c75980091bbe0134264875d0c4214040c2800b018603040828e731d5601f41618fff1c463aa474a82271dfe151c499405999f2040c0244045802235cc255807709c6011475e80590bae03240d7917327f233e402481011d5639cc8a482cf0c6a0872064c0c903ea39ca064c0590bae00248d48077002235cc0228ebd09c6144475d84ab1bbe03248b980b927f2440ca6d8cf90092007c759820b020206942b08b0d1d560eac8a892568193004402b8d7280b300446b98e5b00af0704739404589c6177410088f91cb600d401181cb100a02ec8d2862b203100467398ebb013200246ef800b019233e407d91330022390c0d88c5500ae005406c8eb28023032467c800b1d76011475a91330eda209c25580591d7a00246ef85dd00223ce4759841b15b5004625580c900b23af42ee8cf91d76011475a851b01f63ae400a81af20623d740088e22808b12ac06480591d7a07ec03b87510a3633e404c80090856011472185dd01fa00540d78f15034e06a400f81370546260409d40fd8c6e4e32022c42b0012377c0d880448193032424180c908fa146404d80091bbe3ae400a81af0362390c0fa807d1c4603f475e930d0bba1d3430e40fd81fe140407e40c98192123c7c740d3a24e3d849a740c99d6a3aec0048ddf00163ae400a80ff035e06c4721807d1c4600440698ebd0c420322069c5dd0a363d72008c4ff0012377c00580770c3e032475e85dd0ea218e431686d105ba00440f7873107263ac2064c12109fe07c46748b6f1096217429785b30d121fba03ec1f520623d547a781312dca479202cccf901f6012675d8eb70012377c67c803f0016012475c862100fe1dac3b8885f00fa0164069407d9fbe3adc28c851d1d6a3b04356976480b33aec0248eb90c4233e4280800b0012377c01f807f0eea214429784c9263a171c023ccf91d763ae40048ddf001600fc03f876b0f32449c711805910da3f7c3108501008e3ad425386871366118c306842303e619ba023c04719ed01660fb8e72809333e403b8511009214fc0048ddf007e002c03b84c909c613846b98059035e06c47398e43043a45241f88eab1d62312c39a8ec0809314dc30f8ebb0012377c67c803f0016012403e876b0ee21e64436885f224e388c06480d3a4263aca064c61f19f23ce42e38601013200246ef803f001601dc2468ebf08ee3ad477a850d0c1a3b040f990d11d61012667c80d3091a1ec46788477064e3ad46b980c90092390a069c61f1d7600246ef803f00163acc2b096b0809f5c1403f4015801600540698cf9112a0aa4027806302163aac15690631d51042e03b965e809f0aa404d8077009e48f415740d39d72005424a8ebf0d923aac7b78658817f15fc0428ebc802b3ae4759800b227a33e40048ddf002a3aec05f84871d6902fe7e4910e802b443c3bd879501fe158487e801501a5011604c80091bbe0114005913300b213242d088f90b8e015c72140858012377c00585870109013e67c8e9500163aac68092188027004c23c804e8027139c03b917d00124ecc03b84e722fa004c0eb8e72802701dc02e84e7084e1f0c6e9810b1d723aec04c917d0016004c08b8ebd0c42140408c85091d821a7483280bf1d09046675e80091bbe002c2e389ef1d9e3bfc7d08e22822f01dc2739261084e45f404c8009001623e42ec96b71c861f2c4768717052e4b8c7548bcd16062a0a009c4e70026183cb5b401380ee139c930917d0216341c3e18dd300ba002c32390d32c6e14240938ec10026419471c8e848217139c2888f39091a196429f8f351f39013e75a84e700ee45f493080091bbe002c249848b092233e475c8ebf007e040c27f964900fe00ec3b5811f1fbe042c0278e230b063b3a088c099001601dc04584790926122c2488eb519f2343475c8ebf020644cc27f876b1fbe117423180150cc6042c28e8e230b063af4739887304b60b7412e8eb08217002c9988f5f013200246ef80772dea4ef47398eb11d7a1d441f082f719a103f604580091bbe002c03b812103e23f6416e890b1ce5015e0048ddf0362048c3b5876d0f56) (ReplayFast.packedGroup 6 0x10c00e8c7d014a0064632401d803a010e61d86a716e23014016c6f106dd00765b8801d062200b460280418d4e1bc41208f7a807f0aa434b8cb90cb2274c8c086ab06ca1a72016c6870011007635383e9194100663538c05259a09045b8401386220c3c5984011a9aa2f7a005c68b16e900262df8f571ece1c0c3a0800b001255240b983788013002c38185bf1ece59e40048c9b0cb20c0c25280110aa2166c1ae92748013002cb3c87030b7e004c0048f6916f2195a004c5bf1ece1c0c7ab800b0026374c39687410cb201547a580df01c604540bb849f06aa112c22080092c423c2200ac7330689004e00585bf094e374cb3c84a5089633ec7828703002252042a982ca8023129422584a70a2a14fc06d8f690aa216347ac8658801716fc7ab872b0e06002c0088883237245b400580110e0616fc4418f6706aa5882008c46d08de195c5658e1e801719642c584690e0616fc7b38f570e5a1d0432b800988a61bacaca83791bfa19a2000c00100163af2000c02d1d66000423b8eb900223adc00484cf1ae601742648e7321a6390c00a8cf9020600642e48046801739cc00484c9005a3acc00084771d72004475b84cf1ae60174005801519f2040c8698e4324fa13f403b81fb0a3e03dc2c982dd00390026005801519f200246ef803f000200b475984771d72040c03f877510a2004475b84fd08f63afc00c8ebb1ce614bc3108ebd03f6004a016c0191d7600246ef801519f200fc0008e7300223adc0058561012a3ae4240802d0eda44cc041816b1ae6451c3d8402d8012377c00c8ebb0ac2002c00a8cf900223adc20e8001007e025475c84811d7e010474a8e7300ee209c7e68435099213446b994db035e070402290fc8033005467c800100223adc005847f08f23ae47598103099610749b94015800211f400c8ebb002a3ae40088eb70012377c759804d083a132c2b08435192e209200cc4870001005624180019ce6004475b80091bbe002c75a8505000200b40d780150032123c75984991d76446c24d882f1d7e3f3487e8aed023e077200cccf90012377c00a802d00223adc75a8e73001600649238d73106e1dd499b8101228e3aaa00ac02d1ce606bc00a8d731d7200040248103008501260088eb71d6a491c41b8775005a39cc0d780151ae600040048ddf00164cdc021cf1d19f100b60008eb51ce6004475b80091bbe002c0218eb9005a3d3c67c803f0206013a016c0431d7239cc00081f71d6a004475b80770c3e00b40248d7301fe133c7a04049a2e602042778c24805b010c75c80111d6e3ad4282802d19f1010e0008e73008618fc31b863d1d7a01240088eb70012377c005916d238645a472185c90701012673980430c6e002431f8e690c7a377c8e194310e1619341da8ed71e3e29d2021ce73000207dc03b8218805b39cc0088eb70012377c005803f0206010c03f8eb30eea214429784c9099e436c6b9400180223adc75a8001248e004475b84210a0a4ea2000c0091bbe388c0088eb71d6a141400584c900023ae40168eb309a235cc0248cf9009a446c41988371ebe1dd418b93be809300246ef812100223adc2828e73001601448b990d3093206bc7218ebb03d243f40498790805b388c0008eb91d6a01246b98087002200b475b40499c46000475c80111d6e3ad42828e730012377c00591030382390c0f480491d56123c67c803f020201fc049876a8093451c8814001899200246ef812100223adc75a842100da39cc048800b00ee133c2658d731d66017486d926121a606bc72181e90092041475582c3059a3aa474a8001044e442a024c1e90012377c0908eb51ce6004475b80490f361e743d68f99031e0b742e48ebd03f60fdc2918ec105ca0bac75582c31d5101260f480091bbe002c9df40458246390a009d27d00ee1b2435e8eab138e3b02008ce73002201dc0228d7300261444271863f0a7d004e75c80131d66002c02b876b2de2012467c405780263acc0088fdf0f324cd405f8eb48093028c022c0131d6600440048ddf008a012475a84991d72005407f84d3266a13fc0d781b1200a390c42783d70d01012602284870021011604d80131d6600440058cf901f601142bf8ebd010a3d7c0c5404599f2004c75980110012377c0058eb51c1e1dac7ef87992236035477a93bf1531004e0088013022235ca008c04900b2004423e8eb2802301a40d78049008a390c02b8ebd0012377c09180111ae63aec00590fd00ce1e42034c0111ae6012402880571d7a3aec0048ddf001601dc05c84e309ce3ae475986210ac216bc0048ddf10ba019e3cc9127016d01660088d730092014475d80091bbe01dc75a80590172132427184e71d7201f4759405980ae3af475d8eb50012377c0228e43024600446b9800b035e027c0098eb28093015c75e80451c8600446b98ebb095601dc67c804900b2040475c8eab0a22138c2c883271d6a019c0d796fb0141019e0048ddf0016440c1058eb30ac201a49a74057802235cc03b805709d2019c05a8e7303f64f4a05bce231e3a39ca033c0091bbe3aec0088d7300ae139c7598561009a138c75c84c9008a390c091800b00ee019c05b81af21fa1e5c415843a80cf00246ef8ebb0ac20134005805119f25bc43b688270875015e28d80091bbe01147218123002235cc75d800b00ee030c7598057017a))) (q (ReplayFast.packedGroup 6 0x1b7c3ff834b076a0e546f0412f9826003c5ec803f131a2ce434796d9113a20240978131a34a205418c824f00da1424961412f822a0f145ec400f982603d401f9701001e04c4608400f95da03d401f86610dee003a07ac0f517b21bf409d811519922fcc0b58f0f05161a7435595cc81eb05b45fe86a5025e04ec664816b022a05b45f98bfd0d4a059c90686d706521b7407a83671f6d059e09d8cc9022a05b45f98bfd0d4a0a2c59c869d062a03f435586d32a5d03d6255816718221c2409d8cc9022a05b40b88ad517fa1a945f986eb0a8203d4355869d051605dc605854d00321bbcb378b3882ef0624acd91d081eb04ec664811502e22b540b38c1102ee03d407984c30d620f740d48c0b031239620bbc16d1f8904ee0b6816718222ff4352803f0756469418c829d150e1aac09d836d18261c040bb83332a12177cb04417782ce304401f91a50d562fcc0b68bfd0d4a05c409d836d18260c641d5898d17b21acc0b7833b117e5b2c00c85bb0d22526c7d4413b97e60ef409d417182e20064377816d17fa1a945f9803f0e2e2ce407e811482e3059cb3e8c1082df1fe4a50416d82ce5254608416b97e6202440c90251671059e0b3868b1671059e5f9816b182640b444d88a71e2e20840b38bd929421aac0b695ff022905b68d2803e82cf05ac609902d11363c5c0b3416b97e605ac9d29445027704ec5ec416b929e006478b86ef0d2e195c225837317f9059ea22813b807e0ed46818cc8807f05ac5f9816718221ab430586fb2a5e332409d8c13171a2ce4190868b007d05ae09d92cb1825059e0b38bf30276304c3808b8d0d22195c32c8937086208fca4a844f17fa006435486ef23b622040a087e7117e2b54785828b0d421a7498e86ab29422f6491b8b39056e33220b3c13b18261c043a0816706ee1a4432c871f1b9256542bd4167827632cc609415f8e22227445187e30ec60566785876922b504ee09d8c110dee2e3435686891dde2ce209dc13b2585052e11f8076827704ec2258bfc8277132410580630caa2e34354813a828311848bc846482772ce4125823125923704608413388824b0a098c3e9131a1a945fe94510262111423541318cd253547148fa90295003e388889d1012463408a898d0d4a2ff403b800f28a213d41238ad51816395c0c483290cd20e3c1458e2c825f0fa4609412d8a9a27ac9728d27038e5a42092c54b08a1048607a84c682331ca440890152c4e4744304822f0fb1045e37886a7115d044611f8814821701b440a404f96ae314c18a8be7022e307c0278c730216044208ac119022e04545f3411f829a006208bc11702330024639411797ce045c08c8af103fa2bb45f3911f18ba1a9411641199b62045e00c8be7210e2a0208ac04f16ad044e11f8db682231bfc638404f983e5b644538821009e314c6159024809f1c345408c1f18e65b6444e87f52a422e8c0888c71254e2bc4007816f047e52a40a3967d009d0446639868d183e37c403b410b983e314c34883150cb208fca828be6820b1ab4344952a82070e0c1b8410185fe3bf207ec3152e75005e0048a43002e299c352943b14e1005e00b80098d2e002200bca710992005a07dc5f5236d0366b0e90ba81ab113c2f984af0b82017c015401794ce0354a4a8a6f0dee036438788a30ec6290c03b801704ae29543538c1b2b0e1aac292961b0d39005e533844b01b252545378077047e290c136911f0dda29ac53380d50dee1c3c44f8a311fe2295445188770faa227443188551136237446c8a690ad2150c94a804d0282194400b87470836107433691870d5606248d28614802f1bb400b822b050e1c8414240d9a92a29bc37b80d50e22229c41085a5223e29b42fa8537293218048f28a4326c6299206ac689292a29ba069cb91178615ac1e540c983220d12062c14d0795030eb0b8658817f09d465f40bd9ae235ec1398cca816f30f45b98c072a422f02051cd9f17b9028606b8730813f1aa43ad40959f72418ca0140939f72131a043cdd91a1502165d283bb1761020e385962481030a7ca86407f9276469203ec64d1a5501dea2a820a80db0c6412382490346131401c40698862333a033c5431529016629d8fb080af25f451940478bfa0ecc05a88e102cd01165768046803b1cfc7914019980a00645df8b710de2014463e8a97003a3194022831504e23cdc58486a5047a3232022c01d18ca01441dd8c7c803b007464f805118fa2dc402283b5268d011600c8bbf1a06013a00ec04f00a20074814823f0089014602782650039013e00e92cb18762dc463e8315077a301400e910d065608fc1f290291036327cb0788031c11011663e804f180a2dc400e8019177e28146ab8c6506661a44022404f809e327c00e8b710e8231f400c8bbf00a24d1c1da83bb1a063192028cc3b280a583c1bc8000809f27a400ecca116e21a3c650804f041608fc00e8c3b2e163012027cca1003a30ec00c8bbf180a1be4502825700922c24388889d11365c2c4048f17047e205425e8c651932062480e40498d0e2852022c2471b050076650801d18fa2bb40228c650776378a023ced7205a229c4108ff8808b00645df80439a060ed43fc8ed6803b00645df801d2e02319200ec019177e0ebc6508aed140a0fa43528c8d04ae5144602902d0c86226c11f8f170cba1a0c25e87668033) (q (ReplayFast.packedGroup 6 0x1441688f930b8a3b0c1d682ff038607540e48307146a0bc2183c3ad21c606b20eac5c5075a3e4c0ea965321aa47e4011830721c63382183c08d012238f2178cccd05e2005a0eac1b5011a022c0478d4b0cfa3ca434c8d491aba19ac3328d510902356a0e1c53501123b0c39f808d0116023c31b81d503860fd46ac8d4b0cfa0bf434c83039a9e1cd46ae42ff9d860eb40da85f70e7e0234045808f2d3a1914564821103aa070c6a5867d12263ca46ae8d490cd6354487185a085a31cfc2e282d1042217dc29b8ac922323e4c0da808d0116023c76181d50386352c48986ad1ab90be6045808f03490bde045808f034a1a9c79242f18116023c47388d711c6506c40682eb8fce06920e8c2411285014602881d1055b16f415641d1932e0bac49182f112d60234045808f05ee0ea44ea941b101a203c3f388470f7e46b450681d10cba1a9c70142f785d6248c0288743011a024404587311e0e17cc50d8a0d230e21848d642f185d601443a183af1c3628345058923011a02440458a1b230e21ac3e091ad132d0bae4b98050825b506c4cb4051825a014496589971436023404891dd0c06219443588691efe2044462941b13aa02944dc86fd0e6e1aac8d2896b2a42255215fd1c5283501460968a25141e0ab42d285b9001e0144479814723ad04b69658997025a248c046808f057e095c38b89fb27ee275215fc12d1246265c4b582bf12a90ba64249280857f0234045808f04820afc4dc970728b22752096c997011a022c378812d12d60ba439488af206e1f044248a0d0376074421c42e98d4e25aa096c2eb141a04b4174884285d7023404591ad0f6e0ba6809941b13aa0b9651b810a825b2894048808b238e27ec51b845502590746218809103a211544fd42df9e1e25946f587c885bb17f4ba284f901620b3a168c53712a50b361e7899485230a4400742999a2e2faa0c8c44f0aea197402f85b71322422c88f80970a961ed49948129053206442d09610832306442db82cd094211b47e142cd8322439c0718fc28533422c2ba85b70f6a264488f8cbb228a0a642ba84ed2dc6025c0c8869b052e3c1214cd08b0aea16dc4c8865d05823dbc88f87b519c21a820b9c03705360b2a0abc0390ca60a6204bd2f1066a0cdc0b982cd012e02640928156812f1a8404b83ef059a4bc419a83370d42025c01c842f08e211cc7da42cf813230c2166d30502e7513c0b942cb8d3a0efc3504173a5e20cd493e898b087e15d2081c173066e00cc38581031ed50b163948f770ffa0cb41a28b5904822e9215bc64d1eed0ace2c491ea8563114c220866908de1a4c4d38e2085030a0464e42af80c601542504281954216a465341d783ae3bea13dcc6b033a393a05fc685074102f605e80bf197a09ec6b540bf850202fa156c7410e061a5c38f42a78d962fa214fc3c111fd0a4ea3b92988523408c08a428f86a20dfa143cbad0b5256446a04275a03e0452134c69d005e39d444942659c5a21e46af869c84bf005434b9679002909762e2873f0d2e1c7c7d3872684b7002400a422f84ae12f200aca83002a1a3c0954015802a29ec352822f113a4634541422fa05a2a0a00ac049223e29f4541902d002a04540338a1914fd0056541911f02962a0c00b902d113a1fd400a8a830dea095c4b98a5702be29e2116c6dd044f2bb438842238df2087e7bf889f2572539a10ec6ed0992468c1058f7f29b1086e7bf889f0d8e0cfa10cc2412599085e353802c841f1bc43e892cd0e520c1c11f88112c620b4a0fec691006107e6301957083ef0f04aad4145869205140a38aaa83df220440c92d083d73ef41f3412b82561e7c525800914a607ac0f7820b047e005ca7c91f703ed07be525800903d61bbc440889d14a6012481641eb8256235435286a703d629245208a2d136a293400b86e3049e291a095c009025507ae35286a71492095c520412b949e294c0f581ef0b4a152c88e820b089e3314890972b214a08fc845805f0e5e29343018a53002e4ca43da8643272e04ac52383b50ac907be52981eb002e36dc11f81ef14921a9487b41ef94a607ac00b81f9113a1fd40f741f99f221c5437c81f795da29120f7d415270d07ae52985ad03d62924105823f0d4a294c87b801683d7294c2d68a4f292a112c52891cf114a21fca4c8603149a154c44b410ba4fa042a0f4c5fd09ed079e690907083bb051473541d3889e3ab2075c3ad01d5074635484da831f1d0c0c7401bacb6006a0e7c70707fd072e0738f52838f1a9413441bf8d5213720d8c62f1a7d069e1a98f3c834b1a9c8d741918b6e36d20c7c0df0f0d062e0a181b68063592406188c91c420ccc018417fab6e1a720bec6a502e105ee199806d144105c63768ad682db1be4a8283bd047e4adca83416b875a0e7a0b3c6f502bd04ee0a689c5058a0f2a097c6f11fe20904a3e40f595da40b2007c16b02ce2f6437e80f5007e04ec608812f12d2003c4618867075e469414e83190d5612ac39c8737076a180450f83a3030a175c6059187003245b42dc968482d7059c5ec86fd001e230c406811507820d3c39c416781ea04ec6088fe7025d04ee09d8009182504ee00788a30dee5042007cb39027604540048c13025e304400789af17b104ee0048c13025e304434480f5001e2f6437c8877007e469438b86ab1672094c2af95991136) (ReplayFast.packedGroup 6 0x3441998705001a01741cd800528160acc3914005817a03441998705000a4c4400682a5011200e4013803b018d009e06883ad00060194006805d0736001405e83330e0a4c4405a8061054a022401c80c12b623c64067831f0116047438f80cd0d0e235c00b80270082234a067c3330e0a162438e8375126e069a066c71f1ad20a1c6b140c180ba001400680d1016a0a9404480bd06661c14988803905464c8c41894411e310016068805d032a018400183ad0122022c06080051b26359c0e296971f2e1cc46638d870e36457c01340c181a2017400183ad012207340e087311d061c64af0405d80c200340688333068e0304067808d0122373402e8dbf0cfa39441ab835920ca3f5c7228e191c82574466e405d80c203441998705016a0eb402e81e303b617f49918f1880bb02f406883330e0a4c4400682a5011200e402e80c6817b018406881991c6901962fd95ad00c3034400682a501120ccc38293111c9600e40309302801b034419980b5075a022c04783a52982003412c88bd1ac1003600180b5001a3ee456582ca801b03441d68333073e02f41ab83a503321c1404489cd001a4c4401c400d81a20eb4199839f016a02f41ac94c10e0a0d1c00680cd0116023c0f280051a8635b40758f972d2e35f4660817900c903ae57a95b115d23c6205ec333075a0e94045808f1afe07040478e76816b03440ce800318d6065c1d680b50e0a0ccc4f3819b074a0ed41ea8357054a37e444380eb017a249c495893d0de21aa485940bd811602f438c933a817b33b40ab80bc81d717c41d6969704f502d6068800318d6065c04480eb016a00644b389b10dde3a8c188950a816b06b44ab895f0de202d2075c19d1cfe0eb42a680eb1a2227bc43e41ad8122022c04781ad0d4e06943f48849238e47f44bf41ad8116023c1754197800603444ae89e5032e277c63589d70d5225ec3788ffb2331065e4f28003032e25720cdc333075a02240468091011617c46f2819d07aa0f4c7288d4d074a130c1fb82a514e6241a0cbc97b011a02440c9c11710d247720abc2f320b90346001808d01a205444ad971b12ad0346001895d1376023404780d082a3568c0458119811e1f8c0d240d192f65164054c2411271014e0a388e6804f235c18888e68007046405480530cfa022c048808f1b021c5c0018d992bca23aa001c09100a6022c05480031b5a009c39a8da88007046400187170152014c33e81ad004e02440458a271b3203442df859a81a30244045867d035a35140478d811f3e030406880910116198433d87931ae9046600187170152014c33e80f3100a04e4908911280a7014c0548027222e1c5c001825705a1014e381871700061a6402991cb023248449f486ea8233009c054808d01160542029c0270e2e1a6405483b3011a022c02985fd2c9604640a8c3031ab104661d993e714c202a404481f503264f3c01c805f176d014e01387170006168416880a91b79009e00180a90e06009c079820103f6081433e894d0b7e0b22013c0030e2e02a475287030cfa48442ed86ea800703b412b894f0be202a41d9808d0116023c0ab80cb000607846a5964b1a9e0c1c33e808d011614a426184171aa9000e04880530152022c6b391670006009a065c08d011e27d402780190d4a4744377910680a74e3401340038bba02240458091011e02a46c082970aaa0a6c2f88f330336065c0d780031842001412a8f972b265a5c6c38da5198e014c6ce806300723b2461a84250cc236849138753050635d433a8daa80a703040068091011605446d3871b1b25009e0cd894f0be202a4044802711da0a5c0654027ab3e17c471d8553076602a40cb8ed31e66066c4a7808b01c2032c14d86991f8a009c6108e6f2b260cf40e480530231072671b805386aa36146ca86c11b2d009e2f88e3b2b3e3f142628089033600e42a980e11e66065c8b3805f00a60cf40e486611c6e022c9f18363004e330c6b782731b8d0726045811927c6359208ccac30e3627e2065c3b305b20b5c9108e6e816b0ba48cc40af9376506c4bd40a9816a0aa406080cb019a033c0468091011e02a438b80af13ca27d4507804f0d4a474408c880f0daa4682057c08d0122022c04782fe815307242f880af03aa02a405a808d011e03b40ab82350612392472a82c705860bf4b2788cc86130224046808f0a5226f48e88811118e51140da89ef0d2a33ca11ac0b5046a14a4183c3bb137908d61d9808d0122023c72e8e4905861a6499d8e4d1cca1afc72987191cc5075689687dc82af023404789d713761a948cf897a815f072405780b513ea1a9407685f102ae2794044808d011e013c8e88811118e0cbc0da84c503aa23444818601119e45ac4d841d5811a023c14d8caf0e51055e4f28089011a024465885e70bca156c2ac860102ae405402741c9839207540cb80a9015e1a6c350829b122601ca0eac1c9038202d4154808d0122022c04781d5046a0bfe1788843238e275c4de89f30cbe4742178c08d011e404c17889df23a22722178cf89011a02448ee42358182032c06680cf011a02444f289f5141e013c3528cb50231075618c81c983924e3405780b503aa01cc26182351f8907569c680b503aa4e34168c1ad0b421c0c9cf85a31e3203cc9f441d5816a05cc0578089032a0664877803883931a5c32c41c3ad42))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc00e89611306539ca0d89a902f6270a00ec08b011e5cf2002c003003a030494c87110d1206d44958687000a02340478659047e516434380c30cb20bd449a9495059614ac83140c18dea000a002c0030dea000c002801d011a023c94c8f910e2224ac95b823f198a51644a189350b4e0ea47838948817b506c4c140a190121ee4046808b2836028201dc863101202340488027017a506c01d40bd90c620244e1941b004d02be046808b121246b44d4403ba30e2722013c08d0122009a00ec005003a00ea030c809011a023c05e80c112e100ee03083af11363c5c04480af0d5600ec4b881f712ea1c5c09880b4818f20540d181331f5100ee030889d108a2024a0d80c70e2e00ea063c89d017a1fd4044824f102a01b411f9533144102f6404941b0fea1ee4001808d0116267c48694e7235a08fc6db89c2816b0a741278268815f018444e8809018e227405e8809283621143dc808d01161a9405a80af235a06ec09e91a5019b26f400d89c2818f02340478971234a03061c88974817b227c7c08002816b469401d40afa34a2432050d1ad121901860468003113a218c40487b90122022c03089590142082c6db80a992ae2584a0d91ad230e256c4808c6b12c5028644e87f5047e539c4ab40618d4e22743f1808b011e0af402ec23f0085014e11f80518416000a021c0770005009e4c19187130d0076002889d0fc6022c047801d1256010c01389568087227444d8f1710c621140018089011a02440458043001e471c8ee897f045e261a021c3af00062bb43a18f230fde25fa00ec89d014a2024a0d87e3126a010c4ad86a704820072021c0430d5a06d438488092836218c42287b901120234048808b007624348d689c31c3617b408a91dd1391010e404941b126a000c42287b9011a022cb41895b007624348d68097138500ee12b8973137a466408a401d8116023c15c400592f600144ae86a70116023c00e889d0fc602a415e4005800a000c021801d113a2024057401d800603d4002c97b1346000c045808f000a257435382230fca0af411f92b71b6e0b5402989da800b268c00180890446202c05781ff043a275a001c051000600744738005028625ea002c003011a022c00281ba804f1a9c18782ba800b014400e897b0f7e0144002801d022e257200ec00502a2255c0a88003000a023404588d7028606cc3df881f26c6249a006c8072095000e00189050006014448886f1000a0bdc4804005804e00340028051011a024401d801d13ca283c02e801900c21eec3db88031f12173c2e894130c021b6c37087030b72025c2ce89b102c6477a030d18f00750176507808d0122022c8c3886b0f8246b4007401d80760034028808d0122022c00e89df00ba461c43587c1235a25ea00ec00500760234048808b011e018400e80a1077647440bb880f101215043df8819037604f42b9902512850286002873f0006022406b87311e4617cc4e1829d102a4694b3c826902f619cc6e4401d80c2023404886ef230e21ac7c487c101ae0dcc00e4061800a1cfc006808d0116251403089ff014217d44f986a5206e261a050c00d236e27244c3814d057d018600680050e7e17cc2e191b71f6627248cb81b4803b0014046808b003a01848d6897e80c3001439f8731003a17cc4f8405d800a1cfc028806113b500ee001802712360284434805d00750286002873f001a000c48b808d0122461c48a80618be6028201dc00312120144488880f118a05bc01d405d801a000c48b806110d20172030c08d0122461c04b891480bb0014006880f00760eac199801d1441009e006800300a20234048805d1222245c8ee802710d62424410881103d600ea02ec00d011a0244028805d231e1edc7c491dd130e1efc40f82f10f763dfc03089ff029a52240f589ac80c300340018089145e02242dd823f29ce05ec4d6405d801a0144046809112f6277c8ee886b0f82062c473400d800a000c00685ef146e12fc38185530fba3e34700400d80c2014402e89d723321a94423800c80c30234047805d00c2463c3db901323a23c5c3de8847000a000c04480910116471c0328a37159a267c216826080cb042c4de406185ca000c486803b101234ba02ec00500060144046808b00ba24444f2873f0bd646dc4dd897b2836203c3df91ad13b6543c723405d85ca0014001805100ba1e8c08a405d811a023c8e8880910320eec002800300a21e8c81289488077000c028808d011e24348e88910801b47f44bd400580a227b40018923011a022c047800512d606943f487bf03710016002805113da0b944ea812d10123d0c4aa40058006248c50d918f00a227b404680910116023c3de87b70fce3e240d2918712d6064450640038006001450d805113da00344b5803b0fc23e24046809105ee1b542e8403b800600344b5805105f227b2006c717000627540068003025a404c0c88a0d0dde0dca006c25713f500160288003000a25ac00680ed13a90036028800313da265c378800512d60234047941b28b22024809823f103224941b989fa800b000c4cb800300a227b437882f6800701440e18005032e000c00689671362003c1de832b14762522006c003032e02d4002803b12c626b44c3800d065628ec4a2403b804e02340488959032625c2013c3bd011a02448ee902b2cc100361de89ac800b) (q (ReplayFast.packedGroup 6 0x5d60018fd882df000c3c5416b80061d3a065c0cb0d39058eadf88c880a71a94378852900a5055e8098f8902e9054629486a721e21e3c03286ab0fce08fc0bf413184de3c3411c93ea825b053436c8342823b0ea4aca839e823312acaf04111977a2b140a687ec82171c4444e87f5203e2bbc0508c6281db019465340eb8cb208fc79340d186223dc2066c657142a4c72065c28b1fa503063458c1a817b094c04740afab1655fc5d540a1829a52741a2409d81ae02d2048c6a72b49023e18790512db1023632a84a0811731145bd8fc7179102266948b3c80a74b3466d928b111609fc3674027802e014c12d808b047e0224013864d1cf23dfc51f8a9b0de21b0c3ad8ff115421a9452f85531526092412396911c023a9c021c1371c51009e045823f002e014c12d832d258a009c54986a50f66005a013c089147e014c12d80271516005c22a826d1542062402187f30ffa3e248099195051602343508e1b09564774552408d802e1bc41b48a5e8087022c11f801700a6010a045d68701162a940468089002e014c12d832d056d02360138a8b0d4a1a9c54990c514bd022e00b86f100ca5154549408981122a4ca2a801700a6096c0448a9304ae297c3538f728113009c5458973154a005c029825b00db0cb437886a50eb63dfca6780658a521a9432e865908621a1c2a289212515014e0298a930d4a005c0138a8b014a29dc19586f10eb63dfc0959521067e044452f4053804e2a2c0528a7711f6093c52f86a700ca005a021d01f04b5009e013801707c61bc40298a930086005435291a30e523dfc3f5806d0cb208fc19f83291442297c1888e911e1626dc1da828b02d628fa036c68714a6014c00b86f115261a94440888b0086005418a80410d9a1fe452f4065805a294a030c23f1059014e029825b002e0eec032823d00c101961dd80271542005c51f8189287a422411f8ec70c99018652f95fd14a5014e02983ad004e2a8400b806115360194036825714bd01b63789237022e0ed443483a3030a42548c3406580a60eb400b86f111f60a2c14e8a5f0d4e0c447939237047e0ed432e8edb088a2b02029c0531536018600b86f111f6093c6778ec714be1a1c11f86a706223a7c76e4053947e005c0a688fb049e17e452f4047827a011a013c043002a23ec013824f0086005408580278086005452f802700a50176a4783ca80a7005c37895a48087294c1dd8017065a28ec52f8043152608f451f8d57204a08fc40c87f51d8e59b454d40438d4a005c37880fc80771bbc394402791f61a9c3528a5f049e2a4a00ecc0115b202745c84005999e3a2a001c003003a227407a800500860074029803b004e22fca5086ab234a249a029c003000a010c045808f034a1f9401d82231255010e498803b8006007444e868f2059009e00e889d0006009c816808d011e001400186f527f6007440c891e804f007444e8003000a267c81688bf2942206435f95ce803b017400e80030076009c05787f500a6018402180a912e1010e3fa802700a6018402180af003a000c37c87110d0e042cb28852a80c3260ca7389a88087010c02980af000a0f8c04481fe80a7007407a800280870074001803b807620243fa8005011a014c911941b12e100ee01d8226804f010c0578089004e02f40368043017a02440468863230e15740578809000a0f8c001870d011609241238065018217ac03083b31e66049c03982c70c7207842ee83831b25018602180af014203ac03040c1908a00141f180910116471c06540bd8aba034405740278122023443191870aba00743fa8003004e539c07a89ac815f1f8c002808b011e02f406680af12c207444c140af847e000c10580af018103363f180050006022c0478db7047e02f60d2801d0fea000c4ab94e7067e08b44ac405392ea539c4cf403b90121fd4046808f0dba0e3c19f8974803b00740c8803a803b00743f180050116023c0d28956803b20243f180050116023ca0d80bd003a06944ad401d803a02f401d8df509922024a0d855d0fea0d1409e80cc803b02f4404941b00761fd44de801d12b6014ca738097133d00763f180030226007205ec0ed017a000c01d820b0fea1f8c11f94e72a22269400e895881db00ec22a803b0fea0014076823f068a04f419f86e1017a1f8c045808f13d604644b195f312890466431808d01221742076cec7007502f63fa803b0153205411f8345067e04f4194801b00a3042c510403b9012022402880a9007627c405e824f138500ee44d8f1700a202440468863230e02a44048003011201940688815045e00ea032c97f13e6506c03240d184ae091c1248089049e00ec030890304da35e497740a9815208fc07680af01a103b63f180050116023c4b082b5061a250a068c95f0183255c048808d10c6461c4b188090f72022ca0d91ad12b631ac48040a990c620243dc8003011a0244045820b015202be0458119000901464538821000613240608051041602440468863230e20243fa87e30f720014045823f003a258c4ab94e7283646b44ac895b14222402028c4c900a208fc26488090fea1ee406880ed29ce506c0578717133d03b64318809000a02240478971004e3c3c036897481a3132406880eb90120014044808d011e05ec8e8897481a3000c067caed02f9030626488090fea1f8c00180890416) (ReplayFast.packedGroup 6 0x30a46208c4529be4d8c61c881913821fd435380a91731044e0a8810b015e055c03c8113190604ec0074113adb2229c410807902264d8c5f841138d1e01e4a6f813b022606ea0abc15100f2042c6428c0f062a4d8c0ab947310322f2464e87f50151054608580af00f205445f88c851852320ca6f81bb02df33140894151968e2dec86b8057877a015c859410b815e01e45698af915c2042c5898ab502771be410f881b062a573a085c07915f202bc5708ad3161e2ad47d58151047e205456240af821602bc5898b0f0276340c562815195a61bc403c8af902a22b2c580413b876a02bc56986f100f22be409d9237158904ee48c8186815f01e40858333027602bc4f0822d175502be0b786f1021604ec19980af2e4608b2057cbc9015e0fac40c888115960aca057c079015d05be085813b066626241168b8a827701e409d8c0f17e20244377894f180504ee03c86f102de1a5c09d416f8122321209dc6a70de2220440c894f276e01e409d816e8217042cb918187866608b2085c0790dda042c5c5809117e1042e0768bc5158a537ca888bbc81db1a9c1f4407981da02940c392cb00f203b41f486a70d4a03b408580972b95042e96580790dea03b4576810a830f4b2c03c80ed01ea227c86b898923463fc45fd8b8b29aa01dc5d98fa88307050c0a38b0680f301e41588c6f037e2c4c60790d7004e050c81187fd25fe43146494079981e0ac4637832d037e0aa458980ed012e3274b998b7b193a59b43fd887f0f7e1e9c3f98f170d4a05346538a17004e0a040db8629252618940c181870a0214b435c81bd0e7201e41e188b6856306fcb8080ec837f2dec5e486a721ae1d6c7bf8c0f01da57bc0528c6e81db4b2c0df8c0f188a435c0768bc90d4e0dbc5bd40eda59606fc1588c930d4a303c622832b1626435c3ad8f7f056e053464e833f047e386c07642b7a59606fc1588c930d4a303cab08c4485634b2c0df8c451626303c15a86fd05610ad609e814d00363272158d2cb037e303c622832b143a093c63783c105620a2c34e86ab292e0d02158c3c115a2303a0dfc2b1037e1bd415a898917ae300c15b90c5001e169c12791cf17ca227419883c110123c6c3b48388856f55b414342b58dea4b2c86b82b5050e1a3c5b48b47043e468a15ac2b1037e012437a927d049e042e03b823f02150ac637a8cc5223e0a1e105823f1c561a945fd970b186506fe15886a72596435c3ad878f1efe211c15a8ccf256e10c42258441047e0b2c14582871e4e539c3648ad3037e2fea15ac2b10d4e4b2c86b943e85630ac45c58bbd210e296a159c6a70d4a2ed2158c02b198a0ac4089800f17161a9c4c7967d18190ac637a8e05173100ae2f984af089e17046db857900550a4e5778b0f215e28e2143cae11732118461942838fe61fd478b8819133a1ce213fc9ab0d7e58f2025c6f507b6527c32195070d5e012c15590c684f71a2481d41f38d7e1b141b6417783e6142c0bb4275852e587416b426f876a0614ade426d99223004582847518c1070634881c084b7076435d950484b349f41d587170169027693e809c84ab0ca4a96424586225972113ce25065d044e089970a83df306c3b48fe082f309040bc41d58de207ba0afcb7d02bd06b6386837b0002089c0ea415f9aa606b40ea815f1706094c58d42438672347211cc00f22220452100c6230402450a11ac6a517f108b61278050844f06ec5b1970b15ba30b45a0814d0dee0a4a10cc23f02b108167f88b888403149c99341fb8d4a38ca0fcc275001d07d65c3901f1de507c6a8994b7170d07ae1228e8882eb07c40ba41e5801e407c02741d583662cc20e8cbdd04a62cf20e6c6ed16fa1c5444e889b1e2e264c117875f17fd06b65c786a70dda1d6c44f80f517b65b6459d41a3834619e20b1c3bd2159055ea9091f32099032e199805080a727740dd805318fe032c0b78c8101ea22743fa81570416065c5f7823f048e407c627833302c5055e065825715ee06ec0298c7f02de32041548b5d28a22fbc57689dd049e313c3218157047e1a0a0b7c0cb00a631fc0dd89dd02de1a9463b94510d22520cb248cd282df05bc5f7805318fe313c90092cc82df014c63f80cb13ba07f2065cba9037605bc64080f515da227445187e30ec62d7460d86ab01962fba0b7cba916ba2fbc0b781bb00a631fc34889dd17523fb435387090666196432b95e10186460412190630cfe5934355857b1f661cb439f839f0bbe00641da81f918f5014e356805282df06e4627405396ba06b4627816f1902014c34b81cc80a72fbc00c8053159631da0e6c1bb0e0a50020d6c1ad17522d747f68890835b06ec199816f19021c144ee81ac82df06ec1a389d901ea3b5c45183b50ec607341c2833302de287c5d4416fa93207cc35381052a520b8c189850102de0f1a0e6cc4f03762bb45f781c98296190a0e1c3ad158107067a2867e837706ec0048c80837701dc11f8c2716ba1a3cb858bee83731a9c10c41b59eee1b8473841b397ea2f420d6c3ab053a2a1c18c824f0bbe3c620d3c6a52a25055e07a889b1e2e59fc5d488cf097a15040ab8c7a834b03d44538821166e0c548258d0317c9066ea6a8fa8832f0924a28820a83270ac4961416f902605ba0c5c23f0d4e05fe576817082f32bb4207821b0d561f9406540038006442a0bbc00320fd))) (q (ReplayFast.packedGroup 6 0x7aa04acdd3011f079c7a2408b8776083a001c0090005013e120830d0de23eea025c3bb00963e12001c08b009e023c0018b4716be1be459b8223118205b4a5081630d7e49a2001c04f011e022c04a8c292db222743fa808b009e000c5f895211756095c38b820b047e028204ac315009e1a3c0478003205a227445188a70fc61d8c410904b012a307438b8b9902b209045eb4095862a4004027408f8006023c02780f5113a1fd412b8717041608fc04a80a181162fc480f8c50812b013c07a889d0fea000c12b820b047e028418a809481432cdc80f8b54812b013c07a88a710420f941da800304ae0694027820b047e03d444e87f5067e407c36e900318b5023e02780f5114e2084045808f17564d8c593408f809e03d44518763113a1f8c5768095011e0864105408f809e023c04ac08b009e2fc40bc8b5e811f03d44518763113a1f8c576822902b1022e04a80a1011602945f2408b800625cc045804f015e40b404788a317322d1c62087632d06071c3568c33292a310a057c04f0d1e0342047c0af0142013c03b823f011603445c58c0d011e09346e940d181422cda057c0a1166e013c35680a101161bd47d78b8a8143028402780770d4e062c02786f50dda4a6c3ad8223168d02860278077011608fc04a8b27174202947d68b98812b013c0458385012a028481688a30ec622743f18077047e2cdc0f78b8a81530b2c91d81211ef1028666792b7089611041658101054248ea04ac08b012a1a1c95b80c31f72418c50a82ca812b0724027408b809e000c12b820b047e1c5c4b9808b205a228c3b180950c86316c08a905315be1ab421892c318d9025645187630006095c0078bfb0a522b7c352952908624b0c606408b80061c5c0278257041608fc3478b69166e20b45aa4071a05a227440483c4809f01c40018717009d01e6343888e809f013c64986a516f6303c63790d700e2000c0278c9300da329caee80fd190901c686b807118de000c03c8973190a2f24188804f1152022c0b486ad0df60912045c1330d260b2c14580ea80f32f24038804f1152324c65390d70f1e019442387631ef212ac26b84310cae1a1c0e38b7a80e3013c02b80712586338c26c4071809e015c1458bc902d21ab486b8c0f01a23214052808a80af1a8416584270982008c04a865c809f000c12b8bc90d4e2874a2a9495089628545bd823f02d214e45d38687061e1ab4366888b111a1fd43e982851f0600ac637901f181d00ae1d68333139e0e7c6e682a3032a03da00dc709119e392c09c81e2800700ac03c800300360974013401b80e2006c05480f501da2b1402b83b50776340c577401b815203d444f801b0dda3fbc0278a0118c60ccc1168ff11779013e57680a1009d02a6576804f003601e457c80530143052c0504071809e006c03c807115f206ec614814d2b1a0b52038c04f003601c40548ae118722e64353814b138902a6027801b03aa0cac353897d022101c603c927d009e1bd403883bd077630740ff828705ea14aa038c05725321c4495b8283047e539c5a340578dda227444d88a711023c5c4108ff91a65013e37a807917e2013c5eb83bd00e22cda027c07917e226241f486a7008a1a945c583bb17f6093c5f2401b8056005c00186f50056013c02b965b08aa006cb8e8e93199e04f422485a50302093c12f4057841608fc02b809b998a05f202bc02b151d013e027820b047e33141598170809f38c4001402b8006015c01580570dda013c0c1809b041608fc84383451172322a04dc04f0306015c37a809b160e16ac0a594b68137013c0c180a90006015c84395191872112c07a874d113a026c3dc81bc809f02a402b86f5180616ac02740a980f22be45f8814300ae000c37a8077047e0354a5b85ab00a5015e001805700f2097202bc057181e2c4c0548bc9223e559c35389c5193902a60018079190a2c4c02b949502d21e241da85370896088460781431b8a31bca8c8c4506660eac2268e97015a2c545bd83831e963a8483282c31a01015e6078079190a2c4c0a18dc518de546462290d719264bfc352882121665cc49db83b512f22f22027cee7166d000e027805700f2000c6288bf1065a2be40048c850dea272c544405780ae000c5f295ff0776205c78b800921ae303c6988a330d6e34ca02bc04f0006015c57783bb01522c4c55a8d57268e08fc8148b108153000c027829300af1bc404880a900ae02bc69840578de202446378ba100ae537c60e809718c502be352832d07763714b03823f256e28cc5e482b5192502a605486a5015e0cb41dd822704e2581c11f9029153d02be5658c5a81531bc4698888110324d8c5aa404f801e01e4001804f19062c3c1dd82711539000e057811300062ddc00780a929ce548411f8815178902a603c8c830fea206476290248007042c08980a9015e01e409d800316be085c5d5809d00f227840fe400386561bc437e8079077a5464a44809125a207549a287890eae581c0a4813f1036207440b86050c0e01ac112823f10063c5c8f094a100061abc35d86b902ea5e1c07c8273020e026c0a883ab05b20b6c14a832482a340a45e3413b8dfa01e45f88b37077a0c5447f952f181a1aac38181c0822702a408580af00f22f5c6148b4726c620643fa8855129e30e40a68345291e5322054c10b015e01e40a8811317ae) (q (ReplayFast.packedGroup 6 0x229c41093630025040ea1d8012819f3e2c4d78ef2819b0c3c18a8bae818f556418a8b94815f510421e81c2813f1bac54383192c120eac18c829d0bbd012e93e81930095026e07a889d0fea082c11f81f5231902066bb82771b1101d63a1863b06fe04d2025c0771b6608c46e940158e1a005480f8016808b3ee426a4013808a012c172804b008a004c038c0030c06469454383190d56513434380cc80970114009861f009601c4040800300ea2aa40249038810301c400986030102447ca4a949916e50206203801280e3004c03885a7239e229443f80812356000a040c01300e2169c8e7889f0416012c02286ed00c22aa404f8ab080e3082c0258045002601c45558b3500c2000c30194992cfa2cea038c20b230208fc022807100c2015c77583650d0e05c2038c04b15522ac455986a9198a53e2030c5f1033a0252025c04b1dd6012c02280130c3e0124816911f08961a9c0578daf0005012e025804929f1012e105823f00261bb4a7c8e8f199e169c218844f164a05045b3404580e2011402580810136018495b823f1a59018638a889d0fea018204dc04500262abca6f8b52810301c4022911f198a082c11f8dff2a3901c602280711b6e331411f8171223e064477540718026169c022861f0e1a1bb45a981c915da333c3d4844b0446468c5b3404b808a004c6d8804b00e2169c5a9844b199e0722038c04b04ae112c66787151d1622743fa80450d4e01dc3248b1e8097082c11f80131b62011402585a716a620b45b3404b841608fc022804b15da01c4352885b168501c687b80448097011438a889d0fea407c5a886a529dd0116022911f008a2ccc37a86a5198a38aa022c0130c3e363c37a8045034e2cca022c04515562cd4009861f1b1e095c58d86a7009501165978b350026169c022804b0d4a525459940699b46000a025ce8b00d20942022cb3b0dee1a2471586a516662cd437b86890e22226c78b889d10c649f4353801316362b8c1178002802701c4025801301ea22743fa8045001e2adc0678290808b004c02280971c62031a022c0710096004c07a889d0fea227c37680810136040c5978b352d96468c7f88b33163643140224103802603d444e87f500e221541a29023047e2d4c07cd48d2991026e0258106808b2cc41dd80448103003c55b811f052101c600983330e1a01c4040809b08aa596c32e80970e164e1cb9c81030a963ee447a409b8102026c00980f5113e1bb407c91a3166503e6105823f002603d444e87f5068a033e0a1812a8137012c00980f5113e1bb404d91a31561026e0258e31156d0206025801301ea227c3768081013623f43ad86a7049e2aa204dc04b1556004c1058ab1047e033a040c01315da0204105927d02f61c4a040c07100262bb493e824f00ee08fc07c801301ea22743fa823f03160d140a68b2480e30294009404b80e225cc04087170102095c00980f5113e2bb437691a316662d6c0258b5081030204775809a81f32cc40b38b1a818f3bac1f4409b87d2004a04ac3ad14523dd2040c071002602541d6853728825254a2a824b20c6020401740958dda004c07a889f0eb61a9c59090a7008901c60098aed0e1a003c0388b61012a554c0258114812b02545948013001e082c5b5823f0d5205fa04ac071002603d444e87f504ae082c11f871703c901c6009800f01ea22743fa80a5022a01860a5901e8027004c04a806100e2084c0078b49022a0f04111880b11825b6c3b48d3280e3018404a809b165a2cbcb388b3b011e01c434392c8813717fc063911f0135031e1058eeb0289026e22586f5199e041c9ce4061812a004c030809b075e1bb48628f070416000c11f8e1b018e2cb45558b33165e1a944a040c78dda17fc19f8f7f23462ac45a886e316cd026e03080950dda003c5a48ab7022a088c0b788c1003207dc3ad814d0d6e0b52030c09500265774007811504ae082c0308b6a812b03e404a81af018d025607c80130dda0254007894b1692088c8d1824f16d50256862820b012a08fc0888b430d4a026a088c21d2e1624fc34381a281f3004c08880f907521bb4864820b1dd608fc089814516362aac23089b729f20a2c0f98687076a04720a2c23f0226026e0a28aad138a026c5a241458dda088c3ad411396662ac45a1816f138a2d9a07cc6ed01f1044600986ed12e603e60078b2916921be410f8ff0812b24b4aee8094818f1c5c00988fd156e431404ac0c70139004e04a80130e1a0dec37a80f9165a044459f804b205e09fa088d27d102a469418c824f05ca08fc2848b43199e05f207cc2a924fa0ef413d81451676023c00087c901f252841ed81110d0e00c459740f98d56044c07c4013802602565988b4100ee08fcb85809516c5004e0098b1d0d4e0c4408280951695004e0a28b1b00261a9c376950a828b088c40d92d081b30b4c06c82d8827f317c80f8bfe8277366c00140a185360bba00fc01f097e240c0508533015a12da09cc5e10005048618583b881d717ec88f85790cee00dc07541138df23c3c76a880b0d7e503a088c6f9117e2304463880910062084a9e82de821731a493d8c0881c300dc07081ca801b0034b1a4107828a54fa023d01f204608fc02341019132189a07cd1a5165d03b60a3838b296d03ae11982ca81ab17d467240d18bde000a057cb2500ce2ca2050c613033e) (ReplayFast.packedGroup 6 0xbc07a889d0fea005c0148257041608fc00280150b5603b201fc02f01ea227401487f5000a005c12b820b047e07e45768247032e49f4033800300e61804a2686ab2bf61b92017c029002e012c12b820b0b2e1c34089804b0dea004c94c88a30ec622743fa868f005200bc00b897304ae082c11f8005007e04fc3528cdb0052005c4b9855d0096351c0078067039a000a01fc253007e407c0838bd2807f04549078c18805f0124009802f0d1a012c014801704ae082c2cb870d06f6000481688a30faa049c16382c10dea08fc1548005035e00fc18a82891b0a22542d594ff07760a9a024c0290096005c12b820b0b2e1c341bd8001002600bc129868d047e00140d98643182d00fe13d802f8052012c00b82570416165c386837b0002049c16382c1000a0f640098585010e3b2c6c682791dd2195424d84891dc23b943d08ee280570c540824029802e00ac4b9802f009240b444e88630fea01dc002892f00063de4255823f0052013480f9475007d0136a3a81148053005c0158973009600bc024902d11363c5c44e87f500ee001449780030052447c00c80b70d5a5b9a017c0171b62005c01589730096050401480050026311c0678bb880571c34014804b00ee08fc190800507b209ac009837b0002057c0158ecb04f20334b8580c6805700a4002804b00262e4caac8584805300a40028017009649f403b8f131ef200ac2fe8835125e12e48c0804d07623cc4910806f016202ac8328669059a00bc0788805128e3fca026c04b00ee4604002802b125e005c2fe804d0042018c02f805b2882397c29c806f01e214dc402934d03b50136002804b00ee00ac41a8f1324fa1c3433490630d3a00bc18280828057001404d4029800a005c01480231b6e382c88f80a8805349f40228db6800b005c03b8005075a17dc398871724fa01847dc9181012a06540148057054a0a8c831828d0aa20b8402a82110c820abc6708520805317dc38b809512e649f41d6844b174e016429b874d005651048328264800b01dc38680170e2e49f40258029000600142d280eb13fa03ba014c077002e1c5c0304005802e1c5c8e7889d10aa001494a87f500e201dc11f8029009a01acb95804b002602dc346951d17aa02f45c4406b8096473c44e8855252a226c78b87f5002e1c3439585fb04c602dc00c83b50e75013638680170e2e001437a8077047e1d1498b81f080531c3400b8717014a1d14aa982671df20fa2002c0050096005c38b91cf113a215403880770b2e004c03593cb095610c402686a10d361a8c7e1906520c63c1427d8055264e00a426884cb0101001609e8093002e0eb4121871724fa01dc04a91810bfa17ec2a88ef90009024e049870d002e1c5c93e8077075a07143988fb90e8a0ff40e186f500423e44452887f024a46ac00c40938e1a005c38b927d00ee0eb40498fb9013a4c5c22593cf2b622e9c29c874520ca260204ec0170332171c03b8717075a015c1528365051a1a1c2fd8ef91d15024e03b80170e2e0eb4121809280d704f42e3870d002e1c5c03b8385035e012c9e58431199e40b444e8863230e450c0c281ed024606343d78fe500d61d1498b8057013a41940ed409d8e2e4c5c7dc8cd926463bc2035c017075a090c38b8431199e40b444d807700d60154125406b80961bd43be84310cae01342a1807100ee165c00b8717035e004c38686ed2c2a0004b02806b0456025424b848502d6075c5e7843308363642049cfeb03b501c603b80170e2e49f483e90912c3a03dc08d903d1b9e018402580931f85005e00b927d0256074c08f804b013a01c400981430dea082c11f86ed2532086c44e87f5203e0d140a691a318b1050e00b804b013a047c105823f00e21bb455c902d113a227c3fa901f23462baa095c0170322047c105823f00e2005c025809d02560504816889d0fea407c08a94df0b4e2bec57541418d1e004a095c0170096027408f820b047e01c4009868f205a05c444e929f1cf5047e03b801724fa447c5d98fa9049e2854343823f00e240b444e87f529aa0322088c60300d101c603880f511363c5c44e8809002e012c93e8197022202941d78077048e535445d8e571f520ca45d982690516047c5ff8acf17c24d241c78601030a06244e88002823f2bb43f7411d97fe2f841978bec8223005c025809d00ee091c0cb927d00e203d444e8809113e1bb4a6a80d71cae3ea41948bb304d2468c1458be1241a2fb2038c04b00e2082ca02801700261c34088809d054e044e1bf8000822301c40258d53002604448018bfe822326bc8018bd2820f483c007407180e2005c025826080e3447c00b804b00261c3493e826b00e243145be8077049e0dec816823f0002229c0d682a710420eec8124071801e447c001801700e2101c081c04b00262f545f189af180d0326a73901f0191005e08381030dea004c347804b205a228c3b1889d0fc6227c376807709ea447c11f8003040a07bc2a18abd0eca005a083c10300261a3c81688a30ec622743fa87e300ee447c11f81ef14b20d12081c6f50206004c347902d11461d8c44e87e3041608fc088864303de5c2c80181068223004c3478d36820f2e7c0528b968207004c347902d114e2084081810726c608da083c0130d1e40b444e87e311461d8c03b823f03de1fd488f8107170a2ea4a428abe820f)))) (q (q (ReplayFast.packedGroup 6 0x16a01ac18b02e606b2005d5dd075e4314005803d00ea01f4087927d0c5609d401a82e080fb01d432c848d0cb901d601e800b218a0ebcaee807503521974788869a80eb096403a800b041a4bb408e816680eb0704008823f068a1fcc78b815f00ea18049a4407580161d0c325807502cd00f60b392ec801714d407190c5075e57740e087431c363d942f4808d001609a432e84110c9e4994229917d0c8e3bdc202913102c200046fd8df71be633546ed8def00fa09cc07f803d05da05da046c51b1869002e2f48a870a6a038c86283af2bba09a470d9447002208fc0af81c121ce02340ad8657298a002c2189436811b0a2c86283af03821d0c11f88a1011a0d149dc87f30ffa104c80983b522224bfc0394075823a00d610680df01ca57741d790c503521d0c7b282690d3629844d0803508ce379c450841307a2080c03a859a823b57741d790c503521d0c93e92e303960c7407b8215023a04d41ad8fbe839743143a1927d0d364b8c18e89a101ee4c4410a811d051e04d20d4cf9f04d1056e86283af2bba057c0e087431c363d9412c826902ce072c7cf869901e6148c0d4815b1c1a38542e48dc28397386caee81c102b61ab470b41c982ce33920e3c149009a0074a4341c582ea0d02044c08901d907069e48973055a05020dfc0b1012a090401741bd834a034473681a7027200ccb5441bb8022016408f95a48367171c30e41a98b8e06a2001c5e3000506b62f28002834f179c00141a5897e000a0d1c4c3000506860d08002833f1314001419d833e000a0cbc6110005064e2e98002831f1864001418d8c36000a0c5c19d0005061e2ac800282f7156c00141738be2000a0b3c5eb000505462a9800282630c0409840bf875202fa070d27d045901fe93e807e80430084070411d81c6063a050c54f0885007e93e824e8023007c00880a1053a0b9409982ca8143096400840438326362a008c011017a047c0219447023a17ac97680a0823b007c07a8043288e02f408f811d001e14a40a8819302be425c345804a82a3047c05b8d8b150a057a021d0a50023064400f80f5288e047c00188af10d221643df8011001e02f402180a1818e03f40254043800602c42a195dd009a05040b3841e803f514412b811d049e007c0078011000617bc25f80a109ea398402187dc803f095c08e824f017a5144026811f218a007c063800302ce0eec0bd8191288e02c44569187202612ac173838c823f04740c181af02a21a9407a824f28a205cc08f801f001d060e026818182a21a9412b80f4823f000c05e85c70d4a054407a817304ae003c02690c502ce031c1dd8191016205ec8c384ab0d420a2c1c688091032047c825417b877621ac4348811118a4744b13828b0dba34e200fc5f5097e13d425d869f003d05ce0a8811d049e095ca288011000617bc25f80a109ea240c8f487dc822318040884101817a22b47c48f170202000c3018ae3009a50b46dd4101855204040af8eaf2691040625f82ef1cda08ec691407b8a5203d2008c101016e01ec04b8011016104061a381911b1602c412c8011817a171c080825701ea05cc0258011016e0a7c0bd40118c0604740c0947509561a6c355818311861d8c82986870021060e08e817e8303047443488c502ff4d240bec19302bd040602681dd004d01ee080807b018d05ee6c5815e80f7180c08e829d014a116c05b86fd0e6e230c3b1824f04b200c403d80f48203180c30f83ab07c61d140bd912b01ea14a40fd86d5053a4254080417b8c060474a2381fb049e03d200fc0a1003e00e2045c08b00c105e604e83c100d505d6196832b00dd05c693e81a2821720647804005800a042a0b7c00504d905b600281d082d7001476c401d800a0072051c005014502260028088804f00140134169800a0b120b3c0050531002e002800a80fb001403e40d3800a034a042c0050109058e0028d9e82bf00140b44159800a17520abc0051a1d05460028e1c8297001468c4149800a3bb20a2c0050ee5050e0028a3c82830014326413f800a1e0a095c00520910496002974882470014af6411f800a57a208ec0051331046e0028c56822700146434107800a3242082c005186d040e0028bba81eb001460040f1800a31e2077c005192903b60028aba81d7001458240cf800a2c5a066c005158d031e0028bf6817b00145f540b7800a2f72058c005181102a60028c2e813b001461f409b800a2dfa04ac0051785024e0028bca810f00145d84081800a25b203bc005189101ce0028c6080e300145d2406f800a308a035c00518d1019e0028b9a80c7001457e4061800a2bca02fc00516b1016e0028b6c80b300145c84057800a2caa026c00515b1012e0028b3c809300145b24047800a2d3201fc00515cd00be0028b748057001458640299f123c5ca988fa2802f1d6c4568f7f2026011a00ac14724f5004e7678002800b00a400980150056001408180f511363c5c45187630096301c0a08be3002e095c5fc82350d5a5264197952920a61804029852525d6003a009c013005706440144013802a005c0148257041608fc002804b002605043218c67005e04544b98e7b0056014a017c04b028240b44518763002a001400b802904ae082c11f864318b2483c6334015807e00bc07a889b1e2e2274014801704ae00140258973002a0474352918c802b) (q (ReplayFast.packedGroup 6 0x22b478b8f51047e1974040843101da026c37e8985011a055a02bc057005300b41d48003003a04bc04a8067253a558437e87f30ff6052478b885901aa024c04685430c064a54014816b1425023603481a523c500b6001801d0296028c353802d0111020e083814d01d5000e04683a9003a511c001874303823c8c0e34003803a511c026811f115e21fc3df800f011e054404b86010282020c0db8629030a00cc0688002812f0074058811f288e50b495e408f801e047c00e9447115e21fc058942d2355023600e807ba88e06ec063404585b2139c350401d8f3e44842db80450a963d1c4a7815f224204f40c8911f008a36c4b14801d0de201ec1a2929d0103019c1208046803b0524019804b00b205b400e868b061e47ec0478cac80f7253c0c8911f02923d6a022c04508b24c0c8904045812e49f4022827c80ab01840a6806a809f027cabb88148083450c2e78189005500de35280f0806b1a940394025803201b4083402180421a942fe8021004a00040d7807303060cb407883bb0292049c14591111f0e2024085402182e617eca2388ad004a3c5c0008021025649f40bf403380f6003a010c8ad1e2e403c36d8020804b17dc0b985fb0c06006437785fd01de000408a86a5115a404c08983bb0e5e003c11c87d1041e4b34155809280433cb4490873c800f0454a3a806a80031c5c1d6927d006a01044b980070bfa3cbc0008195142a112ca2a8bb30a722e9c07b86850042070c057828d110e015424b8409123a009a003c717029201044b98035000e00dc01286ef011e00cc023809b0dfa180c6e9815f0d5a41da019c03500fa00cc0278105042e03d2019c71724fa001c3438659018600cc125404f8e2e052401b80250dde49bc03e830f008225cc01a8f7d00ee085c00740418082012403e80410d4e00d4054802d018d010603e86a7006a00dc01286ef00fa0eb439487fd0082011c05b8255009d010638b8145006e0094377950a806b01f43538037004a1bbc19983ad006a0e841da807d0e2e53941d2828b0082051479b40418d4e1e3c3f3808c806b0cccb1f8717014a05140c28007006e0094377807d006a031c02486a700823cac3438118806b1c5c93e8081014a05140c28007006e009403e80a1006a0602050c6ef1e563cdc25583b503d2070a040c199030a001c01b80250dde49f403e80810156030c343878f1e561d8c255869b0d56456c25586a1051600dc01286ef014a02ac3c787e700fa02360638fd3009100de88f8717006e25cc2fd8001000e066493e85fb0a9603746528080806f00dc1338e310e8900de1338745095e099c3a2927d02a605540038081088e25ba019c033006e0202041c00f285a02c2040c039054a1a74350851d134101f638b80810206525438b83ad00fa021c0a2805702be4d1c37f83b50106019a040c6a50e2e01f40438057062a0164378951e80fb25cc03e85250e2e001c6d88095011a02940338093010204fc2fe80af04de000203ec717000e36c404a80932d12180cac0934b086201f2046c7450e2e021c0499317000e099c30180250dde02ac046951500cd023638b8081262e02ac0038267004a150c377833301421aac04684ab0d420a946c1868701fd028698b80a101571c5c0a440a1800e099c01285430dde1c5c504808d8126180c7964035875a001c19986ef022e0c4491b8869076a0e841cf81850516461c255869b0d563dc2012c02f0e2e02541d6830f006a057c37d86ad004a25cc029952f0dfe0ed404e808386660e7c9328082806b00d44b980530e2e0254353802f24fa0eb409992c308a6194c02780b0806b02c400380190c061c5c04a86a7075a1bc44568f17006a12ac34d86ab0e6e1cf4ad386fd076a06149c7809c806b1c5c04a86a70de2001c39487fd0032180c79686e12a5a00ba012c019000e180c38b80950d5a4d244618763018200ba003c18b0049000638b83ad0e6200040718007006a14c49734035875a1cc400380f329ca0ff41d08ae50dd21b9c2f4909f0d35001e07980e329ca1c5c1d684b90a32146c97383fd07422b949cf4001a9ca1c5c09a83ad0486009493e811d03c229cc01a912d000e037c05589a1085602341d083a507da1a64714815f02623a1c000866b1d0102361d6871724fa04d408e81e114e600d48968007004a02ac4d0842b01be06cc0ef94e51faa4e7a003c3ad0486001c05d80bf06760b7201ac3ad0e2e49f409a811d14e6077c0f08025011a06cc06f83cd1d3202ec0e1833b0069023609a83ad24fa04740ef8a730486023447286a1072e1bac04cc7071f8502361d6927d026a04740f081df14e6023408680df04860e84206833b27c6073c7e1408d8e2e49f405d80bf0676194c01acfc301420572012c173011a026406d80e501ce03a4012803512e6232a046c3ad02e61cc40848973011a090c08781290dd205ec1d083a500720bf47034129875a05cc08782430e2e000c0d386310c7206940f081df14e6594c05d87490072574c094885719ce009a046c173032e0232084c3ad02e61cc409a8109034600d4291869a826b0eb41519719074504260b9810f075a090c09a81e103be29cc3a4865300720e9400981291f2a081c01381091c96160417d8ce6826b1d1408ec2090791043e0c3819f034d03fe09f928a811b0544001407da586057a03ac0f1062a) (ReplayFast.packedGroup 6 0x5c00a83bb0aed005e00a800100fa005c08380f500e63714015c147004d0056000807d000e014c08d80c7002a009a000c2a900520004063804902350006000801f00561bc400383110fa20eec93e805700bd00ae00080bd016236e441080070075005e0159447002e00d40638059077648da01ac02b000e08a49664031810e048490680fd218d005ea23802b000e005c008402b800201ac12b800100e25254377815f1122017a00fc001003e001c015805303aa0272015c007003e05d4015812b006200d401b80671476011a01bc12b03aa00d605486fd0de200d2018c12b0056007c3788007006202a437e803580763edc40886ab0c2e4442018c12b0056007c0188577047a0412018c00703a900ae00f800702360754037401f803e000405e401f8022031c05b9447076e48dc02c40138052046a006c24101d9002e0d280690d4239b40068c34800f49f4005861f0062004c01e802b023e095ca28801f176600e4a6a94550a6208fc25580c90fe63e2402080068057514402240138026002c30f86a50361004e018800b24fa1a9401581070026180c01a84312796214c78b804302b100d635286030cba08fc08f803500e61c5c18c80eb09560df201ac6a51a6a407c0a787f30ff63e2442c887f04024f2a009c02b0062002c93e80130cba08fc1248037023e00d480f87fb10fe18a493e865d049200dc01a86a5047e047c80f87f31e2e1ae40fb810529aa3ea40cf958e80271104218804f005600c493e86a500b609247d48037002605ba02dc6a5005600c4027927d102a00d432c805b02a2010c0af847b053e124496f8104809f180401580310016187c93e86a501ae063c0c6804f0326067c47c87310e8a0c7402e828b053a0a5c01a80f71a3e047c041816f15a210c41e0865d0336041202ed0cb047e09247d48037023e535401a901f020a0d343f9404f806249f40218c34805700c493e9451007a00ac022c0d1034a1a6c350807f011a00e40bd813702721bac2918098805700c408f8257003e002c022802b00d60154746402b8062095c005804f0056203c4348040805700c401e811f04ae514400f8063059e017401589e329aa05e202ec00b008a013c02e4063801601140278031023e095c350828b232a0624015805d8a8623da027c0450062047c12b801f001612ac350828b009e203c3fd91950312172401595810862197411f803e809f0114005887f0c06188a022c031023e095c00f85250896515411f803f0ff621640278045095637b4350404f80d6015494a40458062007c08f800b04ae515411f803f0fe63e24020c603008100fe80f8055068900f606b80448063002c30f86a7029200c40b58a14806300a40a4803128aa057c00581491ef21bec35688ab034900c6a4a8148801b08ec01f400b8d4e002c000800d012625cc08f86a7010e01c401888091032051482540318d4e0214043807122220a2c22d8031028a549a018c28b0d4e0214043814900e249f4033878902be05144d5823f0cba100422b8d791c41003600086a504ae017401a95dd01e2049c1dd828b001a444408f400d81e2202403a400b823e003403183af24fa002c00f90c901020062005c00d00c649f4352810700ba03ac01e86e3001601cc383804f00a220548d2831900621fcc3748329047e19cc2558f89025a450c2d296fe80c71a9c031400d8d4e0034031c149012a047c066802900e21b8c0a881bc801b047c93e802d011200340318081819e045404086e301a1022601686a5020e00d407580f12cda1fd403ac81900ea412a031d27d005a022400685f5011e018403180910cba10c40a08976812308fc0a189aa808b3a5c123829b0089023e016927d0102046c0488e2d011e3ea4a2a408f811e523c04b4091a4fa02042a194510536027c167808f047e19742188090811f096c047409f853649f40409451011a00e404b843119ea197204bc54301232bfc047d4d500dd02362228cf520e902262fa9451034a1a8c34d86a1053601fc04481ab030e00e2044c5f502f6067409c8533015a244a040d4512cda1b8c3f981a520261a84145829b232a061403fc10f034e05ec01c400d805a014c015806b02460cb40178315204a003440c818910120694173920c809306e4024403781c200dc18c405d8d4a03ba01fc1512971008e14e8b1506720cec8d283190a3a0eac1d1927d007e01740d0802301660b3a011c0b90046268202ec29d162a0cec8d283190a3a0eac1d1807f0fe23cfc0d28a22807f0a7458a833b07560e8c18c80df014e1fc401bc19f0ca500b6008801d07560a7400f80d9019608fc0168037013a096c029403780221bc43ad8f7f003e0144373804e805b1c5c008802d007e03841949733002100b693e871700221bc41d5829d003e02d434e80d902e200dc33886ab047e013c0ec8f7f23460412014c001000700b43538029000600740408089005e01747a84081a4fa1bc402bc89102f900b601680a5005100b600e8003029600b4069948f1ea100b600e8003029605242e580870fea20640a283ea8053000c00e8029005a033404a8067240a021a016c00300520074016403f807e0754031402d805a1a9c378956101220492016c6f1012202a2014c02d0006007402b86a7022e21640148f51047e19742188567037d00a60e48057005200b400186f10d4e))) (q (ReplayFast.packedGroup 4 0x401480a5053a004c0b1845b0dfa41dc7db8111076a020c011852924e2281a009c6f1000e1ca43fe802906820ca4070400380260004001874303821bc400387290ffa071407d8f7706520142009c001038200340058007014a01842e6806a800700040e086f1000e000a006c00b000e050493d400b801a002c38b8013001a002c00095dd04ae00ac012400d8002002caee8717000b001c93d8115000a06d42d48026801700a400680010382002c009c02b00d5002e009800703724b3404a8093047e01b432c865d02ae05ac21894fd0015004e37880070136017c966823f00ca51540ab400d8de2001c0b44003805205a2000c003001a01ec0008125000e49ec009400d80f600040018125000e49ec00a4003800201ec3788007001a000c01687290ffa00fa001c001001a001c03d92cd002e27140018060801b001c000807b002e08fc00d865d0862031400680d2803701ec0008007005a006c06b808a803701ec37880070e521ff400b814d115e216407c4017802e01ec37880072a3d005e18a802e802b00b408d4001800201f40039447002a01c404a8059065a00ec7bb92cd104220440a78030802b511c00a800100fa007c003927d002e006c0af86ad29aa19e403c805e80370ecc01081270d2604cc26c867901860b1c00d40178022) (q (ReplayFast.packedGroup 2 0x164025889102be0c3c01986cf0d563752000c00112e600040e08003000a01640059447009622440af80070e521f0405e804d001a525407a400d82ca04ea005c029000b0044001c00d0026002c02a80030009004e00080a50006002c37880070e521ff40098019019e280c03b401380161bc400388811116) (ReplayFast.packedGroup 1 0x4801d000a002c00180590162511c0038001001e040400080050006511c00388811116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39787 : (runProg 6 (evenMask 217) (s39787,get4 s39787 0) p39787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h56 h63 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4560,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1644,(R Z5371 u90 90),Z1644,Z1644⟩,⟨Z2401,Z7141,Z2401,Z2401⟩⟩,⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,(R Z4819 u76 76),Z986,Z986⟩,⟨(R u100 Z1850 100),Z5615,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2662 u113 113),(R (R Z7446 u16 16) u28 28),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),(R Z6829 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7804,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4274 u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5185 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2221 107),Z6976,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z4655,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1672 1),Z5426,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z7199 u16 16),Z2459,Z2459⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R u117 Z1062 117),(R Z4881 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z1866 100),Z5772,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7522 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5060 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3119 u122 122)⟩,⟨⟨Z641,Z4318,Z641,Z641⟩,⟨(R Z1496 u125 125),Z5227,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2240 107),Z7016,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,(R (R Z4751 u76 76) u84 84),Z875,Z875⟩,⟨(R u114 (R u100 Z1741 100) 114),Z5481,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨Z2499,Z7314,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z302 7),Z3883,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z6719,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2888 56),(R Z7596 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z447,(R Z4150 u84 84),Z447,Z447⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5089 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2083,Z6900,Z2083,Z2083⟩,(R u126 Z3303 126)⟩,⟨⟨Z680,Z4382,Z680,Z680⟩,⟨(R u63 Z1566 63),Z5272,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2279 100),Z7064,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z4784 u76 76) u90 90),Z943,Z943⟩,⟨(R (R Z1789 u36 36) u43 43),Z5540,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2613,Z7388,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R Z3994 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z4958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1952,(R Z6779 u16 16),Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z7733 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4215,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1379,(R Z5120 u84 84),Z1379,Z1379⟩,⟨Z2151,(R Z6934 u16 16),Z2151,Z2151⟩,Z3333⟩,⟨⟨Z702,Z4440,Z702,Z702⟩,⟨(R Z1605 u127 127),(R Z5329 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2342 u125 125),Z7098,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z4571,Z787,Z787⟩,⟨Z1651,(R Z5380 u90 90),Z1651,Z1651⟩,⟨(R u63 Z2415 63),Z7158,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z996 u28 28),(R Z4830 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u100 Z1854 100),Z5645,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2671 56),(R Z7457 u16 16),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,Z5014,Z1183,Z1183⟩,⟨(R u7 Z1993 7),Z6838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7845,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4284 u90 90),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5198 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2225 107),Z6987,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7248 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1076,(R Z4904 u84 84),Z1076,Z1076⟩,⟨(R u100 Z1870 100),Z5830,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u62 Z2792 62),(R Z7568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4126 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5066 u84 84),Z1235,Z1235⟩,⟨(R u56 Z2044 56),Z6888,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z649,Z4331,Z649,Z649⟩,⟨(R u126 Z1530 126),Z5237,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2255,Z7024,Z2255,Z2255⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u114 Z909 114),(R (R Z4757 u76 76) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z1749 100),Z5492,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2503,Z7338,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z306 7),(R Z3903 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z4937 u90 90),Z1110,Z1110⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨(R u56 Z2897 56),Z7684,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z457,(R Z4163 u84 84),Z457,Z457⟩,⟨Z1358,(R Z5095 u84 84),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z6919,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨Z684,Z4391,Z684,Z684⟩,⟨Z1580,Z5290,Z1580,Z1580⟩,⟨Z2310,(R (R Z7072 u16 16) u28 28),Z2310,Z2310⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4789 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5549,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2629,Z7394,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),(R Z4006 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z4966,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1959,(R Z6789 u16 16),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R Z7739 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,Z4235,Z514,Z514⟩,⟨Z1386,(R Z5140 u84 84),Z1386,Z1386⟩,⟨(R Z2162 u46 46),(R Z6942 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3341⟩,⟨⟨(R u7 Z716 7),Z4451,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5335 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z7114,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,Z4624,Z799,Z799⟩,⟨Z1655,(R Z5398 u90 90),Z1655,Z1655⟩,⟨Z2429,Z7167,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R Z4852 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1858 100),Z5715,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u114 Z2694 114),(R Z7475 u16 16),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z365 71),Z4071,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1197 56),Z5031,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R Z6844 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z625,(R Z4295 u90 90),Z625,Z625⟩,⟨(R Z1473 u61 61),(R Z5206 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2232 107),(R Z6994 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4735 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5454,Z1712,Z1712⟩,⟨Z2486,Z7261,Z2486,Z2486⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1083,(R Z4910 u84 84),Z1083,Z1083⟩,⟨Z1893,Z6269,Z1893,Z1893⟩,⟨(R u117 Z2863 117),(R Z7588 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4131 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2057 100),Z6892,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z657,Z4343,Z657,Z657⟩,⟨(R u126 Z1542 126),Z5245,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2266 u36 36) u43 43),Z7031,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R (R Z4763 u76 76) u84 84),Z922,Z922⟩,⟨(R u100 Z1753 100),Z5513,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2521 57),(R Z7356 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3978 u76 76) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1119,(R Z4942 u90 90),Z1119,Z1119⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7692 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z462,(R Z4172 u84 84),Z462,Z462⟩,⟨Z1368,(R Z5104 u84 84),Z1368,Z1368⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322⟩,⟨⟨Z690,Z4403,Z690,Z690⟩,⟨Z1585,(R Z5314 u90 90),Z1585,Z1585⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7078 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R (R Z4797 u76 76) u90 90),Z971,Z971⟩,⟨(R u107 Z1802 107),Z5567,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2644,(R Z7412 u16 16),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z4972,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u118 118),(R Z6796 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4255 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,(R Z5150 u84 84),Z1391,Z1391⟩,⟨(R Z2183 u122 122),Z6957,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3355⟩,⟨⟨(R u7 Z723 7),Z4515,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1635,(R Z5344 u90 90),Z1635,Z1635⟩,⟨(R u126 Z2384 126),(R Z7129 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),Z4642,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z5420,Z1659,Z1659⟩,⟨(R u107 Z2438 107),Z7182,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z4863 u76 76),Z1054,Z1054⟩,⟨(R u100 Z1862 100),Z5761,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u117 Z2761 117),Z7499,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1203,Z5049,Z1203,Z1203⟩,⟨(R u71 Z2016 71),Z6858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3115⟩,⟨⟨Z631,(R Z4308 u90 90),Z631,Z631⟩,⟨Z1485,Z5214,Z1485,Z1485⟩,⟨(R u107 Z2236 107),Z7003,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4743 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5465,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2490,(R Z7293 u16 16),Z2490,Z2490⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨Z1099,(R Z4916 u84 84),Z1099,Z1099⟩,⟨(R u117 Z1900 117),Z6525,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2881 56),(R Z7592 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4139 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2069 100),Z6896,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4363,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1555,Z5263,Z1555,Z1555⟩,⟨(R u107 Z2271 107),(R Z7043 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R Z4774 u76 76),Z938,Z938⟩,⟨(R u114 Z1758 114),Z5532,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7369,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3985 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R Z4950 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1948 u46 46),(R Z6749 u16 16),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2939 57),Z7700,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4195,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5113 u84 84),Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z6929,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z696,Z4429,Z696,Z696⟩,⟨(R Z1601 u127 127),(R Z5320 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,Z3519⟩⟩,⟨⟨⟨Z155,Z3758,Z155,Z155⟩,⟨Z977,(R Z4813 u76 76),Z977,Z977⟩,⟨(R u100 Z1846 100),Z5606,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2656,(R Z7430 u16 16),Z2656,Z2656⟩⟩,⟨⟨Z334,(R Z4042 u76 76),Z334,Z334⟩,⟨(R u71 Z1165 71),Z4983,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u118 118),(R Z6808 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3022 57),(R Z7765 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4262 u90 90),Z548,Z548⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5167 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2188 u122 122),Z6967,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3373⟩,⟨⟨(R u71 Z739 71),Z4546,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R Z5363 u90 90),Z1640,Z1640⟩,⟨(R u126 Z2391 126),(R Z7133 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R Z5374 u90 90),Z1646,Z1646⟩,⟨(R u63 Z2404 63),Z7148,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R Z165 u36 36),Z3764,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z989,(R Z4824 u76 76),Z989,Z989⟩,⟨(R u100 Z1851 100),Z5625,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2663 u113 113),(R (R Z7447 u16 16) u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4058 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5007,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7833,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4275 u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5193 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2222 107),Z6978,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4666,Z811,Z811⟩,⟨(R u1 Z1675 1),Z5429,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7217 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R u117 Z1064 117),(R Z4884 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1867 100),Z5781,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7527 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5062 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3120 u122 122)⟩,⟨⟨Z644,Z4319,Z644,Z644⟩,⟨(R Z1497 u125 125),Z5228,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2241 107),Z7017,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R (R (R Z4752 u76 76) u84 84) u90 90),Z885,Z885⟩,⟨Z1743,Z5483,Z1743,Z1743⟩,⟨Z2500,(R Z7322 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z303 7),Z3884,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨(R u117 Z1911 117),(R Z6721 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2890 56),(R Z7633 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z452,(R Z4151 u84 84),Z452,Z452⟩,⟨(R Z1312 u28 28),(R Z5091 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2089 57),Z6905,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z681,Z4383,Z681,Z681⟩,⟨(R u63 Z1568 63),Z5275,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2280,Z7066,Z2280,Z2280⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R Z4785 u76 76) u90 90),Z954,Z954⟩,⟨(R (R Z1790 u36 36) u43 43),Z5543,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2619,Z7390,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),(R Z3995 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z6780 u16 16),Z1954,Z1954⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7734 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,Z4223,Z493,Z493⟩,⟨Z1381,(R Z5122 u84 84),Z1381,Z1381⟩,⟨(R Z2157 u46 46),(R Z6935 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3335⟩,⟨⟨Z703,Z4442,Z703,Z703⟩,⟨Z1606,(R Z5330 u90 90),Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z7103,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z788,Z4582,Z788,Z788⟩,⟨Z1652,(R Z5390 u90 90),Z1652,Z1652⟩,⟨(R u63 Z2417 63),Z7159,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4836 u76 76),Z1023,Z1023⟩,⟨(R u100 Z1855 100),Z5709,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2673 56),(R Z7463 u16 16),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1191 56),Z5016,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1995 7),(R Z6839 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z615,(R Z4286 u90 90),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5200 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2226 107),Z6988,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4704,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z7252 u28 28),Z2482,Z2482⟩⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1077,(R (R Z4905 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨Z2825,(R Z7578 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4127 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5071 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2046 56),Z6889,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u126 Z3202 126)⟩,⟨⟨Z650,Z4338,Z650,Z650⟩,⟨(R u126 Z1535 126),Z5239,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2258,Z7025,Z2258,Z2258⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4758 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5501,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨Z2504,(R Z7343 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z307 7),(R Z3911 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1113,(R Z4938 u90 90),Z1113,Z1113⟩,⟨Z1925,Z6729,Z1925,Z1925⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7688 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z458,(R Z4164 u84 84),Z458,Z458⟩,⟨(R Z1363 u28 28),(R Z5097 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6920,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3319⟩,⟨⟨Z686,Z4394,Z686,Z686⟩,⟨Z1581,Z5296,Z1581,Z1581⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7073 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4791 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1794 100),Z5559,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,(R Z7398 u16 16),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),(R Z4010 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z4968,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z6790 u16 16),Z1963,Z1963⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7740 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4247,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1388,(R Z5141 u84 84),Z1388,Z1388⟩,⟨Z2171,Z6946,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R u7 Z719 7),Z4462,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z7118 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,Z4630,Z800,Z800⟩,⟨Z1656,(R Z5401 u90 90),Z1656,Z1656⟩,⟨Z2431,Z7169,Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3832,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4857 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1859 100),Z5730,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z7490,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1198 56),Z5034,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2010 71),(R Z6846 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z626,(R Z4296 u90 90),Z626,Z626⟩,⟨Z1476,Z5208,Z1476,Z1476⟩,⟨(R u107 Z2233 107),(R Z6995 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4737 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z5456,Z1717,Z1717⟩,⟨Z2487,Z7264,Z2487,Z2487⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨Z1088,(R Z4911 u84 84),Z1088,Z1088⟩,⟨(R Z1894 u53 53),Z6273,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2864 117),(R Z7589 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4134 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5077 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z6893,Z2058,Z2058⟩,(R u63 Z3230 63)⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4350,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u126 Z1546 126),Z5258,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2267 u36 36) u43 43),Z7032,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z4766 u76 76) u84 84),Z926,Z926⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5514,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R u57 Z2522 57),(R Z7357 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3979 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),(R Z4944 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,Z6737,Z1937,Z1937⟩,⟨(R u57 Z2933 57),(R Z7693 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z473,(R Z4182 u84 84),Z473,Z473⟩,⟨Z1369,(R Z5105 u84 84),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6926,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3323⟩,⟨⟨Z691,Z4414,Z691,Z691⟩,⟨Z1590,(R Z5316 u90 90),Z1590,Z1590⟩,⟨Z2323,(R Z7079 u16 16),Z2323,Z2323⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z4799 u76 76),Z973,Z973⟩,⟨(R u107 Z1805 107),Z5570,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2645,(R (R Z7413 u16 16) u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),(R Z4023 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z4977,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u118 118),Z6802,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3018,(R Z7753 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z535 107),(R Z4258 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,(R Z5152 u84 84),Z1392,Z1392⟩,⟨(R Z2185 u122 122),(R Z6961 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3357⟩,⟨⟨(R u7 Z725 7),Z4523,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R Z5345 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2386 126),(R Z7130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z807 u76 76),Z4643,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),Z5421,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),Z7184,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u117 Z1056 117),(R Z4866 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1863 100),Z5763,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7512 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R (R Z5057 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z6869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3116⟩,⟨⟨Z632,Z4313,Z632,Z632⟩,⟨Z1487,Z5220,Z1487,Z1487⟩,⟨(R u107 Z2237 107),Z7005,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3424⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z4744 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1738 u36 36) u50 50),Z5466,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨Z2493,(R (R Z7297 u16 16) u28 28),Z2493,Z2493⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R Z1100 u30 30),(R Z4919 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1902,Z6713,Z1902,Z1902⟩,⟨(R u56 Z2882 56),(R Z7593 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z436,(R Z4146 u84 84),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5083 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6897,Z2071,Z2071⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4371,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1557 63),Z5266,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7049,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R Z4776 u76 76),Z940,Z940⟩,⟨Z1765,Z5534,Z1765,Z1765⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7373,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3986 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),Z4952,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1949 u46 46),(R Z6754 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2940 57),Z7701,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4199,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1374,(R Z5116 u84 84),Z1374,Z1374⟩,⟨(R u121 Z2128 121),Z6930,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327⟩,⟨⟨Z699,Z4431,Z699,Z699⟩,⟨(R Z1602 u127 127),(R Z5322 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2334,(R Z7085 u28 28),Z2334,Z2334⟩,Z3521⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z980,(R Z4815 u76 76),Z980,Z980⟩,⟨(R u100 Z1847 100),Z5609,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,(R (R Z7434 u16 16) u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R Z4044 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z4984,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7772,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z550,(R Z4263 u90 90),Z550,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5170 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2217 107),Z6969,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3375⟩,⟨⟨(R u71 Z740 71),Z4547,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1641,(R Z5365 u90 90),Z1641,Z1641⟩,⟨(R u126 Z2393 126),(R Z7134 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5375 u90 90),Z1649,Z1649⟩,⟨(R u63 Z2409 63),Z7154,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R Z166 u36 36),Z3787,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z992 u28 28),(R Z4827 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z1852 100),Z5630,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2665 u113 113),(R (R Z7449 u16 16) u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4059 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z6835,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7839,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4282 u90 90),Z599,Z599⟩,⟨Z1447,(R Z5195 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2223 107),(R Z6982 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4667,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5432,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7218,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z284,Z3863,Z284,Z284⟩,⟨(R u117 Z1067 117),(R Z4887 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1868 100),Z5818,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7529 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4122 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5063 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2030,(R Z6886 u16 16),Z2030,Z2030⟩,(R Z3121 u122 122)⟩,⟨⟨Z646,Z4327,Z646,Z646⟩,⟨(R Z1498 u125 125),Z5233,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2242,Z7022,Z2242,Z2242⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u50 50),(R (R Z4753 u76 76) u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1744 114),Z5486,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2501,Z7326,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,Z4929,Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z6723,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2891 56),Z7656,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z453,(R Z4159 u84 84),Z453,Z453⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5092 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2091 57),Z6911,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z682,Z4384,Z682,Z682⟩,⟨(R u63 Z1571 63),Z5285,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u100 Z2285 100),(R Z7068 u16 16),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z958,(R (R Z4786 u76 76) u90 90),Z958,Z958⟩,⟨(R Z1791 u43 43),Z5544,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z7391,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),(R Z3998 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z4961,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,(R Z6782 u16 16),Z1955,Z1955⟩,⟨(R u121 Z2956 121),(R Z7736 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,Z4226,Z496,Z496⟩,⟨Z1384,(R Z5125 u84 84),Z1384,Z1384⟩,⟨(R Z2159 u46 46),(R (R Z6936 u16 16) u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3337⟩,⟨⟨Z704,Z4443,Z704,Z704⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5332 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),Z7104,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,Z4583,Z794,Z794⟩,⟨Z1653,(R Z5392 u90 90),Z1653,Z1653⟩,⟨(R Z2423 u43 43),Z7161,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4849 u76 76),Z1044,Z1044⟩,⟨(R u100 Z1856 100),Z5710,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2675,(R Z7464 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z5019,Z1193,Z1193⟩,⟨(R u7 Z1996 7),(R Z6841 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨Z620,(R Z4288 u90 90),Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5201 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2228 107),(R Z6992 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R (R Z4733 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),Z5438,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z7253 u28 28),Z2484,Z2484⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1079,(R Z4906 u84 84),Z1079,Z1079⟩,⟨Z1873,Z6049,Z1873,Z1873⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7584,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4128 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5073 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2050 56),Z6890,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u126 Z3203 126)⟩,⟨⟨Z651,Z4339,Z651,Z651⟩,⟨(R u126 Z1536 126),Z5240,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2261,Z7026,Z2261,Z2261⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z4760 u76 76) u84 84),Z917,Z917⟩,⟨(R u100 Z1751 100),Z5510,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2505,Z7348,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z308 7),Z3955,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R Z4939 u90 90),Z1114,Z1114⟩,⟨Z1927,(R Z6733 u16 16),Z1927,Z1927⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7689 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4170 u84 84),Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5100 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),(R Z6922 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3320⟩,⟨⟨Z687,Z4395,Z687,Z687⟩,⟨Z1582,Z5305,Z1582,Z1582⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7075 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4792 u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5561,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2634,(R Z7400 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z328 71),(R Z4018 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z4969,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1965,Z6793,Z1965,Z1965⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4248,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1389,(R Z5146 u84 84),Z1389,Z1389⟩,⟨Z2175,Z6947,Z2175,Z2175⟩,Z3352⟩,⟨⟨(R u7 Z720 7),Z4463,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,(R Z5341 u90 90),Z1633,Z1633⟩,⟨(R u126 Z2380 126),Z7124,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,Z4631,Z804,Z804⟩,⟨Z1657,(R Z5410 u90 90),Z1657,Z1657⟩,⟨(R u107 Z2432 107),Z7170,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4860 u76 76),Z1051,Z1051⟩,⟨(R u100 Z1860 100),Z5736,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2700 100),(R Z7491 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1200 56),Z5037,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2012 71),Z6855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z628,(R Z4306 u90 90),Z628,Z628⟩,⟨Z1479,Z5209,Z1479,Z1479⟩,⟨(R u107 Z2234 107),(R Z6996 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4738 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u36 36),Z5457,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2488,Z7283,Z2488,Z2488⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨(R Z1097 u30 30),(R Z4913 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1897 u53 53),(R Z6325 u16 16),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7590 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4135 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5078 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2061 100),Z6894,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4351,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R u107 Z2269 107),Z7033,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R (R Z4768 u76 76) u90 90),Z932,Z932⟩,⟨(R u114 Z1755 114),Z5516,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2602 114),Z7365,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3980 u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R Z4945 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1940,(R Z6738 u28 28),Z1940,Z1940⟩,⟨(R u57 Z2936 57),(R Z7695 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z484,(R Z4183 u84 84),Z484,Z484⟩,⟨Z1370,(R Z5107 u84 84),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6927,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3324⟩,⟨⟨Z692,Z4415,Z692,Z692⟩,⟨Z1591,(R Z5317 u90 90),Z1591,Z1591⟩,⟨Z2328,(R Z7080 u16 16),Z2328,Z2328⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,(R Z4800 u76 76),Z974,Z974⟩,⟨(R u107 Z1808 107),Z5579,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2646,(R Z7419 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),(R Z4030 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z4980,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u118 118),Z6804,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7754 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4259 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,(R Z5155 u84 84),Z1393,Z1393⟩,⟨(R Z2186 u122 122),Z6965,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359⟩,⟨⟨(R u71 Z733 71),Z4527,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z5347 u90 90),Z1638,Z1638⟩,⟨(R u126 Z2388 126),(R Z7131 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,Z4644,Z808,Z808⟩,⟨(R u1 Z1666 1),Z5423,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u127 127),(R (R Z7192 u16 16) u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u117 Z1058 117),(R Z4876 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1864 100),Z5766,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7518,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,⟨Z1222,(R Z5058 u84 84),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z6874,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3117⟩,⟨⟨Z635,Z4314,Z635,Z635⟩,⟨Z1490,Z5222,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z7010,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z859 u113 113),(R Z4746 u76 76),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u100 Z1739 100),Z5468,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2495,(R Z7301 u16 16),Z2495,Z2495⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨(R Z1101 u30 30),(R Z4921 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1903 117),Z6717,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2884 56),(R Z7594 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z440,(R Z4147 u84 84),Z440,Z440⟩,⟨(R Z1282 u90 90),(R (R Z5086 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2074 100),Z6898,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4379,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1560 63),Z5269,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2274 107),(R Z7058 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R Z4777 u76 76),Z941,Z941⟩,⟨(R (R Z1787 u36 36) u43 43),Z5535,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7383,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3987 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z4953,Z1129,Z1129⟩,⟨(R Z1950 u46 46),Z6773,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2941 57),Z7719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4203,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,(R Z5117 u84 84),Z1375,Z1375⟩,⟨Z2136,Z6931,Z2136,Z2136⟩,Z3328⟩,⟨⟨Z700,Z4432,Z700,Z700⟩,⟨(R Z1603 u127 127),(R Z5325 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2336,Z7096,Z2336,Z2336⟩,Z3522⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨Z982,(R Z4816 u76 76),Z982,Z982⟩,⟨(R u100 Z1848 100),Z5610,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2660 u113 113),(R Z7440 u16 16),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4052 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7783,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z555,(R Z4270 u90 90),Z555,Z555⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5173 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2219 107),Z6971,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3376⟩,⟨⟨(R u71 Z742 71),Z4558,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R Z5366 u90 90),Z1642,Z1642⟩,⟨(R u126 Z2394 126),(R Z7136 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4570,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,(R Z5377 u90 90),Z1650,Z1650⟩,⟨(R u63 Z2411 63),Z7155,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z994 u28 28),(R Z4828 u76 76),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u100 Z1853 100),Z5636,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2666,(R (R Z7452 u16 16) u28 28),Z2666,Z2666⟩⟩,⟨⟨(R Z360 u16 16),Z4062,(R Z360 u16 16),(R Z360 u16 16)⟩,⟨Z1182,Z5013,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7844,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z602,(R Z4283 u90 90),Z602,Z602⟩,⟨Z1461,(R Z5197 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2224 107),Z6986,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5433,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7238 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,⟨Z1070,(R Z4896 u76 76),Z1070,Z1070⟩,⟨(R u100 Z1869 100),Z5821,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7535,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4123 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),Z6887,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3123 u122 122)⟩,⟨⟨Z647,Z4330,Z647,Z647⟩,⟨(R Z1499 u125 125),Z5236,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z7023,Z2254,Z2254⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 Z897 114),(R (R Z4754 u76 76) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1746 114),Z5489,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2502,Z7337,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨Z1919,Z6725,Z1919,Z1919⟩,⟨(R u56 Z2894 56),Z7663,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z456,(R Z4162 u84 84),Z456,Z456⟩,⟨Z1341,(R Z5094 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2100 57),Z6913,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨Z683,Z4390,Z683,Z683⟩,⟨Z1574,Z5287,Z1574,Z1574⟩,⟨Z2295,(R Z7069 u16 16),Z2295,Z2295⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z4788 u76 76) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1792 100),Z5546,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2623,Z7392,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),(R Z3999 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4964,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R (R Z6783 u16 16) u28 28),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z7737 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4227,Z499,Z499⟩,⟨Z1385,(R Z5138 u84 84),Z1385,Z1385⟩,⟨(R Z2161 u46 46),(R Z6940 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3339⟩,⟨⟨Z705,Z4450,Z705,Z705⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5333 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R Z7108 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,Z4623,Z798,Z798⟩,⟨Z1654,(R Z5395 u90 90),Z1654,Z1654⟩,⟨(R u107 Z2428 107),Z7163,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4851 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1857 100),Z5712,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2684 56),(R Z7465 u16 16),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1195 56),Z5029,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1997 7),(R Z6843 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3092 u64 64)⟩,⟨⟨Z621,(R Z4294 u90 90),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5203 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2230 107),(R Z6993 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),(R Z4734 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1706 u113 113),Z5441,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2485,Z7258,Z2485,Z2485⟩⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,⟨Z1082,(R Z4907 u84 84),Z1082,Z1082⟩,⟨Z1876,Z6245,Z1876,Z1876⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7586,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R (R Z5074 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2052 u36 36),(R Z6891 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3209 126)⟩,⟨⟨Z652,Z4342,Z652,Z652⟩,⟨(R u126 Z1541 126),Z5242,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7027,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,(R (R Z4761 u76 76) u84 84),Z919,Z919⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5511,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2506,Z7349,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z309 7),(R Z3974 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1116,(R Z4941 u90 90),Z1116,Z1116⟩,⟨Z1928,Z6734,Z1928,Z1928⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7690 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4171 u84 84),Z460,Z460⟩,⟨(R Z1365 u28 28),(R Z5102 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨Z1584,(R Z5313 u90 90),Z1584,Z1584⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7077 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R (R Z4794 u76 76) u90 90),Z969,Z969⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5564,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2635,(R Z7407 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),(R Z4020 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4971,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6795,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4254 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,(R Z5149 u84 84),Z1390,Z1390⟩,⟨Z2177,(R Z6949 u28 28),Z2177,Z2177⟩,Z3353⟩,⟨⟨(R u7 Z722 7),Z4514,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,(R Z5342 u90 90),Z1634,Z1634⟩,⟨(R u126 Z2382 126),(R Z7128 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u76 76),Z4641,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,Z5418,Z1658,Z1658⟩,⟨(R u107 Z2434 107),Z7172,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4861 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1861 100),Z5745,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u114 (R u100 Z2706 100) 114),Z7497,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1202 56),Z5040,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2013 71),Z6857,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3114⟩,⟨⟨Z629,(R Z4307 u90 90),Z629,Z629⟩,⟨Z1484,Z5211,Z1484,Z1484⟩,⟨(R u107 Z2235 107),(R Z7000 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4741 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5462,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2489,Z7289,Z2489,Z2489⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨(R Z1098 u30 30),(R Z4914 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1899,(R Z6493 u28 28),Z1899,Z1899⟩,⟨(R u56 Z2879 56),(R Z7591 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2067 100),Z6895,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4362,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1554,Z5261,Z1554,Z1554⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7038 u16 16),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z4770 u76 76),Z935,Z935⟩,⟨(R u114 Z1757 114),Z5519,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7366,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3983 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R Z4947 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1945 u46 46),Z6744,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2937 57),(R Z7696 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4191 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z5108 u84 84),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6928,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3325⟩,⟨⟨Z693,Z4427,Z693,Z693⟩,⟨Z1600,(R Z5319 u90 90),Z1600,Z1600⟩,⟨Z2330,Z7082,Z2330,Z2330⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z976,(R Z4811 u76 76),Z976,Z976⟩,⟨(R u100 Z1845 100),Z5598,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2649,(R (R Z7424 u16 16) u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),(R Z4031 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z4981,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1975 u118 118),Z6807,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),(R Z7759 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4260 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,(R Z5165 u84 84),Z1427,Z1427⟩,⟨(R Z2187 u122 122),Z6966,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3372⟩,⟨⟨(R u71 Z736 71),Z4535,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,(R Z5350 u90 90),Z1639,Z1639⟩,⟨(R u126 Z2390 126),(R Z7132 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z809 u76 76),Z4654,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1669 1),Z5424,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2454,(R Z7198 u16 16),Z2454,Z2454⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨Z1060,(R Z4878 u76 76),Z1060,Z1060⟩,⟨(R u100 Z1865 100),Z5769,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7520,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4103,Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5059 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2021 71),Z6879,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3118 u122 122)⟩,⟨⟨Z638,Z4315,Z638,Z638⟩,⟨(R Z1495 u125 125),Z5224,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2239 107),Z7012,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z4749 u76 76),Z864,Z864⟩,⟨(R u100 Z1740 100),Z5471,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2498,(R Z7303 u16 16),Z2498,Z2498⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R Z1102 u30 30),Z4924,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1905 117),Z6718,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2885 56),(R Z7595 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z446,(R Z4148 u84 84),Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5088 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),Z6899,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨Z679,Z4380,Z679,Z679⟩,⟨(R u63 Z1562 63),Z5270,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7062,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,(R Z4782 u76 76),Z942,Z942⟩,⟨(R Z1788 u36 36),Z5537,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7384,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3990 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z4955,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,Z6775,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4211,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5119 u84 84),Z1376,Z1376⟩,⟨Z2140,(R Z6932 u16 16),Z2140,Z2140⟩,Z3331⟩,⟨⟨Z701,Z4439,Z701,Z701⟩,⟨(R Z1604 u127 127),(R Z5327 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2339,(R Z7097 u28 28),Z2339,Z2339⟩,Z3524⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3762,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z983,(R Z4818 u76 76),Z983,Z983⟩,⟨(R u100 Z1849 100),Z5612,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2661 u113 113),(R (R Z7444 u16 16) u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z338 7),Z4054,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z6816,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7787,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z561,(R Z4271 u90 90),Z561,Z561⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5176 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2220 107),(R Z6972 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3378⟩,⟨⟨(R u71 Z745 71),Z4559,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,(R Z5368 u90 90),Z1643,Z1643⟩,⟨Z2396,Z7138,Z2396,Z2396⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39787 ok39787)
