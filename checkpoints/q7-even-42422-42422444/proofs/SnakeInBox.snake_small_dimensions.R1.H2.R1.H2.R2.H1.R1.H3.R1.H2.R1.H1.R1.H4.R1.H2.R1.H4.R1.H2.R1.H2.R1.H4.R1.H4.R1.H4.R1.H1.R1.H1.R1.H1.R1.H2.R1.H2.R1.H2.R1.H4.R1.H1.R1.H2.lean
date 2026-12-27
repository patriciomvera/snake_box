import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s40757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263909990424) (lf 8560036932408750424090) (lf 90117)) (node (lf 125355869642884) (lf 100059182432280) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 125356540788790) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 9150621008329054142554) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 116557292929064) (lf 828759099465662500) (lf 1155085)) (node (lf 3154468903) (lf 1035951066443415576) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 112163071459380) (lf 6510223439) (lf 6510223439)) (node (lf 17181687998) (lf 5682263784414951669772) (lf 17181687998) (lf 17181687998))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 909834889216999492) (lf 14161207443)) (node (lf 855785096552530086) (lf 954868679756480540) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066907) (lf 1117004869988712502) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 8559964871516177481748) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 128657088217099) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 100060390408232) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 9150566950839874437184) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 8560199058696801173524) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138823) (lf 126452897726488) (lf 7674737332057157451802) (lf 1138823)) (node (lf 127005875364007) (lf 981884780365135896) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 1035933478955040832) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449944113) (lf 1103490770289606676) (lf 7449944113) (lf 7449944113))) (node (node (lf 647199) (lf 11543863368) (lf 7305676356389798494246) (lf 647199)) (node (lf 1450033) (lf 15301148700) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 119860458373172) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 7231799293808627335180) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 112162669420602) (lf 8191237178713918963774) (lf 116558232961156)) (node (lf 1414164371814563866) (lf 15302492188) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1026926280639512634) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 7010483405318030360596) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 15705342091) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 1116994970222805032) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616135) (lf 125358553333832) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 102263909990428) (lf 7231916398394055458848) (lf 1409392645)) (node (lf 1342097980609806346) (lf 954868679756480536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724033677) (lf 1008926174841929818) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 1103509463061299236) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 102263641554996) (lf 7674728331454972461094) (lf 1695919)) (node (lf 3959857203) (lf 102258474123292) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 1117012562409111604) (lf 14832804037) (lf 14832804037)) (node (lf 3326221) (lf 7305631306099873546252) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 1008911876090232843) (lf 8781695128555888640080) (lf 18143619768341)) (node (lf 12953559213) (lf 1035951066443415580) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 1026937275755954234) (lf 14967070927) (lf 14967070927)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491))) (node (node (lf 105563922088080) (lf 116553869918232) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161633475) (lf 15302492200) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 136355146301512) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506547) (lf 936849887629803542) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4899151889) (lf 136348502523932) (lf 8191237162221244547104) (lf 4899151889)) (node (lf 95119232770189) (lf 15302492184) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1008906378532012084) (lf 6375989319) (lf 6375989319)) (node (lf 17249018041) (lf 1103512762401538096) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879587985) (lf 15301959732) (lf 936849889374634032) (lf 11879587985)) (node (lf 1499191) (lf 981884780365135900) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 864791188845625398) (lf 1843413) (lf 1843413)) (node (lf 3522841) (lf 936849886958714892) (lf 3522841) (lf 3522841))) (node (node (lf 981886983952621706) (lf 136348502523976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325111) (lf 126455380754472) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490641) (lf 1035933474257174592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 909828289731313684) (lf 3293509) (lf 3293509))) (node (node (lf 12013854883) (lf 123151745089560) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 102266124582964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047028777) (lf 136355146989688) (lf 7047028777) (lf 7047028777)) (node (lf 9060286475) (lf 6051252716781923729434) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 155659) (lf 9060286488) (lf 7305676349792728727578) (lf 155659)) (node (lf 30239724216359) (lf 13690634264) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 102266124697658) (lf 5436416069) (lf 5436416069)) (node (lf 1648378493358686254) (lf 1117019166726881382) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1206980094371930122) (lf 15301959720) (lf 7453277329477995986980) (lf 1206980094371930122)) (node (lf 7449468967) (lf 15705341976) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 125357210992692) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105569) (lf 6272559594774731063308) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 125356539822091) (lf 909835988728627270) (lf 1220629)) (node (lf 855784546461073558) (lf 1035933474257109020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999920078253867162) (lf 8265123229802647207990) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 125358956036107) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 1008906378532012072) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442819) (lf 9150593972437638709312) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 8781695095570539806740) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 9060024348) (lf 828752502127362080) (lf 1204363)) (node (lf 1035927981531652230) (lf 1116992771199516696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 119858310889544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 663601) (lf 1103478675795738646) (lf 663601) (lf 663601))) (node (node (lf 1187975) (lf 119858310889483) (lf 8560081975002093977638) (lf 1187975)) (node (lf 4362477609) (lf 11543150620) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 15705145396) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 14228299908) (lf 125356808290315) (lf 8560226103384309628990) (lf 14228299908)) (node (lf 103916399648939) (lf 981901273039798300) (lf 103916399648939) (lf 103916399648939)) (node (lf 1576312652513787934) (lf 954865381221662778) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391797) (lf 7674566191972782178324) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 1117019159478976523) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1008911876090232872) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1008926169741606984) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 828753600967917590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 9328721948) (lf 855785095008075808) (lf 10000375941)) (node (lf 102815948431523) (lf 128655745875992) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 128657894244448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 134702523793446) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 105562444922932) (lf 8191246172719034187814) (lf 2214731789)) (node (lf 3959840787) (lf 116553870114844) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 1117015860944044084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 6493992581253686394892) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527685140) (lf 1116998268757737483) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356244527) (lf 136354743648284) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 9150566947541339553850) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 8560036929110215540756) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453079184) (lf 126450682527768) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734143692867) (lf 1008922871206674472) (lf 46734143692867) (lf 46734143692867)) (node (lf 1044962122311188646) (lf 1008926176989413466) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3424633) (lf 7674701301061115166742) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989885655154692) (lf 11543863336) (lf 8560181050895361425440) (lf 1188989885655154692)) (node (lf 103915728511117) (lf 981901273039798296) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 1116992771199516724) (lf 14027448519) (lf 14027448519)) (node (lf 2105565) (lf 1103509464806129726) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 15704612916) (lf 8560145030894435418160) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1116992771199516700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 1053947878135300150) (lf 16644833492) (lf 16644833492)) (node (lf 3277083) (lf 7674728317161321299980) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 15302492171) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292319) (lf 102258474123304) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 1008918479602712640) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 7305766418486741418004) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 11543150616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 116559775957044) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355080093924) (lf 9150593983432754987092) (lf 136355080093924) (lf 136355080093924)) (node (lf 1879244811) (lf 828750302701420570) (lf 1879244811) (lf 1879244811))))) (node (node (node (node (lf 548883) (lf 116553869885451) (lf 882806692369694746) (lf 548883)) (node (lf 56628540203047) (lf 15301247000) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1035930180420157498) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1103475376589717516) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 936849888569327652) (lf 774698310208405636)) (node (lf 12819243183) (lf 3489988636) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 13690798132) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 128655074705419) (lf 936859785516154954) (lf 29139004497941)) (node (lf 136352328261814) (lf 116553870278684) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 8486511180285328752694) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 7674539170375017906196) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 1035951068658057312) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 864793387331960872) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 116561923440712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 7305604289999667413014) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 11543863324) (lf 6494001599448057430048) (lf 1597587)) (node (lf 3288670247) (lf 954865381221548056) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478159274122) (lf 136350985551944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 1103490770692259866) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 15302230027) (lf 909828290939273254) (lf 1302667)) (node (lf 864788446912544912) (lf 13691617308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 125358553333812) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856673923090) (lf 1116994970222805003) (lf 8191291225207982391364) (lf 10256632915856673923090)) (node (lf 102816351084699) (lf 128657088217116) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 1035930175722291258) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 6125057704176870785044) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 2684583960) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644359235) (lf 119852807815208) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 1117012562409111624) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359079) (lf 8560036930209727168534) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 116557561364508) (lf 936849888300892192) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 119852807815192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1117019162968784998) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1103478677137915946) (lf 8121147447) (lf 8121147447))) (node (node (lf 401425) (lf 13691346996) (lf 8560289140584953397286) (lf 401425)) (node (lf 12550824099) (lf 126450682724380) (lf 12550824099) (lf 12550824099)) (node (lf 1827015) (lf 1117019159478976564) (lf 1827015) (lf 1827015)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 119855827861576) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 100067101294632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457250336) (lf 9150593969139103825978) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408193) (lf 828759098391920660) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 3489988632) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1008926169741606952) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 1035951073288568928) (lf 8121032807) (lf 8121032807)) (node (lf 3539321) (lf 8560172038198548529174) (lf 3539321) (lf 3539321)))) (node (node (node (lf 106507) (lf 100059182333963) (lf 6494001601647080685604) (lf 106507)) (node (lf 846773498580123788) (lf 128657088217112) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 954865381221548084) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 1103496271203270726) (lf 1810621) (lf 1810621))) (node (node (lf 3422740499) (lf 837769595577647158) (lf 7674737344151785357360) (lf 3422740499)) (node (lf 101717107957911) (lf 954865381221548060) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1008906378532159542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 5903633724897170210836) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 15705145483) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 116553870114856) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 8043735284817523802176) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457353) (lf 7674728321559367811092) (lf 3457353) (lf 3457353))) (node (node (lf 1315073083908046852) (lf 11543314456) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1468216364308684866) (lf 126455380754484) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16644907236) (lf 9150621005030519259220) (lf 16644907236) (lf 16644907236)) (node (lf 11542921227) (lf 8560009910810986151962) (lf 11542921227) (lf 11542921227))))) (node (node (node (node (lf 1138821) (lf 119856096296984) (lf 1044936278955327514) (lf 1138821)) (node (lf 10847144912193109418018) (lf 837769590141796376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416455883) (lf 954868685662224448) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 1103473178103300116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647185) (lf 100067101990966) (lf 7674737337554715590692) (lf 647185)) (node (lf 16040452267) (lf 13690535964) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 15301410868) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 8191020978444014092300) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 864793392365174842) (lf 1071971072872398928) (lf 46732801187861)) (node (lf 1531963) (lf 126450682888220) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 9150620988537844842550) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 6125039689778361270292) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 981886979388424232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004452) (lf 15705145416) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490139) (lf 7231844335302459260950) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 100059182235659) (lf 7674593220167616217120) (lf 106501)) (node (lf 7046832169) (lf 1035930175722176536) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 981901278542774356) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 1103473179177041956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 136350985551883) (lf 1071957877524906022) (lf 1433735)) (node (lf 105564995960976) (lf 15302230044) (lf 105564995960976) (lf 105564995960976)) (node (lf 186922681532436) (lf 1008926169741606964) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 954868679756480523) (lf 8560226107782356140102) (lf 100615985488019)) (node (lf 846779546229620890) (lf 1035947767908483100) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 125358017298490) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 7674584206371291693076) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 102258473926680) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 15704064040) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 1117015860944044104) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457393) (lf 7674638250666331865110) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 123151744991243) (lf 7305766425083811184672) (lf 1368199)) (node (lf 8633913991695749628042) (lf 15704064024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 100060390408244) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 1103490772168654896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 119852807651339) (lf 7453376411968333201450) (lf 5436219409)) (node (lf 169328347856932) (lf 864791188308672540) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967005335) (lf 918836590779252790) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 7231916387398939181068) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 15301410827) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 116559775957032) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 954868679756546112) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 4832165912) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 126459138850856) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 15705342156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 9060286504) (lf 8191102056431446442020) (lf 1155211)) (node (lf 3288719403) (lf 1035947767908483096) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1035930175722176564) (lf 16040845519) (lf 16040845519)) (node (lf 17248805055) (lf 1103512764549021776) (lf 17248805055) (lf 17248805055))) (node (node (lf 12013707411) (lf 112162400288779) (lf 891817192172601406) (lf 12013707411)) (node (lf 105015642841255) (lf 128655343173660) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 1116992771199664182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 7231799298206673846292) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1008922874092453972) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 126450682724392) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1053958873922830400) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 8191246162823429537812) (lf 3244363) (lf 3244363))) (node (node (lf 125355869642914) (lf 123156845821976) (lf 125355869642914) (lf 125355869642914)) (node (lf 1468229558850871362) (lf 100067101442102) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 129207851638955) (lf 1053965472737525850) (lf 129207851638955) (lf 129207851638955)) (node (lf 100064618266648) (lf 6494001596149522546714) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 155653) (lf 105562176487448) (lf 8781397861293667696666) (lf 155653)) (node (lf 1368103) (lf 102258474123288) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1035927981396901942) (lf 4899528773) (lf 4899528773)) (node (lf 1071985919098699946) (lf 1117021365079048282) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9887580933094851559428) (lf 116557561364520) (lf 7010555471708161441828) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 128657893621784) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 954868679756480564) (lf 6510223433) (lf 6510223433)) (node (lf 140753462083774) (lf 5903624713299868942348) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 936856486981271620) (lf 12013756563)) (node (lf 855785096552530070) (lf 981890277923356700) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245001371) (lf 8043735279319965663286) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 5903651739295679725588) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 112162400288808) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772475619) (lf 1026943873228472384) (lf 15772475619) (lf 15772475619)) (node (lf 3260753) (lf 8191291198819703324692) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204359) (lf 136348502523928) (lf 8560181047596826542106) (lf 1204359)) (node (lf 819750800901554310) (lf 1008906378532012056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439491) (lf 1116998272247857216) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449747505) (lf 1103496267847827476) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 13691617419) (lf 828759099599880230) (lf 647215)) (node (lf 35737416622121) (lf 126450682626076) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 123158993305652) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 7305586270103599759372) (lf 3482023) (lf 3482023))) (node (node (lf 14228299922) (lf 954865381221548043) (lf 7453376422963449479230) (lf 14228299922)) (node (lf 1414162721943142426) (lf 126457528238108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034719) (lf 8486367067296275890234) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260721) (lf 7231844334202947633172) (lf 3260721) (lf 3260721))) (node (node (lf 8191210140627843104918) (lf 136354743804024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602263833815416992) (lf 105557948629032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616103) (lf 1035944469373550664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 105557411463179) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 981890277923356696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 125358956707930) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 1103512761596231716) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 102258474123275) (lf 8191237165519779430438) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 105557411659804) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 125359358738484) (lf 14832803989) (lf 14832803989)) (node (lf 3162383) (lf 7674566187574735667212) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 125357210992651) (lf 1677910037) (lf 1677910037)) (node (lf 105565801365676) (lf 128657893621788) (lf 105565801365676) (lf 105565801365676)) (node (lf 14967070879) (lf 8486457139288823463994) (lf 14967070879) (lf 14967070879)) (node (lf 3522875) (lf 7305658332095684329492) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132496) (lf 119852807454744) (lf 123156108132496) (lf 123156108132496)) (node (lf 15235375299) (lf 15705145384) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 125358554316884) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 999900282413105174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282961) (lf 136347495137291) (lf 8560172043696106668064) (lf 4899282961)) (node (lf 103915460059277) (lf 126457528238104) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 125356539822132) (lf 7449731143) (lf 7449731143)) (node (lf 16712016057) (lf 134703329247300) (lf 16712016057) (lf 16712016057))) (node (node (lf 14027071633) (lf 126450682724363) (lf 999900284157935664) (lf 14027071633)) (node (lf 34638307680295) (lf 125356539822108) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040021) (lf 7822284278442500816950) (lf 2040021) (lf 2040021)) (node (lf 3162395) (lf 1044936278015803404) (lf 3162395) (lf 3162395))) (node (node (lf 981886983751221386) (lf 136348770959432) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 15704883240) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 128655745941568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 936849887495585812) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 15301148696) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 105564659515444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500509225) (lf 8265123246295321624660) (lf 66527500509225) (lf 66527500509225)) (node (lf 13691314187) (lf 6125039693076896153626) (lf 13691314187) (lf 13691314187))))) (node (node (node (node (lf 286731) (lf 9328721944) (lf 7453250302382673575962) (lf 286731)) (node (lf 56628003282983) (lf 116553870114840) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 112162669690938) (lf 7047028805) (lf 7047028805)) (node (lf 16040943847) (lf 136355147186296) (lf 16040943847) (lf 16040943847))) (node (node (lf 95117487743109) (lf 126452897726504) (lf 7674638258362913259556) (lf 95117487743109)) (node (lf 7449600047) (lf 136354743648280) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1035933474257109044) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105537) (lf 6493920523659648335884) (lf 2105537) (lf 2105537))) (node (node (lf 29139004465171) (lf 125356540518454) (lf 936857586492899398) (lf 29139004465171)) (node (lf 136902151184567) (lf 128655745875996) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 1026940574022451254) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260711) (lf 6493947549655459119124) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 1035927976698888232) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 1117018064799334464) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 6272586621870053474326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 9328459804) (lf 7305649331493499338784) (lf 1335435)) (node (lf 8486322024707295297670) (lf 864793387331960856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 15302230088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047094321) (lf 1103489670912180246) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302673) (lf 119858311290970) (lf 855785095410728998) (lf 1302673)) (node (lf 11215908654132681310224) (lf 100067101294620) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 136353133035572) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 7674737355146901635140) (lf 1237015)) (node (lf 105015911276715) (lf 1008922871206674460) (lf 105015911276715) (lf 105015911276715)) (node (lf 1576312102422429726) (lf 981886979388538938) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3424565) (lf 8191075026037589147668) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777241) (lf 1117019160754192486) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644342851) (lf 1035933474257109032) (lf 6644342851) (lf 6644342851)) (node (lf 65427854647335) (lf 125358956036168) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 7231871356900223533078) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 13690437643) (lf 882806692772347936) (lf 11074117765)) (node (lf 129204227498147) (lf 1116998268757737496) (lf 129204227498147) (lf 129204227498147)) (node (lf 990906280989769868) (lf 1117015864433901664) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007269) (lf 1103490771497566246) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 9060286516) (lf 8560181054193896308774) (lf 3288473613)) (node (lf 12550856883) (lf 119852807651356) (lf 12550856883) (lf 12550856883)) (node (lf 1827027) (lf 126459138850868) (lf 1827027) (lf 1827027)) (node (lf 3293455) (lf 7305649320498383061004) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 13691314248) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1117019159478976540) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1026943872825819194) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 6494019607249497178132) (lf 3309887) (lf 3309887))) (node (node (lf 123158188531856) (lf 15703703576) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953868501719538221060) (lf 125358553333800) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166769830) (lf 125358956970074) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728896516) (lf 9060122664) (lf 7674755349754201849888) (lf 1188989886728896516)) (node (lf 103915460010125) (lf 1008922871206674456) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 864793387331960884) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 1103490773510832196) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 136347495333899) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 864793387331960860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 112162400436278) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 7674737324360576057356) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 15302492299) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 105557411659816) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821457) (lf 125358017347648) (lf 17248821457) (lf 17248821457)) (node (lf 3260743) (lf 7674701299961603538964) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 100067101294616) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 119858310889524) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 1035953272848695380) (lf 15638249700) (lf 15638249700)) (node (lf 9328361496) (lf 7305631313796454940698) (lf 9328361496) (lf 9328361496))))) (node (node (node (node (lf 548899) (lf 116557561364504) (lf 891813891624452122) (lf 548899)) (node (lf 10846928735012546469922) (lf 126450682724376) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1486230763019452426) (lf 128655344107578) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040943791) (lf 1103478675124649996) (lf 16040943791) (lf 16040943791))) (node (node (lf 918813498284261508) (lf 136348770959400) (lf 999900283352629284) (lf 918813498284261508)) (node (lf 16040468655) (lf 102258474024988) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 116553870278708) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 128655075401782) (lf 1044946176573243466) (lf 46731190542357)) (node (lf 16644513974) (lf 119852807815196) (lf 16644513974) (lf 16644513974)) (node (lf 14832853205) (lf 1035953270835429430) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 8191048004439824875540) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 1035951066443415563) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 102259413696552) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 119860458373192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 7453178242589612261398) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 9060122652) (lf 828753601639006240) (lf 1597603)) (node (lf 7046766631) (lf 981886979388424216) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 15302492332) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 134702523744288) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 126455380754443) (lf 936849888703545382) (lf 1433739)) (node (lf 105564995961004) (lf 116559775957020) (lf 105564995961004) (lf 105564995961004)) (node (lf 186922681647172) (lf 1035944469373550644) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293449) (lf 7674539165976971395084) (lf 3293449) (lf 3293449))) (node (node (lf 1252017190694215698) (lf 105562176553024) (lf 8560226106682844512324) (lf 1252017190694215698)) (node (lf 855787295844221098) (lf 1117009263874179100) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195679) (lf 128655343288378) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 6493992585651732906004) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293649) (lf 11542954008) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 123151745351720) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 125359358738504) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457383) (lf 828759098526138390) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 119852807454731) (lf 999900283084193824) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 123151745351704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 136355146727544) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 134702523875376) (lf 7986798647) (lf 7986798647))) (node (node (lf 663569) (lf 116557292929076) (lf 7305703380186586021930) (lf 663569)) (node (lf 12550824083) (lf 15703900188) (lf 12550824083) (lf 12550824083)) (node (lf 1826967) (lf 136355146301492) (lf 1826967) (lf 1826967)) (node (lf 3162391) (lf 7305658327697637818380) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 119856096297032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 102266124582952) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556703776) (lf 1117018064396681274) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440961) (lf 7010555462912068419604) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 100059182333976) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 125358956036136) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 128657894506592) (lf 7047274569) (lf 7047274569)) (node (lf 3187075) (lf 7453376400973216923670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 102263909990440) (lf 828753601907441700) (lf 221195)) (node (lf 846771849111306380) (lf 1117009263874179096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 981886979388424244) (lf 16040714443) (lf 16040714443)) (node (lf 140753864720572) (lf 1103509465343000646) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5570224147) (lf 864791188308672523) (lf 8191246178216592326704) (lf 5570224147)) (node (lf 105015777091751) (lf 981886979388424220) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 125356539969590) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 6124994653782087483412) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 136353133035531) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 119852807651368) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 8265096213702441074752) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490121) (lf 8191237155624174780436) (lf 3490121) (lf 3490121))) (node (node (lf 125905692565667) (lf 13691617304) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347394) (lf 15704883252) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407411962059) (lf 1117021364676395092) (lf 131407411962059) (lf 131407411962059)) (node (lf 11543863320) (lf 6493992588950267789338) (lf 11543863320) (lf 11543863320))))) (node (node (node (node (lf 1204357) (lf 123154362794008) (lf 7305793443383040573466) (lf 1204357)) (node (lf 100617059360931) (lf 864791188308672536) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 981890283426496576) (lf 129206509478091) (lf 129206509478091)) (node (lf 909393) (lf 1103475377126588436) (lf 909393) (lf 909393))) (node (node (lf 253963) (lf 102266124582923) (lf 8560226089090658467876) (lf 253963)) (node (lf 12819226791) (lf 116553870016540) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 126450682888244) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 8559955859918876213260) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122309) (lf 102263641669690) (lf 1044957171689521246) (lf 46732801122309)) (node (lf 34638576050203) (lf 15704064028) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 864793387868880954) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 6272613642368306118676) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 126459138850827) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 1008908577555300392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 136353133035592) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539291) (lf 7305631311597431685142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 172037) (lf 100064886702108) (lf 8560036935707285307424) (lf 172037)) (node (lf 10920940892388331929636) (lf 128655343173656) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 112713566560397) (lf 125358554054740) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1103478676735262756) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 136350985707640) (lf 7305766428382346068006) (lf 1695879)) (node (lf 105564995944592) (lf 15704883228) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916741) (lf 125358956036148) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 954868683447631936) (lf 8781587036667273412678) (lf 12282159251)) (node (lf 855786745484361882) (lf 128657490919452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 128656552181818) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 8191093040436098662420) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919787536) (lf 105557411463192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 136347495497768) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 126459138850888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 8560081966206000955414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 126450682527755) (lf 8560145022098342395936) (lf 1630343)) (node (lf 97318390292645) (lf 136347495497752) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 112162400288820) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 1103492971191943216) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 119856096297012) (lf 7674737340853250474026) (lf 10805715085)) (node (lf 169328347856916) (lf 100060390408220) (lf 169328347856916) (lf 169328347856916)) (node (lf 14161600663) (lf 7822257256844736544822) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 7305703363693911605260) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 126452897726536) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 119858310889512) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 981890277923422272) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 8560081965106489327636) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 13690535960) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 136354743648296) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273269289) (lf 136354744336504) (lf 57731273269289) (lf 57731273269289)) (node (lf 9059893259) (lf 7674755344256643710998) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1269899) (lf 9328721960) (lf 8560036937906308562980) (lf 1269899)) (node (lf 3288719399) (lf 128657490919448) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 128655343173684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040845503) (lf 1103509466953613406) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 936853188446388286) (lf 14161191059)) (node (lf 105015642841239) (lf 1116994970222805020) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 1008918478931623990) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 7305586274501646270484) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 125358553333771) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421873) (lf 136347495333928) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 9150539929242110165056) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 8560181044298291658772) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 15302230040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 112162401255478) (lf 15503777987) (lf 15503777987)) (node (lf 130857656139978) (lf 9150593986731289870426) (lf 130857656139978) (lf 130857656139978)) (node (lf 100064886702104) (lf 828753601236353050) (lf 100064886702104) (lf 100064886702104)))))) (node (node (node (node (node (lf 286725) (lf 105557411430411) (lf 6494019610548032061466) (lf 286725)) (node (lf 25841275035683) (lf 105557411659800) (lf 25841275035683) (lf 25841275035683)) (node (lf 5436416071) (lf 128655075672118) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 1117018066946818144) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 119856096297000) (lf 7231916400593078714404) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 1117015860944044056) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 981890277923356724) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973728446) (lf 6051198665889813790732) (lf 15973728446) (lf 15973728446))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 999906881764573252) (lf 14161240211)) (node (lf 828762948696850582) (lf 1008911876090232860) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120410684874907) (lf 1026937275487518774) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 6051225691885624573972) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1008926169741606923) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 954863182198259752) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 8486511185782886891584) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8560226080294565445652) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 136347495104523) (lf 8560226083593100328986) (lf 1335431)) (node (lf 1035923583015338118) (lf 125356539822104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 13691617352) (lf 129207314800843) (lf 129207314800843)) (node (lf 860241) (lf 1103509461987557396) (lf 860241) (lf 860241))) (node (node (lf 9961593105864873607178) (lf 116559775957003) (lf 7305703377987562766374) (lf 9961593105864873607178)) (node (lf 3288719401) (lf 15703801884) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 15302492212) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7674521151578461880332) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 954865384912748602) (lf 7674737351848366751806) (lf 116558232961156)) (node (lf 105016045559979) (lf 15705145372) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756454942) (lf 9150449853951027707962) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 128658296324107) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 954868679756480552) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 128657088217160) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 7674584207470803320854) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 105562444922908) (lf 7674638256163890004000) (lf 4630618117)) (node (lf 102816082665643) (lf 125357210992664) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 1117012565899018330) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1103475378334548006) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 102263909990452) (lf 7453376409769309945894) (lf 1187857)) (node (lf 3959873587) (lf 4832264220) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 1035951066443415604) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 8560009903114404757516) (lf 3211535) (lf 3211535))) (node (node (lf 2214797335) (lf 1035933474257109003) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 1117015860944044060) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 9150539925943575281722) (lf 1827023) (lf 1827023)) (node (lf 3162431) (lf 7674593213570546450452) (lf 3162431) (lf 3162431))) (node (node (lf 123158188531870) (lf 123151744991256) (lf 123158188531870) (lf 123158188531870)) (node (lf 8338874188302428700867) (lf 136353133035560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999238) (lf 128657089200212) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3375481) (lf 1044936278686892054) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4899282969) (lf 136348770959388) (lf 7453376406470775062560) (lf 4899282969)) (node (lf 103915728511141) (lf 15705145368) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 1035927976698888244) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180968632) (lf 134703463465030) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14027202705) (lf 126453166161972) (lf 1044936280431722544) (lf 14027202705)) (node (lf 34638307581975) (lf 1035927976698888220) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 8043645207327418089526) (lf 2040033) (lf 2040033)) (node (lf 3195163) (lf 7305766414088694906892) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 116561923440651) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 136350985551912) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 1116998268757803072) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 999900282278887444) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 15703801880) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 11543314484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 8486484175180238897236) (lf 136904835916005) (lf 136904835916005)) (node (lf 123154362793995) (lf 6272613645666841002010) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 13691314200) (lf 7305703371390492999706) (lf 548875)) (node (lf 56628540153895) (lf 119852807651352) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 954865387127341114) (lf 7047094345) (lf 7047094345)) (node (lf 131407411994831) (lf 1117021365884354662) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 11879702699) (lf 1117019159478976536) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 128655745876020) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018049) (lf 828743704692031500) (lf 17249018049) (lf 17249018049))) (node (node (lf 46731190509587) (lf 1035927976698888203) (lf 999907981276201030) (lf 46731190509587)) (node (lf 12886417590) (lf 1116998268757737500) (lf 12886417590) (lf 12886417590)) (node (lf 990912328639266970) (lf 1053962171786674230) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 128657490919435) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 128655074705448) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 9150620994035402981440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 828747003898052630) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 11543830556) (lf 7674584212968361459744) (lf 1597579)) (node (lf 26940786663461) (lf 102259413696536) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 126455380754504) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1657385142991847472) (lf 1103490770423824406) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1433745) (lf 123156845821963) (lf 882806693175001126) (lf 1433745)) (node (lf 106114751783085) (lf 105564659515420) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 981901273039798324) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529))) (node (node (lf 30238247673875) (lf 128655343173643) (lf 8191246189211708604484) (lf 30238247673875)) (node (lf 105015911276699) (lf 125358553333788) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321435) (lf 1008908577555415098) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 8560009907512451268628) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777233) (lf 136355146301451) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 13690798120) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1035947767908483144) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 116557292929052) (lf 891813892027105312) (lf 13221601413)) (node (lf 129205167038635) (lf 13690798104) (lf 129205167038635) (lf 129205167038635)) (node (lf 990904631520952460) (lf 15705342124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 1103496269055787046) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 9328721972) (lf 8560226090190170095654) (lf 5435957261)) (node (lf 12282388643) (lf 123151745187868) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 15705342004) (lf 1728711) (lf 1728711)) (node (lf 3326223) (lf 7674584201973245181964) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 13691347016) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 136355146301468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818512) (lf 8486511182484352008250) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 136347495137304) (lf 1335331) (lf 1335331)) (node (lf 1459205866317692932) (lf 1035944469373550632) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071983720075411622) (lf 1117012568046501978) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 7453367393773962166294) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188989886728962064) (lf 9328558120) (lf 8560226086891635212320) (lf 1188989886728962064)) (node (lf 846773498580123812) (lf 125358553333784) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040730831) (lf 102259413696564) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 1103496271069052996) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 136348770959412) (lf 8191237171017337569328) (lf 1812111379)) (node (lf 105015777091763) (lf 102259413696540) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 954863182198407222) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375389) (lf 8560226075896518934540) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 126457528238091) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 4832264232) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 128656552230976) (lf 15101206689) (lf 15101206689)) (node (lf 3293511) (lf 8560145015501272629268) (lf 3293511) (lf 3293511))) (node (node (lf 29139809902627) (lf 102266124582936) (lf 29139809902627) (lf 29139809902627)) (node (lf 56629748359235) (lf 123156845822004) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093924) (lf 128658163007572) (lf 136355080093924) (lf 136355080093924)) (node (lf 9060024344) (lf 7453205266386399789082) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 9518817198302440800260) (lf 119855827861528) (lf 936849887898239002) (lf 9518817198302440800260)) (node (lf 10847144907794660253730) (lf 15703900184) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1486237360290619402) (lf 1116994973712973882) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911055) (lf 1103490769752735756) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 11543150603) (lf 1044936279626416164) (lf 253969)) (node (lf 11745452199) (lf 105557411561500) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751184) (lf 119852807815220) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 1116992771199516683) (lf 999913478834339920) (lf 46732801155093)) (node (lf 136352328261814) (lf 123151745351708) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 128658162761782) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 8559982885914686996500) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 128657893621771) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 112162668757032) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474179749) (lf 15302492232) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 7674539171474529533974) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 3489890315) (lf 7231871362397781671968) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1008908577555300376) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 15705145516) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 1103490771094913056) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 15704883211) (lf 999900283486847014) (lf 1695883)) (node (lf 97318457409680) (lf 119858310889500) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681647124) (lf 128657088217140) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326217) (lf 8559982881516640485388) (lf 3326217) (lf 3326217))) (node (node (lf 1252030385236410391) (lf 105562444988480) (lf 8560199086184591867974) (lf 1252030385236410391)) (node (lf 855787295844221082) (lf 1008926169741606940) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843423) (lf 1116994970222919738) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 828752501322055700) (lf 3408183) (lf 3408183))) (node (node (lf 87045020344130017658339344) (lf 3489890328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 15301410856) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 1035951066443415624) (lf 128108608643239) (lf 128108608643239)) (node (lf 3285391) (lf 7231916392896497319958) (lf 3285391) (lf 3285391)))) (node (node (node (lf 882795696851353733) (lf 119856096296988) (lf 1044936279357980704) (lf 882795696851353733)) (node (lf 8633913991695816810634) (lf 15301410840) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 837769590141796404) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1103486374122078256) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 116553870114827) (lf 936849888971980842) (lf 3288604689)) (node (lf 837769598262853778) (lf 136347495333916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1630359) (lf 7084387493895012302902) (lf 1630359) (lf 1630359)) (node (lf 3211543) (lf 7674593209172499939340) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 123154362794056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 11543314472) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 9150620990736868098106) (lf 15101321437) (lf 15101321437)) (node (lf 3506497) (lf 7305703368091958116372) (lf 3506497) (lf 3506497))) (node (node (lf 6644129827) (lf 102258474024984) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182403) (lf 1117012562409111592) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274537) (lf 1117015866581385312) (lf 7047274537) (lf 7047274537)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352267) (lf 105562176487464) (lf 7305658340891777351716) (lf 352267)) (node (lf 846773498580074636) (lf 1008926169741606936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 1008908577555300404) (lf 14966972615) (lf 14966972615)) (node (lf 17248936159) (lf 1103509465611436106) (lf 17248936159) (lf 17248936159))) (node (node (lf 10134659219) (lf 100064618414134) (lf 8560181059691454447664) (lf 10134659219)) (node (lf 105015777091735) (lf 1008908577555300380) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1035927976699035702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 6493929535256949604372) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 981901273039798283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 123151745187880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 1026937276158607424) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565637) (lf 116559775957016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558448218178) (lf 136350985551924) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407411962027) (lf 1026943874973302874) (lf 131407411962027) (lf 131407411962027)) (node (lf 9060122648) (lf 7305649328194964455450) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 1335429) (lf 123151744958475) (lf 7674728324857902694426) (lf 1335429)) (node (lf 127005338427555) (lf 100060390408216) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 1008911881190768704) (lf 120410282221763) (lf 120410282221763)) (node (lf 909361) (lf 1103478675661520916) (lf 909361) (lf 909361))) (node (node (lf 385035) (lf 102266125246522) (lf 8560289139485441769508) (lf 385035)) (node (lf 16040452263) (lf 119852807553052) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 15704064052) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 102263910105146) (lf 1071984267011932264) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 136347495497756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008927827197329612) (lf 7822284280641524072506) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178801) (lf 6493974571253223391252) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 126459139154022) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 125356808290344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099005867796758692) (lf 981901273039798344) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162463) (lf 7674566193072293806102) (lf 3162463) (lf 3162463)))) (node (node (node (lf 303109) (lf 102263641554972) (lf 7305676353091263610912) (lf 303109)) (node (lf 1400875) (lf 1116994970222805016) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 128657088938068) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 1103490771363348516) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 100059182432267) (lf 8560145025396877279270) (lf 1433759)) (node (lf 1466419) (lf 136350985551900) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1035947767908483124) (lf 14295916693) (lf 14295916693)) (node (lf 3260685) (lf 6493974566855176880140) (lf 3260685) (lf 3260685))) (node (node (lf 12282224791) (lf 981890277923356683) (lf 8560289158177139441734) (lf 12282224791)) (node (lf 12953559227) (lf 1117012562409111580) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 1117004870257147962) (lf 1827035) (lf 1827035)) (node (lf 3391803) (lf 8560027921910960783380) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 4832067608) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 119860458373160) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 15705342024) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 882806692101259286) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4899151877) (lf 15703703563) (lf 7305793446681575456800) (lf 4899151877)) (node (lf 97318390292621) (lf 116561923440664) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 954863182198259764) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 1103496269726875696) (lf 25233924200) (lf 25233924200))) (node (node (lf 11879456909) (lf 123154631229492) (lf 882806693846089776) (lf 11879456909)) (node (lf 1387137825643986964) (lf 112162400288796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966907031) (lf 8264979114614571089974) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 8560081960708442816524) (lf 3326231) (lf 3326231))) (node (node (lf 837756402512576650) (lf 15704580168) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309487) (lf 123156845821992) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821471) (lf 1008911876090298432) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 882806691967041556) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 116553870016536) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 136355146301480) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 128658297159782) (lf 8121032777) (lf 8121032777)) (node (lf 9060024331) (lf 8191291199919214952470) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1400971) (lf 13691314216) (lf 6494019616045590200356) (lf 1400971)) (node (lf 4228259887) (lf 1117012562409111576) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1116994970222805044) (lf 1712209) (lf 1712209)) (node (lf 17181819102) (lf 1103512766159634536) (lf 17181819102) (lf 17181819102))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 1044939579503476798) (lf 10403111059)) (node (lf 100617327796375) (lf 105557948629020) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 125358017265718) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 7674521155976508391444) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 125358553784404) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 837769590141796392) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772459235) (lf 8265123235300205346880) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 7674755343157132083220) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 15704883224) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 954863188104085558) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139946) (lf 128658163056730) (lf 130857656139946) (lf 130857656139946)) (node (lf 102263641554968) (lf 7305658335394219212826) (lf 102263641554968) (lf 102263641554968)))))) (node (node (node (node (node (lf 548869) (lf 105562444922904) (lf 828755800259641370) (lf 548869)) (node (lf 30239321546787) (lf 4832264216) (lf 30239321546787) (lf 30239321546787)) (node (lf 7047028807) (lf 1116992774689718326) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 9150621011627589025888) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206973497100812292) (lf 123154362794024) (lf 7305703376888051138596) (lf 1206973497100812292)) (node (lf 4228243495) (lf 126459138850840) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1008911876090232884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105593) (lf 6124985642184786214924) (lf 2105593) (lf 2105593))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 1044942878038360132) (lf 7748434236364146507923)) (node (lf 855785096552431766) (lf 125357210992668) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 999920078253867210) (lf 8486457137089800208438) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211559) (lf 6125012668180596998164) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 981884780365135912) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 1053965470992695360) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 8560289130689348747284) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 136348770959384) (lf 6125057710773940551712) (lf 1597575)) (node (lf 1035927981061849222) (lf 128655074705432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 116559775957064) (lf 129207314768067) (lf 129207314768067)) (node (lf 860209) (lf 1103512760522489876) (lf 860209) (lf 860209))) (node (node (lf 1187979) (lf 116559776407636) (lf 7674638259462424887334) (lf 1187979)) (node (lf 4362477615) (lf 136347495235612) (lf 4362477615) (lf 4362477615)) (node (lf 1794259) (lf 126457528238132) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 981886979388424203) (lf 8560181067388035842110) (lf 116558232961156)) (node (lf 105016045559963) (lf 136353133035548) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393756454942) (lf 112162668871738) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 7453205263087864905748) (lf 3375413) (lf 3375413))) (node (node (lf 35736342749213) (lf 128658296627302) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 981890277923356712) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 1117009263874179144) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 6494001593950499291158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 9060286492) (lf 8560081971703559094304) (lf 4630683653)) (node (lf 129204361732267) (lf 1035933474257109016) (lf 129204361732267) (lf 129204361732267)) (node (lf 990906280989769924) (lf 125359359361120) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 134155586912434) (lf 1103478676869480486) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 139277) (lf 105557411659787) (lf 7674737338654227218470) (lf 139277)) (node (lf 3959840803) (lf 13690634268) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 128657893621812) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 6272631652368769122316) (lf 3244303) (lf 3244303))) (node (node (lf 2214797333) (lf 128655745875979) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244535) (lf 126459138850844) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 8265123232001670463546) (lf 1826975) (lf 1826975)) (node (lf 3244351) (lf 8191102047635353419796) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 15301050392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 981901273039798312) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 1117009269511618644) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408249) (lf 7305766419586253045782) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188972293469110276) (lf 11543052299) (lf 7674737335355692335136) (lf 1188972293469110276)) (node (lf 97318390243469) (lf 136353133035544) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 128655074705460) (lf 14027448523) (lf 14027448523)) (node (lf 2105589) (lf 134705745166440) (lf 2105589) (lf 2105589))) (node (node (lf 936845490254913676) (lf 15704580148) (lf 7305766433879904206896) (lf 936845490254913676)) (node (lf 65425170161703) (lf 128655074705436) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950549) (lf 8486367065097252634678) (lf 16711950549) (lf 16711950549)) (node (lf 3244315) (lf 7305793435686459179020) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 119860458373131) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292335) (lf 100059182432296) (lf 12819292335) (lf 12819292335)) (node (lf 15101304993) (lf 954875284074168384) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 1044936278552674324) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 136347495235608) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 13691617332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355080093924) (lf 9150566961834990714964) (lf 136355080093924) (lf 136355080093924)) (node (lf 9059926040) (lf 6493974574551758274586) (lf 9059926040) (lf 9059926040))))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 7453277323980437848090) (lf 286739)) (node (lf 56628540137507) (lf 123151745187864) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101532530700077023300) (lf 125356809224250) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407411994799) (lf 1103463281961631756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552835717) (lf 15704612904) (lf 891813892295540772) (lf 112711552835717)) (node (lf 11879702695) (lf 136355146301464) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1116998268757737524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248821441) (lf 7010429357724455305228) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122323) (lf 1035927979182309430) (lf 1044943977549987910) (lf 46732801122323)) (node (lf 136352328261814) (lf 13690798108) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 9150566945342316298294) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 1116992771199516712) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 1117021363334217792) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 7231817313704694988822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 11542953995) (lf 8560027928508030550048) (lf 1335443)) (node (lf 2751782949) (lf 112162668757016) (lf 2751782949) (lf 2751782949)) (node (lf 8634058123378647646346) (lf 15704883272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 1103509462121775126) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 123156846174304) (lf 891813892429758502) (lf 1695889)) (node (lf 106114751766673) (lf 11543314460) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1008922871206674484) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7305604284502109274124) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 128655343837242) (lf 8560181070686570725444) (lf 30238650343447)) (node (lf 105015911211163) (lf 1035944469373550620) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 125356808405050) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 8781370836397368541204) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 136355146457208) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570617411) (lf 116553870278696) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 128657490919496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 7674593214670058078230) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 116553869918219) (lf 909828290536620064) (lf 11074183301)) (node (lf 129205167022243) (lf 116553870278680) (lf 129205167022243) (lf 129205167022243)) (node (lf 990906280989720716) (lf 136354744074360) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147495) (lf 1103509463195516966) (lf 8121147495) (lf 8121147495))) (node (node (lf 270353) (lf 13690634251) (lf 8781587019075087368230) (lf 270353)) (node (lf 12282388627) (lf 15301247004) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 136354743648308) (lf 1728663) (lf 1728663)) (node (lf 3195157) (lf 6494001588452941152268) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 116557292929096) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935570990) (lf 11543150632) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 193520556818464) (lf 1053965470590042170) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 8560054943508725055508) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 11543052312) (lf 2617548835) (lf 2617548835)) (node (lf 1459212463588810756) (lf 128657088217128) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1908841) (lf 125359359623264) (lf 1908841) (lf 1908841)) (node (lf 3506553) (lf 7674728322658879438870) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1138699) (lf 100064618266664) (lf 8560289137286418513952) (lf 1138699)) (node (lf 792728653582860428) (lf 1035944469373550616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 112162668757044) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 1103509465208782916) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 7453376415266868084784) (lf 1812127763)) (node (lf 101717107957927) (lf 112162668757020) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 981884780365283382) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 5682272796012252938260) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 15705145355) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 13690634280) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821409) (lf 1117004870659801152) (lf 17248821409) (lf 17248821409)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))) (node (node (lf 10773132748219717271556) (lf 105564659515416) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151028807) (lf 15302230068) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644907238) (lf 1117018066141511764) (lf 16644907238) (lf 16644907238)) (node (lf 9328459800) (lf 7674566195271317061658) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1106053) (lf 119852807421963) (lf 999900282681540634) (lf 1106053)) (node (lf 10847144912193109426215) (lf 136347495333912) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12175256455500754599946) (lf 105564659580992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 1103509461450686476) (lf 16040911023) (lf 16040911023))) (node (node (lf 385041) (lf 100067101294603) (lf 7674728330355460833316) (lf 385041)) (node (lf 12819226795) (lf 4832165916) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734800) (lf 123151745351732) (lf 123159329734800) (lf 123159329734800)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509573) (lf 864793387331960843) (lf 1044949475108126800) (lf 46731190509573)) (node (lf 16644571321) (lf 15301410844) (lf 16644571321) (lf 16644571321)) (node (lf 15101305045) (lf 1117018064128245814) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 6051252713483388846100) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 954865381221548072) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004484) (lf 126457528238152) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440987) (lf 828750302432985110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 9328558108) (lf 7305658338692754096160) (lf 1089541)) (node (lf 7046766629) (lf 125356808290328) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 136353133461624) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 1103509462792863776) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 15704883339) (lf 1044936279760633894) (lf 1302663)) (node (lf 864788446912544912) (lf 123156845821980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 1117009263874179124) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765))) (node (node (lf 1252030385236402194) (lf 112163071459339) (lf 8191291226307494019142) (lf 1252030385236402194)) (node (lf 855787295844155546) (lf 125358956036124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 1008918479200059450) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 7305649324896429572116) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 100059182235672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 126450682888232) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 128657893621832) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309935) (lf 7305703369191469744150) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 123154362794012) (lf 1071957877122252832) (lf 1237127)) (node (lf 8633913990596238000266) (lf 126450682888216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 864791188308672564) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 1103489672657010736) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436088337) (lf 116557561364532) (lf 1044936280029069354) (lf 5436088337)) (node (lf 29140480991253) (lf 837769590141796380) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967005383) (lf 837769591081353270) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 8560036924712169029644) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 15301926984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575607) (lf 13691617320) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 112163071524928) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 7453277320681902964756) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 105557411561496) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 125359358738472) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 126459139686502) (lf 66527500755017) (lf 66527500755017)) (node (lf 3416479) (lf 8191246163922941165590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614411) (lf 105562444922920) (lf 7674593222366639472676) (lf 614411)) (node (lf 1433647) (lf 125358956036120) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 125356808290356) (lf 16040714439) (lf 16040714439)) (node (lf 17248936127) (lf 1103509466014089296) (lf 17248936127) (lf 17248936127))) (node (node (lf 10403094675) (lf 100064886849590) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 101717107859607) (lf 125356808290332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 128655074852918) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 828744804740546580) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305586188) (lf 981901276328181844) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 15301247016) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 8486457142587358347328) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211))) (node (node (lf 94569074278532) (lf 119858310889496) (lf 94569074278532) (lf 94569074278532)) (node (lf 1468229558850879559) (lf 837769597792239670) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 131407411765419) (lf 8486511200076538052698) (lf 131407411765419) (lf 131407411765419)) (node (lf 9328558104) (lf 6272640667264605274138) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 1597573) (lf 123154631229464) (lf 7453376403172240179226) (lf 1597573)) (node (lf 127005875298467) (lf 954863182198259736) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 125357211877440) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449944145) (lf 134702523645972) (lf 7449944145) (lf 7449944145))) (node (node (lf 385055) (lf 105564659515403) (lf 828755801064947750) (lf 385055)) (node (lf 16040583343) (lf 123151745089564) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 136347495497780) (lf 1745107) (lf 1745107)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 10000416900) (lf 112162668757003) (lf 7674728344649111994430) (lf 10000416900)) (node (lf 1414164371814629402) (lf 123158993305628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 8265006138411358617658) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 828750302298767380) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 15705341963) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 1035930175722176552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 1008922871206674504) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 8560009908611962896406) (lf 3211615) (lf 3211615)))) (node (node (node (lf 565253) (lf 102258473926667) (lf 828759099197227040) (lf 565253)) (node (lf 10994520702000933650442) (lf 105557948629016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301381) (lf 1117009267364134996) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1103496268921569316) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 100064886702132) (lf 7305793449980110340134) (lf 1695903)) (node (lf 3691421747) (lf 100059182432284) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 128657490919476) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293453) (lf 828750301761896460) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 1008911878707740736) (lf 8560226109981379395658) (lf 819742003734659206)) (node (lf 12685107373) (lf 125359358738460) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 8265096210403906191418) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 6494001592850987663380) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454609) (lf 13690437656) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 123158993305640) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 136354743648328) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 891813891356016662) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2751668241) (lf 15704612892) (lf 7674728328156437577760) (lf 2751668241)) (node (lf 103915460059301) (lf 123158993305624) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 981884780365135924) (lf 7449731147) (lf 7449731147)) (node (lf 17249018089) (lf 1103509463866605616) (lf 17249018089) (lf 17249018089))) (node (node (lf 14026940557) (lf 15301246987) (lf 891813893100847152) (lf 14026940557)) (node (lf 169328347742228) (lf 954863182198259740) (lf 169328347742228) (lf 169328347742228)) (node (lf 122059885166742) (lf 1026922981836144694) (lf 122059885166742) (lf 122059885166742)) (node (lf 3490073) (lf 891813890684928012) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 15704612936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911309471) (lf 15302230056) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321377) (lf 125357211058240) (lf 15101321377) (lf 15101321377)) (node (lf 3227973) (lf 891813891221798932) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 119852807553048) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 100067101294644) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032745) (lf 1117019165116268646) (lf 8121032745) (lf 8121032745)) (node (lf 100064618266635) (lf 8560226081394077073430) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1663115) (lf 13691346984) (lf 7453250307880231714852) (lf 1663115)) (node (lf 7449485359) (lf 125359358738456) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 105557948629044) (lf 5436465225) (lf 5436465225)) (node (lf 17181819070) (lf 5534689831825006821388) (lf 17181819070) (lf 17181819070))) (node (node (lf 12013723795) (lf 981884780365135883) (lf 891820490707484740) (lf 12013723795)) (node (lf 105015642742935) (lf 112163071459356) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 128656552149046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178789) (lf 8191029990041315360788) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 1035944469373550603) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 864791188308672552) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1053962172457762880) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 8191264177221939052564) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 136350985551896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 981884785868357686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857655943338) (lf 1117018066544164954) (lf 130857655943338) (lf 130857655943338)) (node (lf 102258473893899) (lf 7674593216869081333786) (lf 102258473893899) (lf 102258473893899)))))))
set_option maxRecDepth 524288 in
private def p40757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a495ec00707e110c603f8430a577016414780c2a573102424352b1830a01cc95852b7815e4ad606082b4a5670b9438652b181de4abe1729214a55b029436387c30ed24892955c039010d4aa605782b88e2f1abc38b529381a2116c94952a788a60eb4952c40507e54a8e06884610b4a4a4a94fd29f01494a8620283f6a53f1b1c94ec6af00d51b3636680a4a53713142745299828a04ca94bc2e104454a563578780a52708e42038698a5231a741fb528f8d860292100c20104294a3633183108f7f1f5c3df8638a51715b424a5289845e00f403352878d5e1c82942c145019e08c413d870ca50700fc2058068a3b302f405b91d8a50305e405580bd06a247ae1b682b88e1b48843d1870d0426003c00291eaa4431acc36d9220a427484c10b527f828a04d23a4c7b50e9147d605291f5037549f690e86e6a3f3005405291f90d291c6e3d1871aa40701f4901527b81821252938c18500e649c23afc7c30ebd49e60ec8270a4ef03d49235275873e0c5a3b7c74d0edd49ce1bf82b8a4e30d340a9874b0f461baa34fc69f014949be025826124db07640fb46c58d8a02928fdc31b014a47ec0a9526ba4b60dda934c37f0611482e0eb920a8107031c041806924cf1abc35d423f863608fa928c05924a1499603a823e8e7b1f5c39e525581ba4952931c663062d498607082b8a4bf1e143a686c0a4bb0a3c15c523180f203741339230a4b71f243a95259a4ae285465a811315a5495e92b8111022a2cc292bca710232272a92ac2670569494e14782228e231eec38851d589364752352c6a50f1d494614791d8a49f125c2a747958fae1e528e3c2a906e11cee8e3873a8f931f2c3e446cb8d9602923c4c7d70f11461e16082da8e271c4c8c382aa8d530dc4354873aa49b0b0416c521181b64842925c2c10cb30c7c39d87d90f8a1962924c46d0185477605580b123b9491e02b819d05ea04fa38ac0a523f21c52922c7d30e25490e0e985a904311c263e18708a4831bec357c7c30d5d48ce1189232a47f05140da523da3820c7a91dc7d90e7548e6071856d039148de16c9235a3961962919c03b00cd1ae63ea86b8a463012c04852198faa1c52909d2190e111c160bd8169014a021434fc6c30fa61ada34ec76f014a1a7c36646938e0a1c34349869d0d561db4909522f8d8e029234cc0a50d861b1c34986990d561da4909d21300d548b605283f30d8e48ae3e18768a4531c343d1876ca44f074c10a52258b52488e1d683f8a443019c00181308e3f020c15586b90faa1c7a90fc07f08ce030a90dd21b0149485e90b80a4a43b1f0c36b521b8dae48663e186c6a42f1b248bd8130a42b029436386990dae04da392c69d0e49484e00383f2a42301e48ee46d38fa61b4a907c03d019e0514906c06723bf02948ef86aaa4170a6c02c82f304451ba63da86e8a3cf479c3825209830604c2903c29b060948163e987048dcb1f54372520383b209623b2c7d30ec9480605286c723ff1a643b483f0a3fb02948fdc6e523f31f5436251f78dee06da8fad1df0ded058603d8160a3e703bc8f8c0a50d8e47be34c86d7026547b607a813e8db31b643da870aa3d704c403391e98da6479e3e986aa8d9f1f54367517180fe45c28f2c69d0e19080638680a50d3a1b2a0fcc1f9003a08028f1c1d30425478615580a50e3a477e3e986c2a3bb012404851db80b20a6c8ecc1d704451ee626281248d471a8c3dc51a1803e00cc0fb416580f6059239cc4830bba4682353c6a70e7147068e0873aa3af07840f18646a3ab12d43c7865b0d4b1a943e751d38356153a8e8c64f0bae195a8e7c14f02e1473628f84830a9946ce8d9873aa3971f1c394c7d70e511a863e486a10ea60dc23a7d17300691aa6354874ea39306c41b951c78d521d3c1b951c58e9e1cce3ec8732a38706bc1b9472b8e560dcc3508752a3831f6439351bf857e083417451bd8de21e2e3e5878a8f271e4c3ec86eca377040c32346df8d4a1b7a8dcc7990f5a1d028dbc7d90f2546d63c991b38fb21f128d8c335066e0b4412951af8de246b63e5872aa357079c14c8252a3530a5c12851a7852a094a8d2c51b07ae111a8d1c5150842111a8d0c657233f153424bc7c90f961ea2246c48d015e125a8cec6870cc9466e00d803107c1466619a833900fa076414b8252a32f076412f8250a32b0d5419a519389ba135c08351918cd219c428b81c50386064c1cd518f81f2047a2b4c3bb0ad1463603f846f077610c28c5c0f5023d375e6ed85d11bad462608f802f03f9461e3e9871ca30b0cfc19c47458fa61d128c1c68b23030d04339517f815e02fc0e1517d8ed645ee3da86d8a2f30ffc8bbc5b30c8d45d605a80bb006945ce0ed81dd0c8d45c62388430a2df198c274516d88f2030a8b5c51908951e763e9879ca2d3146422741cb815202dc0e341c5839602ac0e24d2598460cfc69251678ac645962358494a2c70ae405e81c6a2c303848afc391057115c624387650fa61df22b4c07f08de10a22b0c5710ad219ca2abc5610aae19ca8aec1950382070c34785590ce5455e03f83b522ad456e234915980b60ecc1ff51578866119c214515583be09428a9c63d22a31464339514f8b8645128a6c10502bd452e2f1865ca293194432d44a58946129401a5147858a0d1c18e514583be0a54115423b841a08ea8a1c4831ba9) (q (ReplayFast.packedGroup 6 0x10406493cf0f824f4636986b6a79f05b404253cd84fa0dbc1a653cb8c9607f29e4c03f01a208e4205806aa78f160c2fd53c584fa0dbc365874b06994f0e065804525254f0601f840307e64efe9688068a77b0a4c2368618a77703f4978453b8a764ee62538506a76f065c07e815c8a0314048a653b5893e45ca9d9c4cf0a0d4ec60c482e502614ebe25385110a5a141a9d6c18f02b94eae0668045010d4ea60ae8161020a141a9d3c191274b0e140e453a3a73248440248269038a04a43268560a743039415a539f807a01aa97ac58b25e94e762de8646a7371634323539981c2012404981290a3619349c843bd877e0ef432353978ede0fc28fdc075050647ea121c07505060c6c121539585220dfc9c3539387720f829c8c397071e19ca9c7c46907fd4e3624d84f2a71713141f246bd8dd21af40425389a5621b529bcc0e126f1479e0e7928923ce084a9c3c0e505714e16355938388ae1dd29c0c057033a030a9bfc29125bd4df61c58672a6f71a2429a8680a6f306441c881c0a6ef47141b8537582d602128fbc6d323ed4dce2be8596a6e30a4c15a471580ae1c5295cd2b900d14dbe1c2936d852249829b5c285245d4da6060848ea6cf13ac0ab53658d1619fa9b1c51b0ce54d861bf829105714d7e30081dd0afa07f29aec29103424b5a8b6c1a122d900560db86fd00294d6e2c18600a6b30e9c1f8535780a60f8297bc19d00ae4bda9aac1b7010a1ae437c535385f6191a8b6c29f22d94d462be8600a69f1b4435d5241a48206da9a6c2c106394d2e1b69320a69300cc0fe5347a2e607f29a2c0db03814d0e234848ea683198c2f8533f84d619ca1c1c383062d4cf6331859f0bdd4cee1c18672a6174c2c355533985c20c3a99bc3b307c14cd601983e2a6671dd436686ab0ede4af403553318c9219ca997c77523ed4cb62ad8494a4fb04cc93e8154a65700940fb46bf8e361afc3d9532986320daa993c47722b14c9634486730c920c42991c36b053e19f2990c2e106194c7e1d383f2a63b0e04186531b830603bc099531988ee030a98bc77d090d4c568bd8132a62716541f253118da64822987c0fb0c8d4c3618c836d06d54c2e36987baa6130ecc1f253078e360902389c07503a21c4a982c18301de05ac04291ef0d754c0e07181c2a6031d5c1b943b987720edc32352ff830e1dd297ec06723d24822971c6890a6a19f296cc6ab0da604ca38fc0cb00861c7a967c0e3091d4b2e0e781f0a5731ab4958c6b901094aae385917b026d4a960a29208a547198c2f75299a4520fca94bc0ef026d1b1e02c86c68e2709e4389471f80e21c7a949c071252d492e328924a8e0b0324382517980b645e2947c07725254a1613d92a2a41f116c967518982fa483a11fc075047d458e06992b88fb301dc96547d788ca14aa3eac28725611f4e22e9222810701c404147cb809e46223e1c0e122c51f060be92e28f7b016c96c47bb82fa4a623dbc17d25091ed622a92a48f6701c495547ad809e07da0a9c07302a5021e0388086848301d4120415580e605520abc07302ad104e03b8412882b01dc20a408580e20212044c0710111105e03b84168e6f1f2c39b46ef8fae1bba34bc7c30d2d1c0e3e187028da31f0c36847758fa64a3a348c7d30d211d663e987748eaf1d643ab47438eb21d0a398c7590e611bd63ac86f48dc31d6437047ab8f5a1eaa3ccc7ad0f311e3e3d6878e8ee71eb43b946f38f5a1bca3d8c7bb0f651dc63dd87708d371f6434d47a58fb21ec23a6c74d0f491e163a687848ec71d343b147a38f461eda3d0c7b50f411bf63da86fc8d2b1f5434a475d8faa1d72380c7d50e0118e63e086388d371ef431c40158d36005234bc69700291a5634a80148d231a4400a52fb86360614141834ca41303bc904525380b2494a8d5c07d2355469e03e91a6a35301f48d4519d8c9246728c7c04f231d465e03e9196a2cf038c8b3442980fe10a22ccc64b0b31453e02c914e84470164111442b80fe10aa217c07f085d08ae02c822a844f0164113422580b20892114c0590451096603e825884a301f4128425380fa094a12ac07d04a9455603e915484af01f412b43ff80b60ffa09fc057027d024e03c8092812301e404845978c96165a2cec64b0b39166e325859a8993193426446658c9219928a6c07b2299057e03d815e82bb01ec0ae416380f6058a8a2c05922894be63448672a5ef0a7c92447138e2609028f6c05723d94bd62c48034a5e71104248523381a248ca63dd25718f54bc602b8191027d4bbe13e80d506de0aaa976c1950abe070a975c4c302514ba619f8336a5cf038c24852e5a4421d2e3d1874a874319a4338839a87330e8433583988ef71d343bd46e38fa61b8a971c0eb028204c2970c27325bf037415c52dd80f6066c96b47158322030a364c1d703f9029605286c90f6a1e8429242438e2a090a96dc6c901494b66072846901854b5e07292d588d6030a94bc69f010d1b5e14982b88d8f029436387c30dae4a5c09852d380ea48523b4c0a50d8e1f0c3b492a0a5a31d9435552cf80ee1a7495352cd8dca1d9a965c3ad082d484e90980a4a3c70a048f152c981ca4b12963c7670eef1f543bb52c580fa0a34061442d80fe10b2361c0a50d861f4c355806b000a0802961c0e103854a462d49290a583029436186c70fa61f0c3558769257f) (ReplayFast.packedGroup 6 0x1132a6bc2db29ab1cc43e8865aa9a74d4448954d18682533e03c801900fa00ac0fe8272a98701e403e8270a93b0afc08882da9e130d04a5e4eef857e0b6a75dcf1702d23a12487c6510c9e243a4bcc07f00f614c4285490780fa3c24483816902d63c6a483cf0900f201f474481671d7524062ef865691fb045416d88f1a98a533246bc11529991fee27187fa90ff01fc03d851329851fee0148019023e204c4bc88f10ff620ec45f88fd05820b6c39786f30f1e235c25a80b30056088c03f807b0932126c48093af27ca21fc48348d7907602c4053807f034a070c0b8814f275e2402409ceef11ae1fdc08c881291af044c08888d69ddf1fac41b811510a125e677780290032047c059802b0446527405880a710a225e427281c292f3220c40994cb035613944bc4eef9dde210441b82c505b61cbc3c784b5093652ac42a54cb9e323bc417282311e420dfc78e4eef9dde532c43954cd893612d2a65c80100ca2472777c0290032047c059802b0446029ca4e80b100f201eca5594cb09ca070c77794cd029e051478154cd910a01944a94eef9dde39fc0b48ef0a9970b1403d87f710320b6c0a787271dde3c1c91d82e5063d21fe0d58f190cc63cb4119887ea99312d4a63c2db298b1cc43c854c389421432a60c019005607daa5fd351135d52f603c807d04e552ee01c8066a9731a2c34054b7857209baa5ac5b10c8d52ce9e582729e1301e403e807b1d563f940b68f08a96309c4a57c0b3014e0ae29edc45b27b552b62bd864692e3006401581fc92d701fc03e897126a225aaa55c07f00f65252a51c651294552a639e8734a94f194416294a2a94b01e403d8fe91d5a05b478654a385d6196c353c6a70fa1528624a844aa93f129c286549d805202c409f549b8d4a12d2a4cc11911893ace0b681671d65525e33883a2a92b129c29e850ea9270a540ef8224a9234a0ca47d1e9026152361479488a91707940f38646a913075c112548788b60eb41fc92c7082d52160e78690a44b117c91254838b520fdaa40c42b086214544bf547f80ee11743ba547d847242daa3dc287031a48ba0f7c22f039e07baa3cc199065e0572a3bc0e128eb064c0615473a2ae1424260856509d151c6070946f832a030aa36c469092151ae146825b28d307641285467a09a437c87c946583260a441c2836aa8c70e441c090e6a8c33b8c0208f66a8bf126c27a545da892030c03d8338a8b70c540c9945aa77f4efc1f8545b89ca0722a2cc4770cf9515e07180db1d2d515622a840527af4f5c1fb545389a20efc33e85bd07fd4c861c09320a8a313c420b544f809e0492a26c5c30455054e0c180ef02a5512e069845323e1512603e82970185511e8ab8e94a88b040c19694438a7a0592a20c0eb01de3a02a1fc559038d50f60818164a8771a5435654398ea20dca38bc71724c950de0e99264a86b014ca19c59503f950c60298034a85f1a2433e542d8b0a191aa15c2af06820234138542984f2074412043e988de0fa290dc17d243604d2a13c199065e0a5c1b542bb89c20f82159c2bb015a0acaa12d1ad0ea5508e1a982cb066504a607b815c824704a400d8122a8431bbc3d3541f8532465a1f4c3bb07fd0f7e1ef801f07d15076026843b28370ed41f0541789421322a0ac3d70991500632085990b2e014c1db83e093530f5c2cd49a58e7e46b48c3499b849a46124c9c78b0e7d262e2be85fa928b1454210850691c7160401a48b380e601dc9f8849b0f2e1e2c25a485b91c61a2c4a28689132622cc3a086f310b525b6a0c82da921b16042bf803491672434459853d131522ce471890d0cea199c0398075282a22cc4cd89a50afa191c2fe82bd049a5002486c96d0f8e24324b6c8e30d12264c34589450dde216a495c41f006924364b6898b282a238c34389a90cd6199c8a4890d282e191ca0d892b06c21a1419985f51349506e039807506465066318865aa82f01cc03a82bd05965002a0ac8e30d12264c345894500e601dc24c84f90f361bd442dd3f510b525b64d284a711c619a4283842112d94fee250850692ff129c28448e392da25fc3cd874311c6264c28c88b313364feca09c64b0ce54fee0398075067e4feaa08c33f0ce5502e92d8372a80f0a7c30c497f91c6264ca03897f1316502c4b6540f823205d2a06c29f0d01502e47189930a6222cc4cd89a50c961084339850b067e4ea40cc868092ff238c4c9807300ee4fc4270897ea80f01cc03b85110a2e502a471c07300ee501c47187410f325032471c85b280e01cc03b88e3128a4fd437691b7281b25b428a851b2817262c9f8897ea7ff0d141b948e3a80e01cc03b93ff0d02147c47186ed236e13dc4c5851512d9238e039807102ea238c08c897f0a3625b2a03c99b280e24ac42d807300ea192c459918311c6251416093f50646502691d86eca80f266c3258673067e22caa02c24d0bf9500e3cc84f6a8030c8c49553ff80e601d41a2832106aa24aa9fec24d06654fee49588e327f30b0419153f783b2094a9fac07300e24fce0d78172a7e3126c27c53ef8eda48ac8f2922f001608529f6c07708be1dd29f5c07901b6030a9f4c2d527cf006c0fb53e58a2a14329f1c04d01254f862168431076a45a29efc04f03f94f7635c8766a7b70eb420393d987e64f5e968806aa5ab065407192d4a7ab1f4c8be8136a7a7))) (q (ReplayFast.packedGroup 6 0x200c3fc899109c602dc05481c92a8a008c00b8125016e02a40e48881129e232ca968878aa8f004c00293d8aa5b0454a96554580b6015c20684051fb205148345543879a1d743564803900626463fc953b1011200e40186632a1a2642a9fc0571ded264627187f9100654fc4c88663004e005c1f2954312ad04b6097812d23f1550e02d9541880a102487f4991932254e4443553f9006198c02c80570046005c7d48143024a3d02a9ec6ab0eca0fc29eed3dd0109200e40194cb861625da401c68d0ff2532c332840500b6016402b840d00ca432c4018fd8a99723d4a65805900ae008c00b84e3129e232c09281152a7a3bcaa65c05900ae008c00b84e312ee253c43c88cb024a0454a9e8f490472051479f8391299554f643c820d12b6545c4ab553b8906206aa9cc48310f154de94486ab04221dd2a21c2a906ed26462f29443090626429e0c3a7278154d602d805920ea08d4852507780b241dc11a90a6a8871794a214991920608344c84ef7aa6a05140a38ef6aa6b3c7c0a18f96a5574aac10c55318046005c092552f82863f02a93c0b70152070aa8ec143028a3caa88cc72905b522064aa8809036224ca43ac0eb23e121be0a281471df91ea68d687a88ff3446433187f910f2543c271886b0fda016c01180171102049408a8f77080e3e12401c30b10de1fb43318023002e05140a182e509c6049479683811ed91fe688c866310060c2c05d80a90ff2125400b80252a3a07f4a8b805900ae019447a895b041a43347d78239028a429c1c895268ff3016400b802510121fe4a87951d03fa54cca8b90cd041a2082401c8752a5e200ca98881b035e1f9aa99c05b00b2101c11990c6aa6306c40328954900724cc0328802aa5f02dc05481c901761254a934875816e02a40e4805b0fda221c43c88750362543c833840720d940c605c80a90571234e119823920611ff619e839e8feb1fd492687fc906720cc469552d80b23cb41198f18aa573d6c1198f3eaa5353148c3552780b240e4119906caa3b0164a8e82372a4b08cc83b551d80b24334117909aaa17016c02b8fbf028a413288cc0bb0152016402b84952232542ca8e551f80b2428c11a9072aa0b08c41179080a88723d4106895aa23302ec054805900ae125488a8fc12166547488c90fb05ca1fe4437806511e9446602c90b300b6442c02b8fc1016e008c33d9119051216a42319443202a01cc0c1951f070a438406882312a0a548e100952180260fe2a8fc0571f82060c039951920a2033c8f9551d80b242cc05c80b70152072415c951921c2546e11887ecaa33015c7e0814520a1545e02d80592a2b15ec2e4551380b608c486f5511802e00940fe550f817602a424a550d80b2015ca85c357060d52ce33794b2a57f1ac43b58405257d54262fb85f90b894f360bf93ccaa0f47a409a550584f64fbaa81c27b04011a4e3498214aa03190432281e8a9ff096412982cb29fb0cfc19a54fb839e53e61448214a53b121c94e8780a9ef1d7c3bc5175a2ea0ffaa7ac47707fd53ce2c18602a9e316eca445047a08e08c481d54ef887653b61da8428a9d703b40b58154a9d309fc065922ea8870d54a2154e7a3ae088aa72c4f102ad4a5e0c19296a9c7062c36554e189520f0c32354d985020862a6ac189026d14ee28a84190a7549f60c180ef02ce050493e54d387ba013c2cd54bfa8161972a55c1bf091615caa50c4730be60f0c2155423867a508aa0fd41f2942271c08a8b2ca943044408c8a6ca83f284456781131961234e3f3880f02321fd2419c8d31066045442648d382260444469541b80b2089401580c2a6bf1e4c0b9535b867a19ca998c64f0cad447624f86469e131a3c8c049af8c5e18c4a6449a786ae52e24cec4a70a0e0fa426f495f83265122489c57d26a2507c2fd490f88421132485c5990b2e014ca0d48e58afa091c2fe488980fe01f49ad423b90fe0d0411d807f00f2006403e827326be223a11dc23b121601fc03e94d2847701fc03e823b11124d444d3423b8ff621fc11d80b30056088c1a080b500fe01e4016807d041a22249a8827312ee16541ff895f117f42b420190ae91131fec11d87118bd625da11dcf0912a621fc1a0807f00f201f444485e926a209c413982a103d626bc48786570f8e1f343948711249a22fc472823b10d9222603f807d1112244c4d3807f00fa4d444ce49139e1202cc01582230ff602d403f807d2662244c30c93511215244e059802b04464cc488e807f00fa18142ff8912a663083485b4f0980fe01f478485df111322249a8888e9e131fec2e78977134701fc03e94bf134525de346866492a725dc03f801900fa00ac4a981fc92ef3c2443f4953a6a224ba44ec51f0aa121fe44e895309ca21fc45d495390fe22ec27188310ff602d405880a700520064a5581c3024252940a7898712ee20644a981ab022612542418f2892f31a3499848b78056088a453c0b5014e01fc03c94a0914701fc03e935100f200b400c94d88c7318e43c784b2913353548c3487f913221fc45382c50ca2228a457cf1f1e1a05a474648ab8a2225e2451c07f00fa196c3e388a311561efc2ba8601116d22ae03f807b0932126c9f288aa90ff1fec43f88ab1062053c27088310fe602c4053807b115e070c0d58fe8a9bf1f1ca6ec729230d1fee3fd8312a9b70d149bd54d987ca) (q (ReplayFast.packedGroup 6 0x1dc063814510d64d3c78a8f6d064e4ea202ed5670cc61eb415b8f3701e2083c0c5851908c23e0c02c95571de23bcc220843b1e8a3d647be8077075a0172779c0591d2e3a1c74584330ada3a547418077028a5582778cf8308c21464107818b0cc6555c77884330ada031c01c80710316118402c85f10bde16542cf8ef31e6201940a28f1920be3c5a798c0592ac23cc411a87ec9de7016479f8f1d1eae3ccc0a287d325a24a22778d2931eb1083e28c84611f0602e402b8efd088215b42b58e7f1de219cc0c0820f07163bd2107c057018e00e402c8f751de503c679b87ad056e1184ab38f8300b2015c2038f3b0cc6543c77e8f45031645bc74b844508763df41d695571eb201dc02ec27b046203442039561245e017491580f107f2003c1079214a2df3e0ca8792931eb245bcaabd03126fb0e4c9be516f898245ba949c0c7007201647a28f7584f64a4a79dc0bb0152555a79bc405056f559c3d6805b056e3cec7bb848300b610347bd95710cc6015c77d818b08ae034c02c8f431eea55b491787090be2165479b822f039e46241098f2505c20b9418883811ed155d601c92929eeb13ac02d957100ae3bec0c5845701a63dd40525573839e084a7bac0a900b6005c03880771d263dd421d8092aae3016402d8f4304f60a1c7aa8f692adf0dfc818556d8176016c03880771d2653bc7ba556980b6015c32084de856f1eb4a878f3b0aca016c7c1856b0ce615b402b8efb1e4a0514406805b00ae3bec0c580591e86147c05b843308823dd4749807708ba21ac78793a900b6033c02b8efb00b23d0c05c80a906320cf419f8327056e3da47aa82e5278921ae0a280cf10d504b6096840eaacf559cab49530aacf559c01380172ad20f8421987ad017602a47b084950ada54fc9d78991102a3c362788f0caad355a4ab3556b8ada543aab4c0bb0152138424a5567aace3cec7b15567880a016c79d8f5eaacb191426f46a58d4a12ca435c0ef10d5558e32b91cb05b55586068823104f6557e3ba91f10d56000c033555d9ce21024735555b83a60802aa9c281244d479e11791e6aa3b4a6c068805b00b241d4769803d0f66499c033529b854208c4a9a519f83124aca890c51907c143b619f815ca0bf09ec0e79293010e0fbc35d870904290e2e1c593869fd7182c33f4f83804e005c326864b07c93dfe05c80a905693de6828840520993dce82e840520bd3d1e898856d20c13cee26295309e731384a984f2ba2424e5487647ad8f5a3bfe0118017023d1fd63e387291ddd1eb63fa87ad1dfd1fd63fa805b0a6a3de2448c55b2a1d1fd605d80a9080a101c3fa8f85265a3e1a3fac7ad0fea543c4484f138462221a448c403080a22447b84eff9036019444348919122544479c489180b23d1411788868feb100c20287f490d705a47f547f580b2015c013801709c21fd47c18f471dfe3dcc2b682bb26263caca8e84331e76033c94487db275e3dfc01e81cf0d5a26441d68f1301de1a523fac4e100b2015c296855b1dfa3d147b893130abe3ce44c88f291e22033c43780ef26164a223d6c5490f591dce3b5922b22f648bc00481328b571fb48a588228b4f15ec2cc412d8ee61f3a079c5f10bde15ec2cd40f184f61b1436595030d2a47942d585a701e203cc109869b025a1f1432b88228f5b120c3f0805900ae224494d87ad10d6100c8cf950f21821fd47e7519f8fc24a6c84bc0bb016e02a424a81c320bd21ae05d80b70152016c43584950386419a435c0bb0152016c02c8057092a431c7ea87f5845e05143f647ad91221f84aa984e90986193424180bb0152016c02c8057004a1fd4201886b0f5a0c4c18b82e1068219cc1c98395092a431c7ea90670f6e43c2435c0bb0152016c24a90988feb22443f0929b090602ec054909711221f84aa984e90c9a467c241802527be16442a683130f4e447439482bd05960b743fa806510d5425e24a9096aab30a1c959519f9122120c8cf955908161f8405d80a900b64a6c24a912aaab302ec054805b092a44e28cfc483017602a42018407233e1254899519f91221f8494d4891890602ec0548891233e101caabc4951f09555639482dea33f120c05d80a900b6467a448c483017602a402d8891233f12547bb48918906100ca878f7111221f842f8489180b23d142e787e10b2a3ce41178891233e1972aa9c483017602a4aa984951ec5554e24187e1017602a402d84e9098a1254aa750ffa1fe102caa8c403221d43fe87f8407220d553e885954d8806440a989c027002e4c4aa8fd5052a3d54462ca95109fd701c401c80850d761adc357921d0eea019c10481308ff305b43fc4eaf9d5e3fac0b58ec09d5f05b40b38eaeaa971b4c098554980b6015c7cd81431e4955163ee8774aa5b127c28d9414aa1710842fd426984d20ac29a7c2e5050e486a948c69d07f147ce1c081c8a093060c8f94991816e008c0af491b8f8e1ca416c4803a9be19723fcc085269e04723f0c7f91006264433187e1123602e4054805b00b2101485795390572544a48dc663016e02a40e4881b080a542a3f0c8091322198c40180b70152016402b81c92a7e04243f08307060a0d14165891b12662204465872b230d1f8605b8803015207244c886630ff2016c02c80570fc2220447a904d20663e5c829845505ca034c09790490cf6415c14492909323) (ReplayFast.packedGroup 6 0x4b2c8158261207a4cf491346f980b6015c7cd80eb0212552402c903724661aac35687010d9e1ae4068803b023a12c437c90670e2e41741e480851eaa3b0481e926f2056521403b87e3086e419238bc05b004e005c1f08441010a3b0237cc05900b640dc118847d081210347b9906926264b2c815455d81d6157223fc05b00b2544c857426384c61f9a134c0eb2615098e37c805d028e033c05b80a900b6016402b8023002e05b40b38263218e3f54775902102fa02440ae831904d248c412e909921b64a240e782810e2d09a601180b702ba0c6402b805b1faa016486390f1105248cc11892b30d5644949229479286e436a131c05d02da051c067805b0152016402b8017081209a41318e2d1f7e3eb47518fcb0126111421d95571fa63edc414807708a648cc11886ab0d661dd439281a70555098e01180b700ba1024134815d02be05b40a3805b0152016400b80eb02fa098c72590af1da642fc23f80932aae10ec85290c500ee114c3f28f57065e3b9483a90bb04fa46223f2c05b00b2431403b847f1c96555c85290a104f2512a131c05d01d602dc011840904d2057c0b6814700b6098c76f8ee71c2a11fcaab8edb0abb4c2c919447f804e005c28a826b89820f82131c0b70046057c13186f900b60174054801701261454135847f1cca3df4aa086731066157421d84bb0a0d11fe28a847f1f06555a23fc05b2aba555a135c47f105202a400b8093016e008c0af851502ba0c64204805b0876140caae912d0ce6152c22b826b0d121f9223fc829016e008c0be815d0632051c067805b105a11fc135482d80ea01dc86c90ef065e08c495991229053016c011827b050e0a04873947921a509ae0be80eb028e033c01d805b0eea1b1490b86ab2432019c9198ee5040e3d5c93290d284d3059c0a380cf00b602a402c8057002e38c47578ffd20263e4480d809302fa111421d901f2aae01dc229900d246609ec8ef42638df2017402d80a900b2015c00b866b0cde19c4134857310521f9c0b38887081220b47578ffd2036024c048843b04c609ac80f90132aae40247fa807708a63e4477282812311221e02d8eeb1ede40823f3c05d028e1f9a416c52d132120a602e814702da1f9a134c6f900ba051c01d8f7d105a09a4040816d11223dd4241805900b6431c4148ecb04623dc413290f084d31be47be882d00ba016c1348eaf1dd6120c42b4269905a19c4337866b00ba3bfc7658483110e3b949be82689d97016c02c90c7204242640b3822f105120b602d80591ede20b47758ed309063b2c7898eda9d97016402d8ed30ce219bc05c80a926fa221c158822f04ca3b2a7bec6f900ba051c02d953b221520b602e816d016e008c0ae833f10593dd60be80cf26a9224602e805b00ae3f54751848311213dbe05b80a90046005c8768090912305b442b46f98df205f402b805b030222447eb46f9817602a437c84949edb487407587c1040e1a5a7acd267246509a605c80a904d13b9694d805b2a6a08bc84346f980ba051c77286f91eb21f9a7b4c0eb23dd1eb62b287ac8df301740a386f91ed21f9a37cc05d028e033c01d86fb0d5e1be435c8f6d010a3dba7b8c01726553dbe338866f00b602e402c8edf1da648cc1078eda9edb051c05c80b70152016c02c802302da3abc769815d24660cf419f8f6c9dcb152402e8147019e02e405b80a900b6008c0db81bb02da0db47ac8eaf02ba3da419f83271dca0dbc7b6c2b11db53da605b802300b601747ac8eaf02be14440b6805b1c2a1eb27acc167016e02a401180170126146422084371eb23da49d7815e9ed3016c71887ac9eb302a400b809102ce051c067803b016e016c02c80570046098c135833f02ba407c7fa900920363ff47c883a9251203ac7aa86ac9e8705b47a14f578152005c13080909eab01d40e986949e8703240424f3b808205ac08e4f39816e008c193815c9e6f009c00b851722413cc6339838d03813bfe00b8025267e07da3fcc04101921fe277dc5971df319042644ef389d221ae28d849f09911eb62b58672856f0b8409a420fa6fa4e1a02ec7ad0a3e016c02c820f00ba0adc7a1405d80ba00fc10787ad0a3e016c7798ef90ada3cc40c0886b1dfe3d7a435c56b0aca152402d80571dfe388477d86731e6e21ac710937d06f23d547788f6890d7016c054801701223a4c02b8efb028a55c406780b9270e0d0c7aa823110d64acc0b48f69064e3c3a79bc05b00ae3bec0a295711c42033c05c80b71e120cfc9c38f5504621edc95982e106d63da2798c05b056e3c9277cd50f1de70174204820f0f5a147c02d82b71eed3bc617287b690d70514920806680bb083c02e805b1dfe3dba24ec57b0b2d083e43584050806017424e886b041e100c02e80570ada3bc477c81451e453bc679c886a8e0b09ec382486b841e1014201805d00ae425c0a2950f1f9d127679c8f70841f1eb402e8403080a101c1078461017602a424e84951ee21eb428f82b6893b062c2a484e509c2208c407865d0f8e1e2425b849d093604cc3dcc5250e9a1b7215bc05b00ae137c25e9530841f015c0118017023e3be2078c2bb091d017600b802700ba0f8425d87ad0a3e016c02b84de80bb008c00b87b90f5a0adc23095671f06147c05b80591e6e03c428c820f031601742038f851e9210cc220856d0ad63e0474d8f2d0ce6)))) (q (q (ReplayFast.packedGroup 6 0x3d0c0338ed51dda08bc9898ecc8d9f01842038405080603c402e80b7004644cc33186cf0a2a146c0af901d24fa059c430884d0d4b197424d86a48d9f03c40308403080a101c899866300b243040be80cf00ba02a400b80931dd201c40b6885710c219743e787ab0a9a11849a79561223e55bc8754695845e422a225cf831cd909ae15080590462433483b93132181082606a91f0840f0ddc2a987ab0ea903c602e810901e254fc0308057080a55aca974205817602a497940f181e2018c3f6411d804e005c222826a81e30184203840500b6016408e80f12a9e42cc88b92892a224242078c05d023a018420180bb017202a402c80f11cc642b491990dd056a4e1c0a9c4950aca3c22078c05d0076047403380f102a65444a8f41539f0602ec05c80a9270e124424a82b5087e3c22078c061080e02ec0548027002e054c889843301e1054e0308407023a017402c90b724664394944909500ae3f14075803b00ce01dc22d83ad02a61b54ab590550f8205f47b68209245d054e02b8fc500b242dc05c80a90d2a3d54103820521ae485c12d817d03120ac482a838521f904760308407080a02ec054805b0d561d6408e90ff222e054c2b6848f0866444c22d8375875a104a08ec6ab0da61ab4030840500ba016402b811d02a61b447e090b301d64ec487d844b06ea157c134911486eb0174030840500ae3f040758f830d9e1ae401d80b7004e008c00b871f07c207bc25884c11dc23cec1ba471f816e008c21c843b1dc202140b58375839640541c4837488970174030840500ae3f04075805921661ab4355803b004e005c8888077075a52147aa909121aa4c4c2ca84c107c63d5c22546d1823a55ac0a9c15300ba015c35586d300c210148288fc10adf05f423fc0eb0265054e7c180bb0152125435886fd00ba015c2a4856b0aca156c33981531f2e3f0c0c081b702da059c74f8f6f1f19054e02e86ab0da603ac0a9905304d3062c099415384d2017208ec6ab0da60184202840300ba015c8818fbd01d604742b687bb209504760308403080a543c8814061817602a402d811d00c2054caa0847e82a7016c030811d017602a40a9910f081a11fe945910a86eb4d6c0ae415380ba015c02d80611f7e050c02c90af023a005c012956b2216034c0a986ab251250cc847415380c2017402b805b1f7e050c075811d2ad6442c06983750abe44340c584570da20d142b785671cca069405480170da61b8c09882e108fe519c18c86731e720cfc809809102a605ac76f447f80b60164857823104f655121bac06100b6017408e80571f7e050cab5910b01a601648578375221a062c22b871f21be11fc13d92332a8a1aaa38fc06100ba015c02d8fbf028603ac08e956b2216034c1ba910d0316115c36880b701524e92368c05700b63efc02c90af060e43e414382e50fbe485a1bac06100b6047402b8fbf2ad6442c2e78059215e147c3f08483132e1b441ba834505ca0c1c481437580b6437c0d290f9070a24fc1ba8703a4b61972368c05b00c20474ab5910b0906016478990ae83df02a400b809280c31f947c1805d023a1b4402d80572ad61f9c33195111dca20340a180611faa3edc7d188291f8e07bc4168ea283df015c02d805902863eb401d80a900e21c7c08892ed03de3f5c381845728f51c7e0e7827b0e3e02141b686bb0e124ce4109482d816e02a400b81c1038602442b38f08905302dc05483810381203602e811d0da2016c3f2956b0fce544477286630076015c41480d300ce1aac369880d2a363edc07593b128c6439c0e5882d0abe0b84879818b0261203602d956b0fce544433186d10076016402b8fad214a03ac02b805b00b23eb406987db1dca019c35586d310fa42ec13e81890eea114c406951d0876431243ec05700b601647d68381105a072c170855f0262062c864482d87020c42414c11d00b655ac3688059218e546c87847e78da2016c02c87e7028603ac3ed88290702072c2af882d081a431c87891372466062c96c482d8286016c02c90cb227243d489e827b01a648cc0c5938490531f9c02d80591052432c89c90f5224e09ec0698231233d20a602d8059081a54cc86390f1224a09ec068919e8fcf016c02b8fd5081a3f623f2c11d016e02a40e1805b023a55acaae80b70152159c3f1c56f1e611c5e38b8409081644e238bd12b081a44ba37cc2651ee11b461c890308d7f02dc05481c084c7102c735411d80ba016c02c8263209a40dc37c9043023a3dfc35f8267205608bc43e46bf80b638d4aab8443088a1c5a08ec05b00763b0406386bf023a1aec042411d8d7e016c76080c700ae3e6c0758059206e0424aa4803b0d5e1b4490e8067251204749d88233205612c482c906926264e5438bd05d0812419a35fc05b1d82031c02b8f9b01d6016481b81092a9202e405b80a900463abc0ae83190e2e41640c4828705ca4ec495986db045e1d2c815834d06da0ac412d86be8e2f008c05b815d0632016ca3c86bfa07a016402d903703a60a0406386bf24c91be602e805b00ae098c7cd80eb00b240dc0849549016e008c919827b0d56491436993b120b21be438b8eaf28f2057481e8319286d1c5e02e826300b64134084954900b240dc91986ab0d5a1c04902827b046200ec05480170122024c38b9069081a102c833844120b91c5e02c805b206e) (q (ReplayFast.packedGroup 6 0x520a7a3c0cd01093d0e072946c9e770654a1f4f39852251da79bc283047d3cc622d87d88faf06343eb4f2b850a490a718c1e11c611b3e02986ce882f114c20b480d83362032789c0411e853bfe1499160914714644514eeb853a5132774c0c70f653b9e19e91949cd71a2c735411d8b6a04723f3c2970fcd14060cd85009dcb17d48d54edb8d0e19fa76cc29522a93b4e216842b09420ed42644ecd8b521a4a765c07300ea4fe2760c4790532030a752d1af05b53a8e08482de9d43179426885c49d3f075c1114e6d85960c02735c3570cfd399614782289cc700bc00d81fc9c974b04000800d277d38d6017833b23ae129c0af4e3185de089a716c1d7044d38ae3ba8997801a0fc24c8c42926a1240e2be859891230514aac488781a21a4a43ec6450609215e8f48068909b0e04a2d482988e60a642fb86188d27551c349482183a6536240dc53d12fd20563448680901f101438b47ed8af617123f1c5d10bbe2eda3edc33904b646623e0cc991b42046458b47058e0236fc2ef8bb48e0317842ee8bda8da3073c14382128d9f096c2ca81fb83b207ea352c4a10a111a560cd81288b57191c1dc856b8b0e00d220bc3a9082d15762db94f48aab17dca40444383be469a1f6c59500a607ec2f8825f0cbe1eb4339843f091909ae07e9246840b162420f85fa83df0934136411d8c7619048eb80f1851e0892030c1c31e12070202ec5a929f1009e0f780f100c209ac1f6805d00ae02ec0548027002e100c202855d023a123c1028f9d07c2213443e411d817602a424a8403080a04742ae805710ae3e7208ec0b70152015c08e81c31f39047602b956b087e3e6202ec3ed04d6015c0f780f100c2017402c803b0806101420381470aba155408e84432a1e3ebc75295571e863d647dc444380ae016428a8991088610fc21a8fab1fa23a847c78fcd0f8201c422d87051f69110e28d805900ae08147d78fdf1d4a3e5421c931300e23d0c0768fdb10523e9208ec5550ad6047422182048ad702ec0548495080615740a380cf080a015c02c82051f5e10ecaab86731fb63ee403b845b04f648cc355877502fe06047e486791fb915560a380cf080e101401d8057017602a402c8027002e123c1028faf1fbe0f8c2ca855487db03c413581ef00c20174a9386710cde015c084805900761014203950f040a3f7c7d795111f4a08bc7ce886f019e4a2435586ad0d720fb4aab8fb887db481402b80591f5e073c13d821507da4f3c7528f6f1f2a01cc07694848abb015c7c18e2a8aab3e9411781cf2512112e356870103e1081602b8403080a3f3a0f7c06100b607bc2018405040a15ac2258f730abe3d1c0c586a4889715ac07880610806101420381ef040a44cc331844b00b2430402e814302fa157435290eb22621554416456b81e201842018405080e07bc10291330cc601740a1810909d216ac24f87cf09921eac3678902840b55ac05d80a9040a12522b2c51b0991081602e81430fb60184203840303de03ac07880b900b215242b5855b0aca1a540be80cf0d4a430c2ae82050da11a962a4805d02860184203840301d6118413484e10dba1394407874d10461a94292469580b2418481a9063031611843e09561208109ae270899683df03c4448866300ba07bc0a0888700b6015c135881b09d216ac25d87cf0f5638b2135c54903de033c02e80f11122198c0a0817d01d604cc90e86fb03760db418b41ef81e2224433185cf110e017402d8059004e005c0f7826b0286208c34a83e5262615ec2e687ed0cba18143e686a30c5a08c411a90268d2b138402e80f1110e22440a186631c6109ae07888910cc6221c02e956b2a22050c71a85cf078e02e43f6916104d61a5483b41ef83de050c02e41ef81e23e0c0f788910cc6173c44380b70152208c410864f0cae1f3c3d589031e6e1f8a0f7c0f11122198c2e78887078e018402e8027002e050c41188210c9e195c3e387cf0f121eac4818f3709c20aec0f7880f08664ebc40a893f893612ca481c5531035224602e81431122138c4488903110e0f1c02d8057101e139440d87e10a3e137c24c84b30f121e9c2a94891878e009c00b88231c960f94274880f127e2242725c903110e38d62708e31903616ac70ac7cf0f56154a481c90300ba050470a85ab0f9e1eac2a484e90976221c02d80571c5b153428f84de9c2b138c4cbc83300b9240e02e81411036139402e81411036009c00b882309c20f94481893f8c9e545c410490380ba050441184e1101e0f1c448c65b0f8e1e2402d80570a6a137c24c84b2910f1014030487d898219ca42bc673109b0e540e5482da6fa0c5a414c6b7075a5212406c50302bd1f9e19291968fcb1ddc209420982fa08223efc2e1284d1f0605d80b90152198c9c384950be20ad42b2871f8c963c22368c17d01d61b4490e86fb036e06ec0b6836d270e3b62102c54902fa033c05c80a9002e0814368921d22f61bec35881bb25120db404882b91cae4cfc84246d184d24ec479541ef880610142258407007603ac02d80591ee640e483681ef1d865444368902c83df07bca88902c83df016481c803b039e07bc21d955720d6411403b83ad287648ca368c1cf045e01c406392890d561b4c902948502660fb404f82148d9f0184203840500ba03ac36784c1023a1eec067803b00b21b548bd86b90d62) (ReplayFast.packedGroup 6 0x1e403f844cab8f01ec03f850cab8b0fa49c78446ab8704ec18247d989e21f62ae0d595207956fe3228302ab7b1b9435655bb8b0207cc2cc55b98a5a25faadbc49f0b5556d69268c0891430f5425184c890d301ec03e83388fe71fcc4348065114156a603f95a8866b068419a55b3862e0c02ad8d5952905545e0559516ab3715f42cc959b2b5f014c2cb4f47808a3d1aa8dc64303b6546aad6c19701fa04faad5c19902c94f9e01793e6ab530ed401a55a780121dd2ad2c29704b10f061e084288e571cac16c44ef8e7a1efc277831ea1b30a0c86c55a38536089286cc31b21b1568623a83fe90f3009ca828878ab0b56543235505ab0a5414839559f8202191aacec4cb22e5566e2be860124da1662acac2cd2b2956662678646ab0b08d4ac2559788da123aacac2cf0069564e235848eab23009c43c558f853a0892871d0b521c63f0c3db9052ab1b045432791d4ab17439411890b6ab1312ac1678646ab0f19141805585aa0a428aac1c2d5077156060288124a61f03e4987557f861a1992abec2390466428a688c4a90789337616082bf19b92e2668885d5171155ee7ea8550aaf3074c1215577827a137a63ccc7916d2083462a557182960cb4a3384f6aadf12b4215556d86c24dea9aac35526f549c61b193550665122e2458489018543660769270885b10b486c556b8c8e15ae2c2856aaacf0f44264555d8c6e13d2aaac6430b891d663ac86b6aa9f151433e5549a98a12daa72d4e50e4d430615f90c0aa8f06c41035545841a16baa9fc6871db654ee23c8680a633016c98c55358a3e4ffc340553389c6324aa97c1b113f5549e0248124aa3f0a74a73551d857e23f2a8dc59700a607daa8bc0bf091d3a862bd8ea0aa270a649b255118c0a0d1476d54f98552305a216c471085953a62548646a9cb46dc27a4d9189063642a6cc2a916b5531e30292f2a9730c348ce5485878e24fa896c2bd225946c61aa91b0a907129c323475b853a088a348c6910eb60f32a3bc4f528cf147c340546386a639b2a2dc01d00660f82a2ac64b2959341e328864f1a0d513615f865105d137a66fd849b1bd1512e0138808a87f4f3c199543b89063242a1bc47108e64bcaa19c5dd0bbe2db2a12c5dd193950863458672a8130cd419b807d279d4f5603d807d066d4f3e16882d300694e9e03b944aa3630cdc03e91b0a1b3463421690d909bd4e961aa839ca1df43bc2265385889a037c24a51b18d160d548d8833726ab0a6433f4ee586663b94323533d876a10aa99cc5dd0cb9431624c863721894cc615e82d8a65716042bd9174a18b43142645313a2e607da985c2cb06c20cd2980c2cb06c20cca979c6870cf94b66821865ca59706bc2a74c05980a52744fe52c1835605c295fc5870c8d4ace02480dd01214a761ec844ea53708c4859500d835e4032949c643066549f61658f569d4b0afc0888ea502e949ae28984a124b7014c02784c8a487192416586468d431a8432b524185960cea919c115096948c602983e4a44f045483b520f847a09ca901c02f04a547ee06d8090a3df531c25c51df86160c023d2c7a50f8946d60f583c71f5d46ae40d83270d0131963278c6491c716742cc83db11c5469e2828646a33f04544de5111a22245228ccc08102ed465e15f82d8a32b0cf44bc516f867a0b2c1a98334a2ab046483b51378096024a83bc9af20ed44c61e1858ca25b07ac16c512788ce10aa892c3610d013e467c884b6a2470b2ca165121877611bc215511fa36a4fc288ad185066606640af5111857e246a87fd4091d9543ee8c382db057e337a87cc1af035229fa87ad0430cb543ce8e5865ca08b0aa482250ef8862119c2274fb99f722c1a876c1af139543ae1a08978a1cf06bc2418552a1bf0d1c7e850dd8d0e1a024b0c02712c124ce013893292bb009c4ae50db81e6167286cc0bf027d43561468258a1a700c400f8124a1934934a6284b2a18b042416d50c3857e0b72860c11505b542fe935865aa17704548ea50a5878610c2850c3610d094266345867ca12f0f0c1da8596a11f1744998508b878e165a842c19701fa057a83bc65b1f2b1f1c39487891f2941d60f5906b878e166a832c0e30929418648d865ca0bf0d54a5c50598f921972823c47329c210c23f6c5e50fd912762f2849ca08b438481f854b21c5410eaaa87c6a03b046480e5041806a0b4c81ec4ab0c8d40de07e84dea06b12ac09d84dea05b046408a89baa057190409d8106a04304ec80fc4ab020d40760d78eef203750941bb500d86ee496c32b5009a35a1e5a7fec11323a93fd600f81fc9fbb154c24bc4970cb93f6e9fc91c124993f5e3d587570aa63f5631483769fa74c043c847f58fea45227e8d40b22913f3e1ed8fcd83ea166a7e5c18f01853f268d68eee9f8f07ac16f4fc5822a04644e24fbf804e232a7dec299240609d27dcc1ab14893ede7b18f1f0a963d927dac1191f5d211e01388469f5f12e47d6d4c505bd3eae013894e9f4b06bc0b84fa3835e154ca1081709f37077c14a82589f2f02b40558259005e05727cac4b51f2318dc16d4f8f81a64a727c1c18523f5090e0c282428aab11cc2aa4f7f81a64afa469c8d3208d3df603894e89eeb034ca2a4f7183164f527b7c0d3241d203e23e880e9edb03849d340438086021a7acc18729c9243e28a890e9eaf193488e4f5588c6))) (q (ReplayFast.packedGroup 6 0x3c82b80d7012dfe0c32b81c0b3014e006401582b103ee41c2b80c5cf23395bfe2e794cb2dfe1fec4bb5071846608e411b9070adff0d54b7956fda45658a2434c2cb10d15bee03e807b0596461275cc16b1d713c3e13881f69d5f3abc78756f980f201f419f8270adef02cc058887f06d55bd603e807b06c24902b79c07d00f65bca974c07d00f64ba2b79c33d066d4b3691d960c8fa71f4c9668f58ad47160cb5156f1894e143ab77c03300620b52b53c57b2d4d3be628d83d71df226a2b76c031095a4f94b268506a53b023419f827304ea0924072929d00695bae19f96eb049250fab75c03502b65022297c4190a5e141ab74c57d00620934169940526a24614239815b08515b9e03e807f26a13f361ee8fccadcb093419f81ef2dc709ccb70c0dd01255b7e2c081f313515b761988646858714f433e410b8586042c16d56d7adae39dab6dd2671dd15b3620284092d995b665008a1f023226dab66d6cd1ce55b5e2028e72a96718fc337802b00fa006403c8869296621fab6ac0d301a2397291ac651246a465a9a4c05326920f92b69c64b0c9217c2968d2d12c515b4621b80df08ce1242b67c24d28455b3673780532d695b2e0e796c984f60852b63c01304295b163558066ad8710ec1f356c188824f8ab5fc0cd2d7b4f74b1456bb831211fab5cc0d32be95ade0ec9630abb71944aed56b58c96193498456b39666045456a56b1a9ea137ab57c5830bf95ab64d395d31cd555163299544a74b0d54a9f90dd1db60cf434593a4abab0cc42808ee4a74b57549d256ab8b065aa630585fcad4f59142e656a58212200a34ac6950a0d5a7632385cd23ae5a72b51c60b0b895a86302862ca66b007499a569d85360be411155c194fe207c4aa864b0af65a7452f859707a60f6c4fc8a832b7647343059623006a5704b22569f8c1639aa750cea125e55a76b4e85e5093e13a2b4ec5e5150a173c2bd865d0f8e1ca43258647057a297c50790612d3a07ac4d48a6aad3b3f1416d569bab8200d2ae9c4792ba55a6630592f2ad2f151c340560b88f211c49e3433583360cd28e6c60b0b8d4236106960aa0f7473434046618cc208c4117908c8cc341ec11a90a8870719841c141b98a9606e2b4ac0d104f24b6ab49c4cf29cd5a460eb93dead1f595411a9286ad1b19342898672ad174bcc9ae8edaad1314440af56838ce209c2a7bc3a9082653dc1e651a7a34e0ce2b3bc6511201203612683370666190c081880d0c0159d6b4196752ced5a1e38386b9008503ee07b80fb0a115a16298905ead0705b4b3b4ea982da059c7545681850e085a766c4631d9959fe1c886d6aa8700fc1d495432cfb031c035553baa761862b3dc29904b159e6329820d2bfd1aa68a383470d51526634595d10d013c3e7878e929e0f3c1c7434925a9322492787cf2502d23c3a783cf0702d23c62b3bcebf02ce3ab2b3ac16b1fd159ce7968e9b02d23c525edd67117b559be0b6816b1fe12f6eb378bdaace3177c2e88bd8acdf175470448b7916e030ab2ac03d2ca959b611c806cacd700f403447238dfa1c8ab34d3e7023d599e11895f2accb475c1125663a61e047a0aac0ef02a95986a458250acbf066419793a8acbb13ac0af565ba91646a2943d2870555596632a85f0a3eb09f48fa56578b6a191ab2ac23500cd594e01c8068aca302ac05f8490a67b119c99e564b8036592ab27c2c5063d59360cd815c9d5701d40398eaa83ff164c0ff47139d163a143898e88ac9700c41f15583806600c4ac156498ec61b025a0cb41139206c458456478af617942cc564583be0a541115643a7de0fccb20c00d00260802b1fc42127c958f628885310a1158ee14e8228ac73144c40d41ff80a607fab1bc58507f61722b1ac67d0a7a58ce23884288f3f14940aa86e50f3d04b60968656ac63014cad451b9a37213d2443c27b110d4e460e181c10a324e42b17d1d7044d58b62dd9158ac57062c23f562988b60eb41f8562781da05ec0aa425584aa09440f385fa87130e241be8672ac4b062c09b4ef5828e051477a56238afa17f2b08d6110ea11a9628986a4ac43519c2a7561f868a519ab0ec0d100d5586e2c19404ac3346bc0b8561781b20ddab0ac463039e4a62b09c5f70855584639e960cac1f0464777560d85820c7ab05c2c505d158262019132a49f493c8e85607894e14f426f560580b2015cb01c64306095806160869aa937526c32b55ff858a0d1c17455fd80b6016402b85c90c860c229fec33f27f957ee1aa936492ab009c4aa55f98532522ca7f55f78b86563a7bfc4551efd15be0a0856ea74b1a2c9d241ef867e07ba021c0cb00853cee06d8f3aa81b1a1ca0655b98a2256e2940c28b250138d61688e34a78b05fc9e252298b5248949148216a53316a494c805cabeb102401f8068abe71c2c3588067000a08529dfc1451efe10148bd87bb0022000c9df55f180e6412280dd01b230d57be15782ad0185573e34485112b9d57b60d491bca81b503433e55eb8c2e19fa9ded3bd0d0557a608c9186abcf038c92455e58c4e0ddaaf1d1cf2bc346bc8c355df8cfe0a6493883370206057aaeec1bf2ba1576ea058656abb30444a6b55d78832141a8dec49b022612d48de91ceabab0e6cae9c29328e157461ad83590185573e2988572a74b0cf49d255cd84ea09cc1568258ab9717f476c85ccab93) (q (ReplayFast.packedGroup 6 0x1862ba8c00902615d3e30f8e96ae9b1884745574b88165d261ff83b31d215d1e0c482e5255648bc90a8709001e0862955c00900164aaaba2c07503a608c4a81574384ee0a3c1488e871d1e074c17282190db24a5aba0ce9d015a1164231846508be3a5c7498e991d2a5abc8c6852d22c95cfe137823516a95cf61b786cb0e960b8417b93cd25f639fc18c8e81028a485c074815ca85305f40bf923f9cfe0bfc7474f758b863a4c2dc8e9b018a00f4203823700d61aac9228f7528523a2a7bac0e51d2e3dd422a84591d26170c74e4f7581ca3a5c01e859f247e3dd4749523f81c23a0c06280750b863a7414291890eea39fc0c0923eae770744140822f04295ce60728e9708aa115c91f8e92a107038474180e51d2e031405690831d0e5ce4b9b8224a4ff47a493f5739818a039474b80e11d06420c74380ad2e763a4cb9c8224ae77038474180e51d2e03149df5739818a039474b80e11d06420cb858e86ae6f383c22a84571d263f9c74c508380ea05140be8281045e4624aac845708b23a3c8418e98ae6b0514b99c13f1cfd4c3613c968f261a49929ddc18b030e060473f8e8127763a0ab98c7652d86453c8a28e930b3e16e41fb84071d355cbe2e08646ae5b3a349058e84ae57003c10a5729880a156c74b572782fe09f43ba57259d020c640ae572380ea0a0c91752c984f60a0474592c91d115c861178e8d05ee3a1aa18c3b928615c7e02c8e0f2caa019c742803703ae00fc01a83b91d215c7674682f71cfd5c6e3158e9aae333a64b8bc623210547ae8f581baae2b188c7455713a8ae101411a803d2e015c4611b803d27b55c3e1a08272ae1b0dfc746570b9c1e078c0f08ff2ae13188c74b5707a4c25c161c88e8cae0718ac745570181a601aab7fc2f71d195bee74f8e84adf35914b61c2f31d19556e03a955aad6b0b84b58ce89284e3a02ac5c4d31cfd55f63108e9a81b3036414482312a571014766533d9d2210cc99e54f39cfe48fe26e8e98a36342047465185846a3a12843d22b07ed42068438e8325e203f48408e811d16061c0c28e991d1e213484ac67b28ae42263118e9ca10f05ecad68e80a10719ec74e5081ab5a3a040bd81851d063a3c070884ca0fb16a41d3846307f141c64d2960ca04f127cb5848afacea22ba7f9c4cd0c8d3f9e26b91d69fc3033c91f4ebb867e3aea7ddd59506052ace7dd8fe1156604545544fe18222044c5f44fbb93ea26cc08c89e89f6359d478f46c98c961b227d3c04d0c9619341da96c29f43192418b8e1e9e7f27444ee811913613c86a49948d04e53c3e18b83029e0b11948c44edd809a5ad276bd1f10ee63b3e00883f09d933b2484a822f216d3b26119823720e53af68599033216a3ea48578457277d3aee8c2819906652cbe4e48b2f022a2b4275bd57d2b1524860cd84fd02c124663f988d31d6e246411889209233246476b4eb7846608e47d393d31d9d2a56a8d81f893af2a544eb4ba98466409a54acba9036206ac54a4ba9975206a454f49d793c2275c0d789b08fe754ac3f982311e91248676e93d31f7524669e98fb0920f040c0ae4661a0e21982464c1af239d224e19e91b08043008444985df10f5224e2ee8020910b126c08984b4910745248d9914690db22244d048018a360f5cae44717863624820a6c2c111f90086400814d005a00a400c802b22ea138c00c8021014e02cc03c807d0056173c43686650cd60ae4787871690db008405380b305720084186801900520484409814d00fe01e403e802b00f61c5c0fb81fd2d06527c2669455057a0bbc43687f3846608e479f471780f201f413787f2804300b40a680b3004201fc00c807d005601ec2e794cb12ee1c5c11187fb0672502426684d109c60af41bf850f2df207dc838886d90da1fbc44188fd110920ae1ab937a9003258c2f088928fd701fc03e94f28e2f0d0419e887e8d3b173c2038716829b02cc05389a32dfe1fac0a682b9298505360a697012dfe029c05982b1046e08e403f807900de006403e802b00f607dcb81908121123fcc8438ec920fa089417b82f308b60eb420380c70b3e3e8484183f303060a0c34e47eb829a08dc11c97012dfe02cc053801900fa00ac03d85cf0cd6199440087eb056207dcb818ff320fa0bcc18d90828fd7173c3358665047208cc05880a700f200a400c807b023e0704415826511921fac3fb883703523c7475e816b1fcd1fae11c87eb003200a408f807900f63abc203880b0352044478e48c98162029c0e080190052047c03c807b1192211440381111e0e3c7417b8ef4905702c405381c1003200a408f823700f201ec41588c9108a201c08888779d763c12415c0190052047c11b807900f620ac3fb88370352212675b8fe102d63c5a415c23710561fae3f58065109120ae00c8029023e01e403d8eaf080e202c0d481111e2d200611b82390162029c014801910565bec48c88c51002047c0e088410352044478e82651e2d20ae059807d005601ecb81822505e62224920892e829b5c040a696f510e50536b7f97011e42173c8ce82f30fde21b443b82e10162029c03f807900de00a400c807b1056047c0e081a902223abc4838f031d063c9c78c845b029a031c2d2828124253c86b7f970100f601f4920887300520064436811f0fde21dc41580b1014e01f403d81a9022207047818f1b0636) (ReplayFast.packedGroup 6 0x454e369809900c63a1c0bc915f1d1e454c74c819f032a39fc448c8911d05457e0c9819d03323a0c73f94410f75454e22e83e91d293c160bc819d03323c1473f46c781a259521c9c193033a0664741974d1cfd018e03180bd1c1e5a4c74642fdad863a3a11fd70b01df16ec112406380c63a7473f8fe701de08fa031ce7f017a018c111975905c20514741818f032a064c74094411d323a3c17e962480c7018c0778e7e80c7075c0ef8e8903c2018c0558e83031e064c740833b1d1e3a3418d967f04de2d4a17ec6d50dba48643b78393039a077c17e4393844a57dc2cf85b91d263a6c230840707ed08fe74181931d1e065474c818f1d0202f411f82232eb20b8474e920908ca0a2c36d86c70e9603448a9423f9d06064c747818f1d02018c0f081df1d120cec18d89d481df018c0678145047e3a74bac81d71d0a00f403386ab0d661b4c39283931d1e03bc9779490872705e41c94f05a88204ca11fc145019e018c0bc968f1e0a457c0008003007a485c742827f050a08fc74597651d11457e0a280631e0a033c0bc915f00ce0024a47515f9fce018c0bc80cf1e0a4bf49068e8105160664747406380c6457c73f80bd1fce3a74746976b05ee3a7a8afc0bd22be0b840318fe7028a019474e8e832ed6063c0ca81d72912510474c95f70b3e3a4cb1284612ed1457e05e822303ae018c7f3976b1d390e4e0998199288104e62318e9c80c705e405e806329120894a4982291d0a5dac74482e1046a5c8474e8075050a3a2c73f8e8d2df20bcc9c383931d2e3a0cb9b80d3031e510490b4063a2be3a6c0bc80bd0b3e16e42dd8e9d1d26118c0318e7f033a065c0c88e8f1d023a0c1458073019e4f043628e91243204e41119645039a0bf679b8e88827302dc0588e0f043e5c8417e813928623a12031d15f1d3616e474e85bb1d26118c03180ab017a088c0eb8e85046a3a2c15c96f99d1a08d4745839106fe0e4c74140639d263a742cf817905c204d436e876f07ee0fe4031800d0022485c14582852df23a3a8afc0ab017a08dc11c8e851d1a3a2c74f82f705e639fc077915f1d055d6605e82250b723a6cafb8e9304460b842cf8179080e5dbc74c84612dfe39fcbac83f6aedf067c0d081951cfe03bc741576b9d0a08dc11a94919d36524474557698dba1dbc1fb56c78f421daa7f3d6c71fce3a0ab63c0bd1c1e051473f8e8d2d8e3a1cb49c2f72d255b1eb4781451cfe135474980cf02f20674747828b032e3a04039922f0e1248acbb48f5507f20194b6357698b524a027f3c1911fce39fab47c46308ca59ae749944789a23a62940c4d51d25454e9408e8a9fcf05147418e8d017e02ac05e91611d16188c9458e969e0b0b8405e82232c8a075c7448e8500ea0a1478282e12c8a3a241428075017a088c0eb8e85045203bc8c48e9b08c616ec749439381de3a6c0678e8f02f202fc05580bd1c1e3f9c1708e9f044659141148e8d1d0a007401981e303c23a242cf85bb0b7208d43238e931d3a3a2c231972327821abc748966b080a3a5c25d938707160f841c9915309293f9e0778e9b019e3a3c05e8e0f047e3a1411a8e8b29223a7414594471d2616ec11294931d123f9c03a8e9908ca486aa48c0ab017a16e49b882b929265c3aa23c1790516118c3b9921b00ea003474483f90b3e524a11fc0ef1d36033c05e81d729e25224749859f0b723a7423193c1286a3a42077c0cf1d1e05e405e80b70162383c0778e9d2d1e08fc11b8e851d1a075c74f948d2ed60bbc170859f0b7e3a4c32384072ed23a640cd8e8128824a94a4886dd22f63a443b786b1286201a425780070f6a0fcc74b845b288d08feb4780ef1d3a033c7478179017a5dbc17092511d0a00f4b1d82232c8a019c2e181cd1d121aac3578e9305065c8c92284611d32066c11f8e80aedf033c0bc976f1d0a00f493f8066aedf03bc74e80cf1d1e5dac74984072ed201b474c86ab03361b4cba6d2a51d015a3e7478179017a3a2c13e95a705c24b92ad3ce8f06de09f406792219d3e5a3c74240ef81de5d324afd6551d0903be06780ef1d02066c74c846512be3a3c0bc80bd016e02c47079221046e3a1474681d71d3e5da4a4682e105de3a4c2e08647020a50c474892832922569c35552219d32119491082e124a23a148c4976dac8a01d474452219d1e033c0bc92210e964a02972c0cf06de08e49728350aed702f42e19488aed3033c0bc80ab017a101c2308e4b04fa0a0c7458e890347096c15a40ef92be05e403980ef1d26168423184070d321b1c11b81d71d0903be0d2812b0296068c7078fe701de257c05e86c708b2117c74b8e952ed20eec0bc80bd016e00847078e9f05c25244748805322b656a4aca85c120791b1e077807302f202f4363495f817e02ac05e80b7012e0a14145827f1d123a3c74581df12be06740cc8e831cfe3a040a297652ed33a1401e823725fa5d9e1708222aecb49441af946aad8b0a242d182010eea0014b624f05832606847418f051d31420e1428e9d04f23a2c7ba9082ae235c442cf963aae23025cbb28e8b24a25c44742576584f25d72bb1c0212ec23a3cbb196f9adf23a22bb0c27d05165d82bb1c279050a5d867458e9d01ca11b495d575f8b3e4a82baed6451d115d6e2388e98aeb31dac8bd8134aeaf0a3ca4682292e423a12baac4530752104aba9c29d08ee))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec30c803d045e3a642a58f8f020212bc73f8431028a3a5494495bd1eb13e3e0518e0f273a3a4c2028f8e8dcf3a1c1408e890d2e00c4014802300360a2474e802f1c1e17d482046979d0e09ec7458063005209dc04e82871d1e008c06182811d120a2474e802f1c1e09648d485f5055e56241b5409d9d0e0a2474e84731d2a11dc74983ad08f23a641408e8904f63a2c1438e8f013a09dc074802f0c22094c12c825b06320cbc7428e81039e3d64373803d0d2d4b261448e9d00c611b496457218bea191ab85c7a10a555be623985f329015b160c6908105ea3a3a972c45908c6117c74b8e931d2a01fc3de495f8526030c15c8479134d0d46741817d05c203140538e8b053a018c0a280e71d1a0bcc747976106de4b941a88e9b0e8e16e4357948912bd5106074815d28815a4e1418e88acff062435780d32e463a243558765001200443ba82871d0e524c2cf85c30f6a3a4a93fc189028a582c93f961d81a6383c0348405081a3a4c74d811d1fe5582e0c480d30002001c001803d02623a1436e921d291a1dbc2cf87b51d26170c74e949188b20a2c91753b19d1201d435587751d1a4de674781891cfe05fc9bc8e8291230a34448536d84625872924d7071d05457e14992488ed31da40c681811d1e3a0cb86936c8ed310140698463050a01d496d87750d9a45ec355876f22be1da42d48e87291a399474282e1007a01acbab8e7f1d9e58923b4c075050a118c0698768a2bf034c366876f2ebd3f9e14782b50572115423882431d2a4a9c3b687a31fce3a2414286089fcf0a3c2388e95254e1d9c90c8fe70ede1ad4202834101a6096cb2281df1d0a582cae6803d06a601ac7479721051639fc0c48f6e9fcf524c1128e89039a3bfe14282408487167c1218e87051e0ae415a83411e41090e22a80d300c616a474e8479052619ec7478749258a030c744807b03a6090c7404749850e015c73f818905ca3a3477f90311d060db40a283510e8e1d2490e975125b53c1674588579d361dce3108e9c8da31dcc1f842178cf63a3a105d1e51041018e10582171d2e034c3688e9300c63a1c05f8409081a3a4474d915909a2167c2db84d51d323a7473f838b1fce0a24ba395f11d1e0664740420b842e3a5c10584571d321b44361c4d11d25082e8af8e83042e3a5c06980631d0e082c039800100123a040cb81991cfe3a3c0a288572761082e10b8e9701a6082c0318e8702f2524474d82331e0a1b0aa48c6d11d26524474e85b725474a8c7465491842e3a5c06986d11d26018c74381791fce0a2491786af00d2000c8f8967ea2bf085c74b80d30416018c74381790322063c0c98e7f1d0251047478073050e0b94361921704623a347f38e8b1dfe3a72105c59f0da23a4c0bc80bf04160ffc1f483a507663a547488077007e0e4e91782118ebe0f32105c0631d0e0a1c108820b1d1e52448af8392ac8700fc74846d180c63a1c3688e7f033a3a3c1438179032e3a0403982171d2e064474180d7033e3a6422a92db0f4257de2a58528a74310049ac46d1842e3a5c3688e830f5b115406b93be8da3085c74b845500c63a1c0c781931d023a3c06987d4871711843688e92842f0e2c7478193033a06647418e7f2882085c38ed17b0f75085e10b8e9b07163a3c0d08e99292206640c98e83019e1c7474986d11d0201cc0318e8702f21ac49448e850f5a4b6a368c46508ba3a743688e948f5b018c74380bd050209ec9d0471d87163a3c0cc8e8100e6064c74180cf03423a640ce8e7f288252440318e8702f202f423082692ac241248bd8e8b05021ac4744928911223a12368c3bb0ab90e2e3688e7f03223a0c06781971d0201cc0cf8e9900c63a1c14381791c1e3a3426a8e9308c21dd438e838b1d1608c4977438b817e02ac24a80bd07161eb2368c0bf01561b440a2947fa5163a0a368c0631d0e0b940bc813500c63a1c172828702f202f436d874b23ca1b441188e8b270e0db41a846d180c63a1c1728179017a556436891e301a23a149d0ce891d16224612d93a0842f085c0678e83017e02ac9454217842e018c743823302f2224474985a5080e590c782c2871d1e5244782915fa3d201b2448c0631d0e08cc4488e99042e05e48af8e9500ee51fca488e8f28f61c24afb967f89aa39faafbc28705ca084c0079214a923064c0ce8e83028a39faa3fd15f1d2a01dc0318e870466224474c821702f202dc0588e0f2d8a3a74a3f92832512019c7488e85006e00141d9915b099a167c2de86470402540c9e782811d1651ac744547f80ee018c7438179017e02ac35586b10d5e1b4c371947f0dfa51ec140827b1d1e064c0ce819907263a0c73f8e81092a5104278854902ae1aa40dd515f8776018c74382331122173c05f80bd1c1e0fa42cf915f1d2200fc205806b0d564814aa98e8924124634a4084a702b24d9ea458258a413160c2fb85c6a2bf02fc0559152842f018c7438233017e02ac04c88911d32117474a821708163a448a9c4330921085eb478e9d0132224474c84611d26085c355845d1d2a0eec0358037007e3a4421982bb2a2d22460318e8702f2067c0d081951cfe22447474217a40a1b8c36980a300c63a1c8a9859f2aa6085410b8e89039a003c8af8e7f05ca3a3c0c987bb1d05457e0bc80bf017a065c0cf8e811d32117474a83bb0bee0964218831926cd) (q (ReplayFast.packedGroup 6 0x39fc07484d11d32062c09b917b231a0514741945725154636068859f00be39fc04e8e0f2cce3a1cb9785c302063a7474084652be11b668408e9700620ffc011802900c61b6407287bd22be4b14ba05081a88e034c01883ff0b3e12ac02f8e7f013a03a4707818b08ae485403992ab1d023a1c081972e9eb358b474d46eb8dd601aa79bc23126da1bae00282128dcf062ca2346d980be39fc07480310dce0a3c148828d1d0e3a3c74483ff0b3e535436c88208dcf017c73f809d01d200c4011802900c6383c06187bd018a038474b8e83028a05f4098921722f601cc00086b11d0201a40818105081a45e474d469b851e0fbe017976687630274074802f242a0dd6170822685c70b3c80f41018dd61c6cb12405f813a03a40188e0f01fa03fc0808e8100e60b8c1ba805f1d3a0a4c14f82991d163a3c74480d106360ec474984dd1d321a6c74a8f5908ba47f21d8c2e300be3a7414e8e8705323a240e980fd1d020a7c747831b06ea03a41d881570dd61c6c79b43b185c6017c74e829d1d0e0a4c745823105323a241d881d3013a0854068837501fa3a0403984eb0dce1ab4362845b08aa0fbc74a8e9726da455cb2146e785c6017c74e829f01fa0a647408e8f1d120a7474381d324323cda1d8c2e300be3a7414e8e8701fa3a0414f8e8f05323a2418d81d3013a5b1a02fc37505c603f47408073020203fc04e8e0f07623a2c146828f1d123a1c373870700be167caa98e8d04663a6c84091771d25420603184630d8a034c0678f8f9d2e3a0c3ebc3912471017e373870705c60ec4745828f1d0e03f474082911d1e0a34744831b03a603fc19d837500e602748c686c50fae3a4c2d4805d00be28e23ebc2e307623a2c07e829101fe18148c986848dcf03f474082e307623a2c1488e8f051a3a2418d828f1d0e074c04e96928763040407f802f1c1e0ec474386e71d265cbc09d82268dcf0ec474380d1005e03fc08086e71d1a03f474080ff0202027401782f71f1e089a373ce0f04723a6c74682f72cae089a1d8c23101a2134c74c846506ea03f47408073013a48bc91586cb23ca135474985a92a4201721bac0fd1d02061c3ec42e3a5020b8c74e83b10052008c0318375018603143738e8701fa3a04039809d0b52118c3eb8e8302f64fbca9147d7818a54aca2b42e38052008c0318375018603141718e8f01fa3a04039810101fe02740188e0f0cf6191c74c81870fae3a5422e84f12e164b6a1d8c3750dce3a1c08080ff0062383c1198e9b076245e474943b18052008c0318375018603141718e8f0dce3a1c07e8e8100e602741d88e9d0b5208c42318e8b1e723a0c0bd87b58d961e8c30443b1806203f407f810106ea00a401180630186383c3738e8704663a6ca5a83b1018a0b8c7478e8100e60274323867b1d32061c96d87a10f6a3a543ebc5f30fad1ed60c384f10a550dd61ba82e31d1e018c0698e9701a2033c7458e83070a48e238cd3951d190dd61718e8f06ea3a3417a908086eb114405782e31d1e1b9c74380fd1d0201cc04e86cb245e1b348f2922b0ef61c6474e837508de119c7498e970b521ed4009805d04623a2cb8682b886eb03f41ba8e808fb3134c74c43759d2a1144039809d0d9a1dec3ec84f11d3211d41ba8e928fb3114420a471988a211dc23c84731d263a643ec8e9485c703f47408073013a061417182e70e32114423b847908e61b347498e991d2a1dec3ec471985c603f474083450dce3a1c08080ff005e383c38c859f296a3a6c1199579013a074c18d95532d8f1c1cb49d21924c91c6601882e305ce03f47408073013a06143738e8701fe04041d886cb0e360d1401787192bf23a24b12c1d31e6d1c6670786470bea1c62abcce892e4257e23ebc431085614542844719aaf23a221d8ce0f07623a6422e8e950d375be432343b19c1e137474983b108b63a521d8c619075f17cc32342e7804600a403180c501a6030c2368e9685c703f474086e71d0e008c01480631d3a0b8c06280d301863a5c234846b08ce3a4c74c8e9509e24894b6387d685c73a7407e8e81030a1b9c7438073013a1c648c686cb245e479491584d51d2616a47aa83f900260ec41d7820104320b9c1718e8d0d361f1420380650cae3a6c3318a8c8e333a7407e8e81030a0d143738e87020203fc04e802f1c1e191c2c195f91d12074c18d871924c9463607f80fd08ca118c74c91931d251c66039809d01d21c6490c86e90d8a055c231845f09d63a4c8c68e94abf30964a7e82528dcf5bfc3734f8f9c1e1a5c74e84630b3e01cc32385b51d36101c8d886989eeb3a5ca2b80e51d063a2c0a284072cd90bfe0178224813b02747ba82fd059e0bfc707828b05063a7474485f520793dd604e82770dcf00bc11142ff813a09dc0178223013a0bfc74e828b05f90bfe04e827701d200bc373846d08ee11e42398e971d263a6474a8f7504560b8420282ff1cfe58948be962885ff00bc04e82771eea08ac70780fd02020bfc74795f92d253dd630a86e7813a09dc0118029005e018c06186e704b23a241418e8f044a3dd4b9646e7805209dc011809d0062006c0178e0f279e12ac11286978b7e191a221d4fd08860cea04ec09704ee03a4018801b004600a47438289050e09ec1408e9d1d1e3a2c74492c91d2e027479c8e830d2e0c649e7832f064a3a0437387db1d0a) (ReplayFast.packedGroup 6 0x3a5403b82ff07623a7414f8e8f03124aba1d8c0f11d02182474c85031d2a13ac17e8e8702663a4c2d4948685ff03043048e9900be39fc074809501a6034474b8e8b210204dc36a877707610bf617f859f00be39fc17e828f1d16034404e82951d1201d414d8e8f031248bc91580f11d02041408181331d26383c1fb840710990ec60788e8102663a4c27585031e623a5217fc2fd051e3a2c068805f1cfe0a6c7478189052a3a2403a83b085fb1f4c0998e9300be39fc074802f080a0bfc2cf83f70ed645ec11182e129aa0bf2426c6470b6a3a6a3e9c6091d321e8c02f8e7f004600a474b92d51d0605f40a286091d3203c474081331d26017c73f809d01d247c4725807708063a54748850322ad1e8e011802900c6031406980c308d63a5a34dd099284d182602f81330a3e03c4740810509bd14ae38c8e8e87df5d1c7478e8d06fe49820abc0f11d0200c4017807500ee3a240ab8e9485cf17dcb3d42e38b5208c4080415788e617dc12c815b086104069f7964107f103c607882e31d3a017c73f807302663a4c04e80230052018c14982e70202030c07080e51d063a5c0a28455209104061718e9d00be39fc0c1807302663a4c04e845108e611b43668e951d2e1dbc08040f185c63a7402f8e7f030601cc0998e93013a3a2c06883ef0d9a1dbc078847308da3a5474b8101875a10141f840f19d16034402f8e7f0306027403983ef0d9a1d34362921901e23a1c0ab8e8d05ca3a3c170810105c63a7433d8e990c123a240788e8703a6017c73f82e31d3a060c04e803100c6383c33b852b0a5213ac2788e950852499418c836b07020de474186730a9610d474b460980be39fc1718e9d1d16055c0788e8705ca3a3c33d8e9901a2060c04e807307de1b343a680310a5613ac2788e950bee10c21f7c05f1cfe03c4743815705ca3a3c1718e9d02663a4c23083758cf63a620abce8b020203c474381331d26017c73f80230052018c0ab845108aa030ca2b87b71d05055e74580d10d35040606882e31d3a03c4743805f1cfe060c0998e9301d200c4060829f05323a3c74482e50636040434d815708b613ac74a861308610b8e0788e8700be39fc0c181331d2602742d4846305c60dd474580d107de0b947828e8e86eb0b8c0998e9301e23a1c2d4805f1cfe0a34ba18e8885c704cc74980f11d0e16a402f8e7f01d2008c014806306ea182406280d301a20b8c0618e971d160b9423584671d1e3a3474c8e9506fe4ca43e9460980be39fc0788e8702663a4c2318183013a01cc36587a30b521822373d2a71d290fbe09986e71d250dd60998e9308c603c474385a900be39fc0c18073013a03a4170921505c704cc749805f1cfe03a4011802900c6031406980c31d2e11ac2338e991ee23a52078c02f07de0b8c06880f11d150b8e0a583ef05c600bc1ba869a85c704cc749805f005e118c74e829d05c608aa1f7c02f07de0a6c2e2d6c304450fbe02f802f07de034c0688e971d16494c1479387059e0c0c1c880cf1d050fbe2cf8e8f07de3a6c2da85b90b8a04cc7498e9d0dcf118c34dc05f1cfe01cc0c180e9013a48522e2c1331d263a74231805f1cfe060c039809d01d200c401782e10d363a2c06882232c8a1b1436680c11d121b943b7831b02ae13ac2fe843124463a521f7c14b02663a4c02f8e7f004600a403185cf0b8a0a7417383ef08a211540618e9728ae3dd40728e830d563a2c36992a5028a0b84ad343ef80be04cc0a585cf0b8a0a741738e7f030601cc04e92db22f60fbc94b45c5aaaa171432081068db311a474b413380be39fc373805f1cfe1b647758e871d1a0b947478133109a167c170809d0062006c011802900c6383c78291931d161ef41bf8e9706d6034c9e7901f04663a6c2d985b70c8e3a740828e8100e61ed280fc0310052008c00d805f1cfe1b641728e8f013a21342cf81331e0a0b840318e8d23263a2c1bf836b279e1ef474b80d32ab63a24a13901ea327017c73f86d91d1a0b94747884d0b3e027407480d10462464c1c08e83028a4c54af95193909a464c2de809d0266167c02f8e7f0db20b947478f0505c200c400d8023005200bc0318e0f23f9464e04e80d1026621342cf82312ab63a2402f8e7f0db20b947478f051d3a188474d884d0b663a7436c82e10062006c0118029005e018c70786231d2e12ac820836b2cb609649719183091a10d49e34f0585220a5c7458e8901a208c4aad4eeb909a1b64170802f0b8616ec9298f048267213436c82e100be39fc018801b004600a401780631c1e464c09981452d1e3a347418e9d1dd616f474382e51d1e0a7c1c091fda0820daa8c9c451109a1b64170805f1cfe00a40178063232602b48fe8e9b047208cc74592bb1d0d47f62dd85b71d0e3a74172823108b23a3c74587191d2d464e03182231d0e08cc1188e9b1d1616dc9728e9c82670264050884d0b3e017c73f809d01d204cc8bd95f31d0e170cb478e9ca31b3a3ca248e88a103017c73f80230052018c840484d806221341ff5081a6ba039474792bb05ca3a1a426c6d905c2017c73f809d01d200bc06080af08a211d4237846904563a6474a8e971d0e062c03b80d305ca3a3c74691f1109a051474146d980be39fc04e80e90db2114423a846f08d23a6474a8e97031601dc06992148db31b6474590811d2e00c425583ff00be))) (q (ReplayFast.packedGroup 6 0x112e11781cf007a112cb80438b826e3a6c2cf85ef00c60e2c23a94c708ee3a721c5c05b0716030a36cc59f00c6083c74e85a91d2611a43de838b805a0ffa105c59f051e5234a49820b1d2e4e1cb8782b48417167ca498e8900c6082c74e828f28361b64749876904863a62105c28f283602d4732805912bd04de01087db0b3e407c7c78e87071652341058e85007a1b6474985a1080e3a7403584730d5604dc74a46d9851e182436c4f8f8fb6008403185a30b4a3a74749888b85264c623edc7db00b23a1c119888b1d1a1f6c7c780b924e53e3e02c8e870466016c7498057041639fc2e7802300c63a3cafe828703121f9caac84552e6a3e3c74647db8042008c0318e0f0fb6412411982371d0e3a1474692bb051e49440eb920b08a20bbc10594311d2241f474993c10fa64584741507d88ea1a12824c7db1d3a00842e7806320fa420474385cb20924b140618e8904160a4403a95531d1e1c24268968f28f63a62840d07d0fb600842e78063257611441fe8e932aaa457c74b846708d65d8c74a8e9922ea4944742820b210145d603b84070e8a082c34c515f880e00840118e0f01a6420474281d728623a44375803f0ede1ad4b80507d8042018c83e8e8707160a3ca468e850416420474987bd0c123a5a840c407007a11449eb507d8fb63a74031828920924b14744820b2aa64814355907d1d26118c3f3507dae9601ac01f9748a0930a2401080630182114410587e71d261ef4ba747e7880e1a4a3edc02100c602741498e970186034c228847708e611e47498e951d324a9c03b876d2456479430a901f27b600f4742948d1d0e51ecaa98e8f1d121844a3587e7065e0cac3ed501f846608dc743948d1d093dd61c28e828ae3152c2b84f718f02121a782ce8b1d0a068e14681a29de35d6c74a487390e60572375c45508024c7a2e2ce931d0e09ec06984510c463a7423984791d2a3a6403b83ad080a48040118063031639fcb14876d0ede479435a85c50dd53bae0c08e82909b3a742398e9508f23a6420283ad00ee034c22881df1d1209e490087d7a7761d160c5818d247d182630484771d3a08fc30f8e9a8c131e8c031941a8717018c3d192ba82673a341c58e8b050601d43e980cf05c20bdc3048e7f1d2e486c072828f00c6114497292bb02663a721c5c283047a01d43e99429019e0b8402c802300c60a843eb8239046a3a3474d8e852e7a075c22887451dd601a41c58e9100a62132775c45100b2008c01b803f1d222136ad4962d1d2a116c749474586de1aac426874510e70c649e6438b88060e2cb35484d8046018c355874525f6057474047d78fa650a41708e8b01a2008c03196c31d1e21343eb8e8d05ee0bbc73f971f2882523a426ce8f1d1201ec7409241063621ca3ebc7d305c20344011831905964f343a386af2e3d1f4e0a2971c8f4739940708e8301ca3a5c37cce8d0c130b8417b82f305de39fc93f8e8e8b8b0b8409f45b188ce4f1a2abc57d0b350fbe744817f2e450ec61df859a86a3171409f420f8762083c7458e9b1d1a0bfc1a88e87046209ec74180d10046018c70783ef0b3e16dc2d88e930cc617c42ab869308063a442ca8e85039e085490286ab2caa0514b9a8e7f0b8b0bc4acc455787163a6404c958a87df4a8c74d4351815a16e411482f706a239fa1d8c46d1d36018c1f783b08a5751e474043ef841e3a2c13d8e9b07de3a3417f8e8301a211b433184950bde156c2cf85b71d323a4c1c5818102010fbe2368063075e08c474343b19d0e0ebe14e85b928350bfe071846d25150bf61d9855c841f11b470780e50526085c1078e8c842f124428c84948417033c74180d11d16034c74b80630fae3a320abc28f0b8904de3b2962881e30594740409d81ca457a04cce83028a03c404e8e8b0a56016c749845b1d2a026405180591d0e3a3405484511c1e0b948f38e850df2555c2ab8435092503c6099806301e20a4c96b4133804600ac00c802d00fe008474a8e9b08b63a4c2db9174813b016404e8e8681e33a0c745805f08a2018c061809d1d0e19ec1a88e8f06de017c0a280990146488204ecef1042d017e14e829f1d0e3bc474740239c1e00c40998e9301e23a04081810500461144231846108b63a7474c8e950a060ebc218402381e23a0402f8e7f013a03a4011802900c6182474c813704163a740ab847901860bf474b945725ba3a0c745814504110bf60998e93080a082c74e86091d320bf402f8e7f013a04dc3d181572666062410b42fd84163a7417e8e870c123a64011802905fe3a0cae982311d150bfe09b86091d321e8c0998e9300be4efc73f420b8c123a6409b87a301e23a040998e9300be39fc011820b1d164b7474b82ff277e3a0a17fc1370c123a641058e8b00be39fc17e8e870f4602740998e930b520fba105c1331d260bf474385a90c123a6409b87a300be39fc04e8023005208c4080817d1d064b5406c8e96826f0bf474381331d26017c73f809d05fe04dc1d88e9d0b525d1c7478291052e3a2c74482310c46554c74b870f0ede489483e8e9522ae3a4209bc0c105fa3a1c3048e9902663a4c02f8e7f01d2025406980d11d2e3a2c8408293051a04dc74e8e890db616a410543b185fa3a1c02f8e7f013a03a414f82991d1e3a240c482e525a50bfe17e8e870c123a640788e8100be39fc04e80e90a06) (q (ReplayFast.packedGroup 6 0x115474e820b1d1201f414c80c300ae39fc10b87dd2665085e0c4821d1d1d082e0998e87017608c406c8e9d07d617141058e8f053e085c10e8e7f270201ec740818706e908760c58374842f04cc743807508aa101405d827b04620344999420b82663a1c0e9807508aa101405d827b046203449998455080a02ec0998e8704f608c409b82130e1e4814355936d000e4e5a09bc189116d04ce05d8137053a3a74b848137053a3a7405d957d1c1e04cc74985bb271e0efca748e311d1904ce09b829502660a6c74780c101760344150821704161c4c1b7947e842f08d4742820b83ae50d2099ce910806082c09b829501760a840998e2d2e7e3a12099c137052a3a2414d8e8f018204cc7418e8d0cc615b4779848e841704dc14e8e9d08c60a54744807505363a3c13b80c1017603442cf85b5043a085c74a91531d2200fc1d3840304164f6210bce9d1d1201d41508411075a180c1058bb908063a44a1a826f16c5082e2cf846301a2008c0318e0f046a3a1474694351d22100c1f9922b06a248bc0c48e7e826f016405d80d100c604dc74b921f1d2a01dc10b8e930416116c1d68239046a083c7428e8d1d3a52249058e9f05ee09fc2cf8e8f1cfe06249484217826e3a5c02c806308d2030c01680211d3616ec9c7420b826e3a5c02c806304163a6423580c308d61254b94887a841704dc74b80bb0046018c1058407041e3a7410b83ad08b609fc06880770d9a1dec209420b88b601dc09b8e9700b202ec068820b041e3a7413f87d70d324a7c2cf803d29123a1210bc74503165cca105c0bb00c60084061846d1d3a168413f928f075e3a3209bc0bb054204dcb818e9a826f02ec09b82018b72422209bc23f1d2602ec15080632e2a0894426941a81773a2c09b8e9b0176085c74b82011d0e0a3c2dd86088403085c74b8e8b0176016c0318243040211642298e9d1d2a0a4c03f80c284030fbc12182011d120a0403a8e8d042e3a5c0698e8b0176016c1058063245e1c2441082e10b623a7414986d701861fec1bf96f28b633a2c10582011d120a0410b8e9701a60fbc03a87b487df3a34745936126f1090e1008e8903a60a0474682171d2e034c74580bb08a211d423b8e991d3a090c1d7d6c5031639fa121c0750d961c6c77f4201840208bc7824201842e3a5c0698e8b0176016c10580631d1a0ebc962824308a211d423784771d0a3a6474a8e9d039e01dca7d828923ca16c410043af9d1a085c74b80d31d1602ec02d820b026e3a6c0318e8900ea0a04aa9870923ca0fbc1d780c308a211d43658e990b635b14a718e7e875f01fc1d7888c87df3a2403a80d305260a4474e8e8f26f252421d7c5b30b6e180c447424383463a2a10bce8b00c604dc74d80bb08d20ebc743824300b64b1474481d3092a085c1078e9d04160fbc38392191dfd0fbe159973b10423a141708265264a3a321d7c28f0b76506a121c0bb08d20fba05dc0bb04860ebc1f7c2170db10ebe3ed824301763a4c1d78e9522a63a442018e93026e02ec12183af1d2a454c74883a7041e3a74231820b07e616c491587190dce0ae47478e83051a033c1f746e7848602ec707822f05663a14132856109290ebe12180bb075e033ca3f45b188c64a64b0a81d31d0a224474443af80ee04dc121820f1d3a0a2474984630e320ae4746828d26f23a2436581d3260d090e05d8e930416018c74b85b11d2a0ebc744807d258a4aec743874900ae39fc1218f6f050e3bc2121c17d0312090a1d7ce9304163a5c2d88e95254e1db48f28769075e3a1c14088210dce3dbc45bc2e1236239fa1d7c769047a3a4c1058e970b623a5495387670eee02ec09b8e9b00c6016408e828f116e0ebc95d860328463a7403d82851e623a047b78151125d1da62d88e951d263a5c3b487dba4ba3a1a3b4c20b254e1d9c90c81d30dae3bfc74e45b19d263a5c22a840501a602ec10585b10e923a2415c8e8d05223a3c9bc90872e451d260319031258916c605d806300fe4aec7438e9308aa034c10585b11d3a0a4c061802500ae39fc3738e890bee09641aa87491d1d1b9e22a80d31d1a0dfc747937905ca5c8c38488208b63115420280d30416008c03182891e4208bc7428e8d07220dfc7418e8f02fe068c74493b12e4648ac38483f31e56001c170973500d102ee74980c10fb60ae495a8451041604dc2d88e872e0a3a0c06780bb1d2e1da474e847908e61b9c74c8e95245601dca3d8ef1ae1a3a3a3b4c2891e4208bc7428e8d04b60dfc74493790ed23dbc77840bbae0a3a0c0678451018202ec05a8063041e4b5c23392c91d3a3a6474a818100ee4ab2790c0d32a551b9e10784730dce3a5a2d8d2b50ce204dc105845101823a6c79085b91d3a3dd474b85b11fce3e3c9244fe7ac8a49441394f8f819e19c40118063043e1f4c9e08e91087e1234b44851722de0f7c2ca95cc9eeb03047f38e990ed23a24b2297071e871be474146d99c1e1b623edc0c11c1e0ae436cd37d1d190ad6202970084873dd4747420b84163a1c2cf82430dae3a742d48e9307d20ad474b8f4322b611a410b844c87175cd474142b584861b5c74e820b1d0e16a4749859f07d23a5415a8e9122b2030415c42b588be00fc20494f68487167c09b8e9b04864dc415a82911db617ba121c13704163a1c15686d91d2e167c74d85ef07163a4c121970d21b9) (ReplayFast.packedGroup 6 0x1d403b800100163a2474a80ef1d0a0764b188e9104020404355920504163a7c743420b85ca084a100c05f015a08c41118e868203017c062802300c608740339457071503be00980071cfe3a3c11a80ef1d0e0b9443840efaeda004e0038e7f1d1e062402f80c50152008c17080131d0e082c03a807700123a2474a81df01de3a44b188e8502023a5ca2b80e51d063a2c0a281308203008c03a8e8903be01dc74a805f015258c4742800900020b840038e7f08fa040474580e7026e1aac36994d4826f08d402f80c5015e01acb898136826304c48f4965481df082c004800105c2001c73f818900be03140778e8b01ca038474b8e8308120514a47806881df082c0398e8100ea3a2400482e1000e39fc0c4805f0046018c07794571d06051409886db0e9621ca077c2010eca5c6c0ef805f015a524c077823e84031aac9e48e9b0402524a105c2e1000e39fc0c4805f018a02b43ba922f0d5648ac90e82190202082c7458e91043a4f2411a8e9b1d0a53c4a44823f9d26167c3754219800e39fc02f80c50046018c74b945701ca3a0c74592a52e4a4f12105c0071cfe062402f80c50eea1aac05780a9014e008c707847d02023a2c0738e8d05de04cc742803d046a5c4c94f81379d2610347ac413383ae50c2080c05f01c23d0a06cc0bb0eea48bc90b86ab0e12000c00795f500d2086474884050b3e456474940bb80be039474b80071cfe031403a80091d1204c4367917b1d221ac4afa401380be001c73f82031d1e031401180630faa0c2474082cb02b9001e02f80c50046018c00380e501c23a5c74180130eca040405d97350fa63a3474382f509aa3a3c749817f050e101471540bb81760364743410180be5ce400340f184b60aca05dd6ff01b202ec74340d9a502004c3b2805f000e038474180e51d2e031420284551eaa58a41fb8e9d1d2a167c4148e890502392c0c087d88177004c3b2805f000e039474b80ad1c1e1e8c2cf94e709b63a4cb9c92a080271df402f800701c23a0c0728e97018a13542698e931d32101422a854b090d001e9408e8b01e23a1c13d8231000e1aac3b2920501760364105821500260fd206cc0070d561d9405d8e8b01e23a1c13d805f046248140118e9701ce11541f8801304260b8497840bb800e1aac74580f11d0e09ec2028e970416134c05d8e98800f008c031813f1d1603c474382e10fb209ec118805f08c203640c08e8328ae101415a8f37000e4e5c38740d980be0314080820b1d2e101406c40f18046018cb7f813e81b34ccc00082b4817711843b2805f018a0fdc1fc8405001a515c775877480bf0364747805f01e23a5c05d81371cfe062cb8c40d980be036411f8e9280bf017c744807d01e23a5c06c8e9300b602ec031813301860a6484441338176036474980f11d2e11dc844405f81e23a5c02f80d91d2602ec0998e8704f608c406880752ab648bc2cf86af043a3a441d994f52111087601f84092e0103c602f80d91d26016c05d81331d0e09ec11880d100c611a4078820f0042030c14c8e8900ea0874917955b0d5e167c9e4915b1d21087607880d91d26016c2348063041e0084061829f048503c606c8e9308d2016c05d81331d0e08c40688063052a090ca248e8901e2167c8ad8e91007e08743bc86af0e12019c09791e2843b0364749846901e2167c1ff83a5043a3a5402f841285c705f474140f1843a3a5406c8e9308d2018c02d82950486512474481331d0e074c02f80bb04f608c401195530e0e48643bb926506321054275815101e10a5610e8e9500ee0364749846900be016c05d81331d0e09ec11880d100c60b8caad829523190b8e05d81331d0e09ec068821d1d2a01dc02f86cd0ef6036474984690b3e0ffc1d28412852b017c05d81331d0e09ec11880d10046018c90982e105ca5cca121ce8f047f06240c694f2843b036474983e90b3e04cc06c8e9301760874747805f1d0e09ec06897471cfe1374342421d81b23a4c234805f00b602ec0998e8701a2018ca248e8907d2167cba281cb89aa134473f818b1d31017e09b8e7f08a20364749805b0176018cb478e9d03963a6422b845d1d2e3a5490f805f28fd072e06c86c2826f4a0406cc0d90142072a06cc02300c6087417097330396087409b8e8f017604cc743823104f6036474b820b01a21a4c031818b02fa3a647418e8d2e5247ca097c2e10046018c0979732843b036474b80bb01a204cc743827b0462082c3f3820f1d3a1a4c2018e9124523a5410bc46722a5082e2d482168397072c02b821d08b6118474a820b1d31087606c8e97017604cc743827b0462034408082e3042f16941078e9c8417036474b846b00c6487c10b84032e52082a10bc0d91d2e02ec0998e8704f608c40688ecd1d3a083c14c85a51d12554c38792050ede1aac1fa800726d9072e06c8e97017604cc743827b0462034473f8e8d042e167c10e8e9d041e008420387e708c23a6404c8563047e3a3c8b68381039508fe11882e52d021c2c902917b0d565354001936c843b02ec0998e8704f6034410e4217817604cc743827b01a2085c74e821d88c60b8a10bce7f01b23a5c05d81331d0e09ec118820f08da1694203885b110e4a3c9428e951d3202642b188291d12554c90286ab2792082e7488433091d03661f580bb02663a1c13d823101a2018c06c85c5080a)))) (q (q (ReplayFast.packedGroup 6 0x28c02f80c51d16039c13f8279000a3a747448e93041e4514b8885cf0b3e3a549e095092679003e0038e7f00163a0c0a2800300be0314011800f1d16039c13f827904fa001474e8e891d1e3a4c10784072cda51e435593111d01003e0098e870006001c73f805f00c63a3c0078e8921063a140eb8156801f018c74780131d0e003c0038e7f00163a0c0a2805f018a008c0ef94791d024bf401b803d1d0a096c0fb406380be039474b80131d0e003c0038e7f00163a0c0a280030146027c062828b2c163a7403386ab2cfe552a009ce8d000e39fc0058e83028a017c06280131d0a00f400182871d1e09ec745837f05023a24007802300c64a3417092fd0a55018e001827b1d160a1c747837f05123a7403186772afe0c3a031c0071cfe002c741814500be03140098e8525121aac3698003013e0ada009c003050e3a3c13d8e8b06fe0a040788e88801f000c0078e8704f60a1c140822f1d163a3c7448e851d1a0dfc078400f80163a0c00180a300be029c031800f1d1e09f4bb08e8b1d2e1be4077400f8006028c009400b8006017c0708e8b04fa3a3c13c8e8904fe3a7413d8e870146002cb9886aa8017017c0708e8b000a3a4c001827d1d1e09ec74397132e590016001827d1d1e09e4744827f1d3a09ec74396c3229d000e02f800501763a4c0058003025e515a005c1371d1608c40078e868007001409b805f01ce002c74a8e8301763a4c0038e7f01b23a1c00186ab0da648141f4859f2e561eea005c0071cfe117c22e809880073a0c06c8e87000e39fc0a2813700be039c745800b000a02ec74980c500ce04040018e9122b6167c38e966681b3002c02f80ad2df6001c73f8145026e3a2c005805f018a02b403196550d561acc922872502723a2497780d91d1d04e609b8e8b0016001405d8e93228a453c2dd8856801f04dc7458005001e461209bc00500be039409b8e9680170014170800b1d0e04dc0038e7f00be3a5ca2b80e51d061edc745400b85c202840038e7f00be03140058e85026e3a5ca2b80e51d063a2c0a295072ca904de05d8e93025f115ca23400b80be02b405d8e9329e23a6c0eb822500163a2c2e187728177001c73f805f08aa118c2308e9728ae026674e80991d31003e0eb805f015a08940058e8b04723a6ca7885b902723a4a005c05f015a018c07292e51d2e3a7422a85c31d25001600780051d0e002c009d6c3000e39fc02f80c5015a08a48ed8e85046a08dc7458e9b01ca03842dd8e971d064efc749400b800a3a1c00780071cfe002c0a28e8d1d060bcc98e400b800e39fc00982e30026001c73f818b1d32003c00580bb1d16425402f40d983a24c32009c00f000a3a1c00580071cfe017c062920d000600f490b8e8505c20862005c02300ea01cc1054005801e001c73f805f018a02b401180630026001474281cf03961aac922920504260b84746800b01b23a2c9868e89025e0e04741918900e614aa097c063000a3a140e7805f018a02b4007801303961aac902821305c2002c92280d91d164c347448215000e39fc09b94272a6e060c740400b800e39fc0028e85039e004c0e586ab240a084c746800f00be03140a2812f1d061dd41c0800a8397001474281cf007a004c00780071cfe017c06280af00ce05147468e8328ae038410e82b51d163a4474981cb22b2167ca8193212555001600980071cfe017c0548023040205147419457047e1aac10e8e91000a1c3c8f2876f048601d403b8e892d6e3a52121c05f000e39fc0a28e8328ae0314a718e9909a23a4c20292bd05690016009805f000e39fc10081451d06515c11f86ab043a3a44029800501c23a2c0078e8d0702084c170928d2e35001610e8e9100be02a40538023039a001401a82b507663a4a11fc00f000e39fc1008e8d028a3a0c1c0801300be0314011920500161dd4097818323c6082e74094791d11002e03a807300163a2474087df04250806009805f018a0364745823f06da4a1c009805f018a019c1058001040108fe06c8e8b0026003c09b820100be001c73f817d1d06515c0c58e992e2e003a105c05f000e39fc0be8e8328ae062c74c80c500da1014361420181b23a2c00395611cfd04de0038e7f00be031403a807301363a2474087df0e190366009800f000e39fc02f80c501c23a0c0be870d1d1a0b841bf80bb00ea01ccb5840bb800e39fc02f80e11d0605f4062955e8027003c0038e7f00be03141188233045e3a2c74d8e851d1a0394070837f1d2e3a0c0a2817d01761dd43558013000647c205dc0071cfe017c0708e8302fa051403a80732d6a02ea009c05f018a02bc05480a70046383cafa80691d2210142ca80531d264c24331915907660c54aca95b6801f001c73f805f018a02bc7478189001e3a2c07280e11d2e3a0c0a280131d0e0b94aac823323ce3a6c06c8e848027003c74580131d1e03be9288e85007a017c0038e7f01c23a0c0a280e51d2e062406292532c8a078474497230d5e5872007c013001e08d411882011d0a075c743400f80be03140038e7f1d1e0624077922f0e12487409b8e8705ca082c00794d4826f004c09b803d1d0a08660eb805f015a088a09bc013000e39fc747818900be031407787750d56040474880ad0046018c90697351d06515c74f81371d09040601f810081df004c74780071cfe017c05680a90046) (q (ReplayFast.packedGroup 6 0x401606480869fef4f440434fe5868e593a7c5cf2d04723c72778cf2d02863e7a6c3c33f1de2361a3dbd0051fca3fdc3db8f8aa03f17ac3324fe785523f862418a149f93330c56781af19113cde337972f06113bc625386710cde19ac29e82c310361a0477883670a0e11cc9db85f31e6e137a6c3c33f068219c4335853d1b0e206a43dd5e110f53f0608c89ba9f473c7c7c7c6631e593dd60d881a915e93d6683b8f559eaa2bc408a89b89eab04640888a309e873f243784f378b7a18626c3c68103321822141c2870506427a5d4c66f1f9a598a541cba91b0e2d0c0d48a829e5726f4790cafd03622c52115d14504560a74b114f05a942141a77fd15515d53bc6253853d10361a043238199120d3bae74f899c9d9b59440ae4eabab7214b49d685729d3f134c9db897e9d3b129c29e82c32c7238c49db84df133a182c8904e9b98ee350457b91551aa53a6631f864526cd3a5e2a294589d2b0be433f4e938d961432748c10302c504b62ee812c85c70b3c171441d883a5bb2406c33f10193a3e0be8fe09d1b01d4b4a4e8b81a259b2744c23128f932762068c9c90e703944394e8788aa4e82742c5c32ea53a0e28d95668a5f14442974e818b0647320ffc1dd03fd39fe06396529c9700e4b3e4e3582ce589a65fc519197d1bae34486ea9c63144c9fd4e2b80e23aaa707c0df2d810fb60ec83ec9bef0d8caef4de5868257320efc1df1c69334e1ac9512999b15fc9954cc7859a4afa65fc68f29551ee63dc847e996b0cf4a044cb381b6024a3a7c04f0e9d32b602b807d03b203d40278035052e46a49fb832b025d32a602683b508760f8a64ec03d046e5c021c3c37b070e19ca281c50322e1323614c85f727ed149e293879d0ded319eaa0910a976b0a6c1144ba9975206ac0d88b0a975343b45244ad3892e474a50ac1af040d22de5698cd3284a28545698cd3116e331c5d48c8d036219743e787ab17692b4e5698ca884d714f440d90dd04d62672569cad3116e331c5d48c8d035e327424185530f4e1e2450a84e3196a044c4428fa3197e052c28a881a97e715e434846db8d161b6a5d4cba915a52f66329908c975332a445b8cc717521e9c50a81ab176b154c2418c9c97532ea465a8789199a192c5f991830a2a32fc4428a1497531934654851b23062fca597c225291a16042cc47ed8fda54542d3829d1d3d264e0d8854e83d3087c0f448e98a324be245bc535116d239e2bd89a8916f1a2445b8519195122de45b899318ce269c64686810cfa0d1414f836911ce23a4a1294bf034a15cc2458ca8932728549bd8345132632347e881a915a5264e666871f17e524be9bd801325c5243e23992e2916f139466948918bca532a447c1190971223654b85d5163121ee08c817090e711b424a4857860204fa2a1c8570186150ca4c48578a82184484c484d8c164f1a410c5830b0e09623f3c0ff05a91f7e26286c28fbb01449c547db8be252b42f747d9adde0ef23ebc24f03d11f561aa860b1db51f4e02884c52336049216ec2c105b91ed626990dc8f470c0c182829b2cc91dee81981451f511b6e36d86808ee70d5436d905e8edb14f482f42b7a6ca17f41a282b68ed30b143df474b8a7a1d2625389448e8b01141e5964901091c7604c86412c7d1c664c9960c8e2705f40db470f82220454580470da49a0b7c088811515e11c2e070939080c715f404c8557121e0764025826100c51be62dc963a8dd714dc373c6150cf91b6e345839d0736574c33f46d98e7a1e54aae831e8d9705740b1819b0a0d1b0e02890d307c91a66017803328b6238c1f24695965e1a4e34981130232284a349ca6f022232ca33bc68f26b5182699186808c07119c21445c588ba51422d8c23104f648320e3c0a70162071a2b2c33f049a5ba488a452b8d2a527a228c0db082b012404943f98c0209cc23994ee87eb2f642e98bb484af00cc1288257053208121f9c24d067e09ca1e1c3c3085d0fbe1609236875f0ebc11b8ba907de152ca9243ef846641e21d7c3af205e42742a5909a875f0ebc117903b0a9643421d7c22f21990e2e1aa953e85c745bca11835301fa524c184429587b21592121c29519720a5412186511a1239ac3278df705c61a1432a831707160c0c26c94551be90e2e14a82430ca234247358d7d14ea2f4415482cb1a8e2cd41bac1a90222406a171c29517a20a5412186511a1239ac6be83611a8e0d143278df70c620aa41b88df90ea25abc39e82b7847a0c7214ac24325c50a2687e90d706364062121c243051237e43288d0d0a6a4dec4d383451afe29eca5f81a916750a2612185dd1b5d090e327860b1bee13846f28b39197a29e40889076847f151cabb42198062007c08f4215822604545664213841e2ca40888cac841f044c08a8aca8417495c50a420180fe11c4a3741cb9f82050c7b14157867a0e7209cc19b02c904deac785fc8267160c2be85e6823b192434694cb23be0c0c1cd811d2b3104be2c494e88203016409940ef81ca459206cc2bf2bb102ee08c80a3aa5212e204fc24d0c010266210860080c7024405680df2346094a02fc0df0121008e22b818d0ee9004e14f9474801f048c77b400b81ee057a003c0d72705001602695a88007003c17080131d0e001c73f800300be00149288e8521065d72002c00f05c2004c74380071cfe002c74181450006) (ReplayFast.packedGroup 6 0x42432a80151b0e19c4274849f09922284a9683dd164615ec2f18f5710aa565457045e38ce2127c26483dd1142211c1a08015038a361c19f866f0af60c5c7ab8ef71d22134c26a8fe920a613c4827807f28e656147bc8ada8baf1a4c0a082c10212361c4e189bd138e23144e085d70d2a15ec4d8914b0bc61f1c830878903d641ac49f45d78bae474483087c703d6272c3c494850aad2316a9689be8d27207c1a08015038a050408681091b0e0cfc337866b023204440d788c50d2624ac53b814f035e289432a8a8714c6160c5444a63ab12058c8174693821204340a0881f023204446c388c5289606bc1a08015038a195419f86710cde19ac49586930af60c5c274849f11423d5c7e68e911fd23ec40a780792b0a2882349c1090d2654b4531492b8bae493cb0f94be918b2954527952d1499207e0a0810d021200546c3833f0cd625547e288c5144629ac53a8a53103e27140a795c1150247443e3873d2c1a0d14340969709a6058441e8a7e918b00547e281090ce20444595849f09922cfc1eb8b1e907b19c424f84c90cde0f7445095950c8e041c4864141802a0cfc1a081170ed2050457a81111469050619f86710682045c08481410ed2127c26488c10bba20f2460caed022228b241ec65d0f9e1eac41e8a3707ae28ba41ec1b10222154c2418aec8ed30cfc00a8c75158231b4381c1af035b120c2ee8fdc82830d0419f81171b0e0054335814118ea2b046398c71035e126c0d683c709661e443c487570f4e54d496541ad867e050463b833f0282043441b833f118a23043378c7b18de15f40d64141867e043441b8d870caa19bc0a0811915e620f4420849b1526177c74d865d0f8e1e2457c8aef096615f41e381adab12166c7e781f31256244a0a0c33f0682045c19f8af1002a34fc0d78b970bbe1c0ca21410d86820cfc0868117002a0b8433581ad15ea26e48a481b10f9e3f443d583450a9e5a5c0a041ad86820cfc086811705c200543358769035a31d23b4c341067e043408b82e1002a19ac0888a35035b06bc0d6434b8eae57920eac51f03a718a42a841ada2923f443e783450f565a5c96581418a3e182208bcaeb18d60444515410d868200540e981411b0e0b14328865b0f8e1f3c39e87890f562bfc0868119022e321c64288c718fe053c24d893f0e72120cb2783230ed20eac29085230aa60d2c0ea81ad23f12bfe1a08b0315862c1c585893f22220a062be9074828300546c3834103a60b1432882e10212195419f86710cd6196c3e3873d20f6127c2648281038a0c4457f907912665294b278323068a08f4b4b86810cfe058423c84d30c2659d47f48f8d018653bc0a0808d26a2298283dc6510cb61f3c3d587c70e7a35cc6b88b01029e593c6ac834520f541e652488b72bb22c2a57fc14f190a5764521428196022c1ca0a8afe83a70b14328834722923f44a5187c70f8a15bc39e87330daa451c17492190502074c120485198fa214457d502b829e379c08c8cc09fa733048e78ad49f7753743a84f598c8640aa7aac14f10f7046443d496d829e53948c34899829e126c8dc964e906702ccaca883290a304646a2483798aa2b5c08c8cda8e4703541558723037520ce9038fba9027031ca5d4213842629a408c8a0c8e33321450291bd190516ce2d98f55140516ce088811318e10f260a781112bc205c218ec5b322b107460c99696802b41e427084e51b0e0cfc1a086710cd600540e8831d023241dc29a8681068a0f2453e8a3d299a053c38c43c9823241dc6c383c91b621e1e0328bd4879306a408c8fd329990c76a6d831d14d229cc5188a4f029e583439f87c926710c760d4811104163514af18de684170dcc3a887530e521f244b641d183a2324c65b8a0b0a6a1a040d483450bba52fa0e8c1d1106640c408988130a6a19f43408a0d1406281c14f8345029e082c18e83691402593c8d991488417126c259878f0f9e474434a860b04150c761e38a09091615cc9a2844e83a307445018c730a6a1a040d48885068a3f4a0e8c5490a6a1a041a281d1198257b450b41d183a2090c506865b0352502a0e8d4cd029e1e1c3c7923b0f9e506418f4015a0f213842728d87067e19c43358847002a2b2c56a8ac915822b1429a867d0d020a7c0e894cd0f1e1f3c99c41d1936a4ce41a288370fa21d5c1b981a502822b1c2b9848b06d2529c55f401589ca211c83c84e11b0e0cfc338866b002a2bc45998b111382214429a867d0d020b0414f834503a20f2432d87c70fa21ca439e875705b20c741b9837103d608f40d28141054215cca51826f08da2b7c06f836901850f2632786950c162cc20e8d1870e621f4499c40158a92005459e89c315e6090c1078898802b00547ac8afa802b054400a903082a354a4a6640158582152483b811b022a043c29a86810fd226f41a293390f8e1f4439487890eae0b6449f837306e20f2406a873d063e0c740a881d1002941e627084e51b0e0cfc1a0907916022c345619227137541e6270866b210241e48aa8d711482347408885350d020b040a79187068a48f2840c4e109ca32146418c8f140a31fc29a867d110a1e3c3e791d1191641f630588b6a0f31384272866b1b0235ec8188d25299a14d4340814f0f0e0d149665049a30e06a4b0c5031a0625acc0898111196d40c653989cd0232285a817c3171fd1))) (q (ReplayFast.packedGroup 6 0x99410a833f0cd604640888a85035e0d2c428902b0bc60d1433f860b1be50d2e10a81111b0e0434132810914fa0cfc51e814f104e208c00a8a85035e19ac2f1873b068a28a434088d11516134c41e42658696099410a8af9002a0d044428caf023204445914caf995e138c0a88d72995f05448c3872f0de6473c0d58b2389c62902442caf9042a0d2c0a78265002a221458495e11f492c268c3872f0de6473c0d495c0910b08541328015023204442718a6b09c6099410a811102322be41a5814f002a361c19f8341035e293c584873b174e287a1a5c265042a2be400a833f06822c8c1a581190222138c518434b910a0d2c2f28d4a8697138c0918d3f038a28d4a6681a90f220d2c7964885835e32bc2718123038a3cb45848a2d1a5222141a587909613120c5844caf8bca06bc697820717392c8e08b8d212c8e127427181eb078e3ebc68e4265842a005419f834104ca31d463581af18da081c5b44719992e324c50381af2379099657c8215002a0d041328c9718fe06bc50391bd2a65099610a80151b0e0d041328c8709c628140d5871884cb0d0400a821515f22c8c6578cc30bca591c271826502460714507814103523e2a657c015042a2be47f38b22974f23440e28fe90cc63fc2591cb75035e27448de84e316e11cee1a3873b1fc92be66c3834115f22c565d38d5b00ca290a57cc215002a361c19f8af9162a2c8c6d48c7380ca2f42591c1110cd62c8c638c0651732461c637c72912552c8e6d59647093a138c0f583c71f5e367258ac341002a361c10a81c514ea277c0d78a770bca591c27182650246084c7c54af99972298e0d78b73040e325210acd87042a270c6c382150fb72a740328b12842b043400a87db159a2d144e28b3f2c8e127427181eb078e2cac10a8fae8fb70d0419f810d0fb6298c58e89cd0362081c5534a638cd60d0419f810d0fb6298c57c84e310ab2a6c588885513812be62588af90f4e1e2449f94cd078e1274a0f4af98962264c57c851f0f125334b4c925695f3264c28f892b2d32272a4c9c9930a9a120c4de4a63958a26d454888558362081e1548483040d207e35196a08fb72bac5618b0d05822b0c4dd88fd0c63138c5804625a9be452a121c6512ac5082e1d98e9707fd0436312810d0416461c39887d126721894105810d002a0d0433582430c621b7c8c387290ea21f6c8e489bc8fb7461c39787ab068a1a0428f8f2b0a9d1b7e8c387290ea21cbc3d5866b15f118c66c383410486082c0868afd1ab629fc51f42438c4a082c160810d1b0e18c436f814f0486535a36fc015162918c631880151b0e36a2318c625021a082c8c3872724760b0418f834527f246dc31880150cd608f4340851f09ee10449a88db68c6300546d9420b8c62127c19f8015041619543378d4b1a9e15f469b83d7135254b42cb918f0fb518c6312833f002a082c08690771a7d082e312810d04161b7c31848078552403236fc33f20ee201c578463184160cfc312810d068241dc68e420b867e18940868341041618c43fa8cd48c630cfc08686250682082c57582e10c62348c32790f50cb61f1c3e786ef0dbe1eac0b8ca2b029306ac0a4817102ee154c069803d1fee4a5a318c341067e00541058aeb021a19540e28a2b0356348431883171e3d18c62bd8ba884170cfc00a8625021a19ac42a820b1eea26e2105c20b068a18c416d881f0e5d18c6318865b103e1f3a42ac625021a201e0d7880706ee42fc3a886312231201e31381af10aa19723b4c51f2595189640380151b0e0d04086833f0cd618945018a0d141e28140a781af1f4a1bd437987af0eaa0dcc1bb8693868a07543404625867e18941a0876918d5189640380151b0e0d04086866b0c4a321c65c81a9029e473c37886ed0de61f248db875506e60ddc1a286810a3e1a4a312c807021a06ac53f8d870682321453188070c4a2c263138a1494ff06ac8e786f10dea1f243d7865d0c4a154a403c015159a0d0456189b50362201a086c10d002a286e32a84e891a3058c08280311435201ea198a62828332bc10a8a0e821b361c0a0810d02120cfc33885d718c619c419f8d87002a04240a08fbf093e132440383d111a2286e7488161210a02fc0cd957703323cdc1ff48d1916e127c14a84c907a2229caca88451eb23d5a422d595006a162c7ab48078ce20cfc6c38109021a05042eb8ca48c7359bc76281671d69175e7df849f09922284a9683dd18b6234431c4141821a04246c3833f068219c42eb8b230282127c26488a107ba201c499863915b2044450d4807908a04444034639893e56547ab9455121a3d640b080bf03360ffcabb41418682175c0a085758e1e29020a0c3411b0e175c08c8b0309362c8c0a082c114fe07ac2ba85cf0cba1f1c3c4893f078e155c58545758b3a169c2cc83c7161215d4327863894ff04640a0924d0e621f4453f865c9647175c1a08a4502222c1a57cd1c3068a519c57c4aff8c9e176432b4af9835e55ea579c1af288524ae3d38751036224ac8e44aef8bde240a53fc5dd0bbe2a5a531c65d0f9e1eac33594bf1257587c2a7481f8f565882349c4f50c5e189c32b45e3ac220dca2ebc81f0d26175c2f1892b0cba177458b492b836223163e78fd70fa1178e2eb881f03621a4c2f1864f217e06c4327865b10ab1f3c3d586290aa5178e0d88847021a) (q (ReplayFast.packedGroup 6 0x12942644885874e2212443d4e92d352216231922c90cb1a24af548618c8e12b625784ad006921569c380c102992146a2795810b35208e22293e2903f027c23994048f3b012c0fe478d898a048a39bce352b7a019a38cc58b049617f2386c4732c251b8603e8ec08daf01cc97f469383320cb448345db880a221a0a9c0e526e211b40a986d68a5302ac05f849489eb19349b144b38302062c7cf425f8cfe574c34040678076033c0a38066842b0acc87041a780ea09e4917414d81ca12520a4cf31258e58a20a0c24d2c45045e2988814821b0d9caf54015867e00540868141022e05240a68b4515f6069c599821504be06c44e6425f8212461c39487510e5e1eac5a2866b0d2508565a4952d164d069e6c38149021a053459e849b04be1e3c10a81a706eb0f1c2594215829205340868b2716922d342be8fcf042a2d2c4308865067e2bec08b866f03e6244c553841f006a13d4ac48ae884bf1cbc0a08149067e04340a68afb058208545a48b4d05b207ac57741a79692155c5a6414d802a04346c38149022e050419f814d1aa2069c0888a84834f37ec8c3872f0de6473c0d48a84829b04340a4833f029a28f45d080651a6905360a48117021a361c0a0814d17aa29f40b8c2a906e905360a08117029e06bc00a8d8702920cfc1a0866b0bc60d14b4b8161038a40ba0a4c1170282085400a8d87067e0d042718171034e05340a48529035e29bc51889dd04be293c0a78a1f0bb62e9a294c1af1eaa052408c81af038a048c78f8119035e275451c8a2d0bb63e3a0a4c1af022212dc0e281231e3e0c34170852911ae1e443c486e10dea1cc43d381490e1914a66a18b97104634a225bc11110a1097e0d782bf04be1c64518425f89360464a64414d82e2138c08b88550282045c19f821509c605c40d3814d096e019412f878d0f121a8c3d389c90bb6264c24182a90a3e531c316425f867e050408b821509c605c40d3814d096e01944e485db137224fc1e389c709060aa44e5857d0aae07ac12f924d0bfa207c396414d952626c40a68a9a896f26f458888fd05822bb20d3c11702e2361c00a821509c605041a081a716722a7425b8b1289eb0d1cb3c87370ea6471a25bcb29038a048c4e181b1022a208a0d3c4e31b0e069c5348d9d00ca2f1a0d3c171022e361c00a833f042a05041a08119035e19ac27181c502463c7c0d386631e5a31c453c85db13bd069e6958a5118de57a20b8cd87002a0cfc10a84e3022e05041a081711a8e2f4459a8de32bd21ca43a88a750352510a0b8c4e302e2353457a8d3f023207140918a3503522e6c4118d2c82e305c45958fc502a105c60a78171034e044453541a7a09229aa0b8c14f093604647aa95e9034e1c9c39791b70de61e3c9f884f5281e12dc22e8045200a14a43ce86b6822f050408680151b0e0cfc1a08671022e347c6be8b051b12053c2718d732bd2046424d87270e5e46dc379878f27e2503c25b841101020f1c2268d68822f045c6c383411629045e1a0810d02e2362c1a0810d042a045c0b88d7b1b1e35bc1eb86318bde4dca0b8c341067e043408b8171002a361c0a084e31a3a053c3188a41022206ac0e2812311a23c0a318c341067e043410a811702e2138c68e814f1aee050467186530c62583439f8737211a2e92318c345022e19ac19f821509c60d0476d8d872d2e058468e810d02e2053c6718d77174a58ec2ea820d1ff60d2e331900082e318c458641178682050419f8117205a054208bc117299a1e443c486e10f4e28aca8e834b0f221bd4398902d230e0b7c0b88aea8697235c7e094cc828300546c3833f06820d2c2718141190632145618c8718d62814103c1ab2379050619f834b09c600546c38341110a05041034719829e1cea103cb7316d22dc44e889d72379050633582a9040e0504464420798ea06bc1038c6c82830aa40d483770ea21bbc0d48719197205048e747198352081c38c8c949193280c5078a0d035e053c1bb87510dde1cf43ca88c909c6282ca2f93f10a3e1044a0f88b70d024d441a2823d064122164428a9094530d1c9bb9678910b005456689b50362081c56248238bb63e8a36ccc851586053c63545d79fca52a4b3c410582c605848428105006202fc1ff84de869700546c3810d067e0d04338834b15aa323c66481af0bae1e9c2a88483193d175e63e8ad51982053c6478cc9035e1bbc39e87951fa63f94a2f8109196e175c667434b8682005428f866b021a361c6608cc90d020d1456a8c8f035e50e419f8c7d15aa053c39e8795063e0c8431b823d09f2104445b9351199d0856335834b042a099628f907d0cf908560868265067e0d2c63e82151b0e33040a78341191e005466481af10461b64a1c483d83360582411c66b068a41f433f46df8e7e1e2ca66434b86820434132834b1a4a08546c38d81029e19ac36f83452c1a1d046c7860b0cfa4f1c28f841128051b7e33f860b1b1d0d2e132810d067e1b7c4118a3d093e00546a8834b0cd631bc16d82bd28aa354a36fc34b002a04346c38265042a1b7c41e4851abc2232241ecb091bf5208e1a58015021a361c1328215067e208c6a88d491a8a06bc41e875106ee0aa45d0483d8f125332411c66b230e1c9c39791b724761bcc411814f0dbe37ea349d01b0d260dca411d60d1f4a0d146fd8de928ed0d2e00a810d1b0e) (ReplayFast.packedGroup 6 0xcf44d38e6b2baa508a58bd35f09f11a46a9d867e84831a44120864d1b2a30ac462c51b23051a4612084e30d221c146df8d5f162e36cc32e81af11893ad629e8eea9d6319ac33f4ea78c161a1274ec0af017e070274dc5450185052627881489d231a2c1c2825e9be70d5cb7b8d2e9bd314e430c86828dcf15143734de3ab565a5c0b24dbdab060f8a432c36710c91f56210884c8e374b84136469189c20906120871b0d22378c3ea8dbc9bc7090438d83550d22437476d838b067a1a2cb4b853d1bee18644068c2a9b431efc8cf46918d2236826ddc50102be0b4c77248c99f5a533200bc01711911b8600b86e09457005c5154af9802e2be2430c01710c112b600b84ac8ee7005c3b94887802e221a422c01710891d3e00b874e84bf005c12f4cb5802e32d2419c017106536de00b93a4925f005c4974543802e150a36dc0170db5080600b82008d33005c34c456b802e15aa6d5c0172ad5363e00b921e800b005c0024d87802e50c26bec0172c61027600b809c92bf005c4af4013802e004a6b9c0172dd535a600b9584921b005c4864d51802e4a726a7c0172081353600b96ac9a97005ca4c4d49802e5a2a6a3c017287d34fe00b95ee9a5f005cae84d25802e5772691c0172bcd348600b95d29a3f005cad44cf3802e56c2245c0170915335600b9594995f005c9e748e3802e238a2d5c0170b55326600b92c498eb005ca384c71802e5122637c01728b92fce00b8f38974f005c9f54a55802e4b524acc01722d91f0600b92d68187005c0614035802e00d2252c01709491c6e6d08d5f14aa1f0438d8db30d221a1c32482411856365449594110f121454a668daa8f7f04640898a068ec306a41bb471b89ca1a466df8c99244e2952303c5312c7a55bc28545ad8b7a137a2bcc345015115de9d4850a89e714f44d344d7802e1baca4c42419b2a09043a58dbc863f0d14b0642c989ae598214bc2592cf60a5c33f42c78b06572a120cda118560b1c12086491b2a0d044748d2f1b562c5c6d9820714a90b1e6d08d2f1b56357c64c8b1714aa06a47aa42419b4209046d58dbf1b7a32641638cf31cd6182c6dd958d14a90b1e64c865121762952120cda11b7a36ac6978dbf1abe09046dd8705109a104424d82c70a3e13cc82c8796858f182c342834519320b04637865c848336ac6978dbf093625642e8864f2936195c3e387890f2a090449f8607008e53dc5d384f88483193c24d949b0cae1f1c3e6873d0f121ec449f8047058e18d42bc8577079a2fcc3b080ed0e360c7c191834904810b1e3df85ad05920b1c1d3869098df1f1c39e831f174f053c58b4ba1ad4615a44264b3586820e8a529c6430cf617f24bfc24d2526027a4b0c3dd29a613224adc95b065e58fa4adc4210cf617fa4abc9450c822552194c0172dce15f443c832900c5255628a84210132597c285432981320f6c127832910c1253e2f7890a8be7144429886410a0e17cc440494b91ea191a499c1af14a523d600b92f49197182cb0d48818a6250ba43cc5150ce520261b186130cfd1f864bf95ad13390726305867c8263144c74e40a98a7a437202dc5150842251428584af02b9016629e82c31d3e182c4ce405785e65912013c0d1026100961978160802f005c2728058802f220402c87e10a3e255400b80a9004e543c02b88792b2200941c290dc80af198c02c402780b21f8428f80172ad2166200bc05900ae005c27181c8802f02a402c868d002e1464013894a80af24cc0f5805900b6015c27284e30fc2147c26f8499004e20244a788f51196045491994c5218525461d383ca908f0424ab1405992c2512c013805911ea194442380d91f7d2206013895680b302a41ab944b004e015c02c8309057a3efc4a8864f1102256a4a8d5d9108d009602d805900ae00941179033019e3af2012d0292126152c8484017802e00940fb80a90682005c01293cb0ce524cea8680a891a7145c97c46bf8806419a0e4c0a90616009c02d80570fc2147c26f8fab11ea3efca2584a72a3a254205bc4fd0d0102a605b9263015102e6289941681530164ac880b901520ae4a2580b71266015c15483170d7e234c0e48ef4965311541f84b0980ee01cc7c9452d8a5a26724aec1151f212206584895c84870afc1214095812a01a23a9c6890cfd02de5d08b29021202dc4b08fbf0ea641dc7d5475392663efc05b8961004e13844408753166a23d25d0c0b712c224cc0d280270ea62e8447a475380b2015c1839605068a009c02d805906e652fc3a985cf0f92172432d864f12b52e867df8b35a2921f443ab911106ee07ac150887896571314ac04b2980ae3bdca254b23a39e053c96686ec90f3016443c41c989c654c205bc0b901520ae449980b709ca512c4aa950f0fc2072428f9519208a54e2584c05b00b2160c582c60b0b992bee32383312cc11dce19e835527aa1dca57cd5d10db5203e407960922712bd632186450b92547caaa4aeb8bf6180414c966095d30a5c74c4aa78c163a82537c3d70a363bea43bc58103ae1662353c347211a1a9c57f4849909221da51cca3902d605a47944a398006059c7614a2b80f63f2a424c84902da059c75349d5a0da3bb49e98f849327005413a46d1a1320daa006ced7001a1b42489c07100ee3ac227fc647078313fc23883c091fb0cfc19948d188a6121c92f80869193)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc0cc8338a3cb0fa499385fa950b2a144e651dfab5a134c3524a3f947e412a88ac6452229474e2c4825784ae470a8a1d6e304d93b4e300916d0bf53a4e8a18d9a8847128c28991cd1d26108c7694d89835606a46c44a85950a06bc52551d18bba2a2a51fc403209924ce4998a3ea39b00c428984271d25291e5408a46a3931844aa750178316405a8e1c41f0c0146962389098911322248d24c6f80f201fc05380b518dd46f695b814ca373179c83551b387be45822b5c56b0b9910b62168031085d3c06836840520d13bc67788147028a3c028d8d2e308da3ae28d2c5831b55468e7f985c89b5740f46d58034a33f0fa4a7a898a88f7160c7ab43fd87fa11ea8ccc03107c9464e2418bbe9fc711a424a47bdaa2e1ef2754cd2f1fc52126424822f1d5146362468c0494bf120c52f5189ac8a1be4b11518580a60f8a8bcc51b089945d62ab8d1f26a145c68578405216545b614c8250a2cb17f42ff807f11e9458634e824082430144090515f80a20f922b0c5612605454e1ef8c66a29f031c0678ebea1f343e4828514b815a02f40e1512188d2053288cc03b0072000a407c0cf03751a7634e880e980b30142068409220d41ae835911898cf319caa0954ca233445c202910ea22b190c1e246078a22181a4bbc5e512ed43e6204904aa1ab053c80a4e9b852618626c1d5a3060933a68bf9064980b445c2059102971b24347df47a58f4a195a450cef910020f5c28d88a121de012c00b96df012202bc06f843123492c2e7d68511022e14c4440857708e610ac3038ae78062057208bc361022d2a9603e80792961292677c83d72dbe07d400b4a27acf62ba433f49fd868e471a469c3d701711a8682c86a1144e2e34674865d0fa21d5c3e3872915ce1d8486a88b68d432a944fe8aa51492279482c86510cae1f1439987c70e52234c51d83470d4222da469caa51396416432886570f8e1ca44698a712c1e22da469c33f0c9a234c82c86510cae1f1c3948655062a2a9452489e5116e465c0f587d10eae2a0c0e28e9a954b2a9482c86510cae1f1c3948c04954b2c2c00a90590ca2195c3e887570f8e1ca445b949d1dde2a9492b864d2886234c5414b0ba0b2194432b87c70e52360c58550d5822208d416f4c1d83563072816c57b1ead1a8632891970d4208b4a264fb984e6435413a4575a05a15d274dc377054208b413696452065322e1068c8a9b43151c74d47bf8f7e36845624c05980a22da6c1d49d116d271e4e390f91f72360a299ce9728a5110e288853286bf0d7c2214df386aa37ca353c64f0d4d1a660158698a08b115c88a41b981ae06e2012c199004925fe19f897e883b145420e4fad8d123eb2741c57f2089244e039891295d30cac57444a389463a0a6fbc4c302450fe61fc85fc823b0c2c08e4d51814e35422d8c0d10b612cbe05e8df68f3f061c3cf47ed8bca1fb2147c28f165d036632880d88d33007434c40d581aa5c9a003c181000d44560c095f6a1fb1034b6641b9830206e26b9d2e91ae5351e9ea8d46938f2c1c4e381b1167d30166028abaa1eb441c8878401222d3e7e00f808f00a243ba295c52b085602fc0948f9ea0eb191483a963ca1db185457c4c6f892a11221b1c36506c631ba86bd3650a8a34ba868c3550d21430e64c8332a177196c85f87c705421bbc8cc8274a13b17442ef8aa2a12b14043234fe3a77a0e7a783c1ab0aa51b46235846d0da13ae69bd940725c5067e6828c6322aa2b8a0cec19f033a1a02689c6510c9e344a57ac63f15e93aa67838ea91d723f8a632c65118c914ce0de8532a12702b40e1508d82023412782c5111e093f2e7e5826ca11304648f750879c1e09d2841c5d11631420608085d119e941f632685171e1141ee06d8270a0f30c4c3b950758a621a4c40a4dbb833636ea835c40d080e442a29fc49f0a26141c2868f750a7e241a82cc5dd0bbe2ee2829c64b11d141269bd8535197e34ba782c6410a623c14440504587a6165a820d62326a240be3088428844b524c1124121a61e0482815cd3f037e0d041cf500d806a2434a744b798bbe2de2802d17309b20c225d5c5df1755267629e85131339040608087e29fbb0f547ee4fb187ae165a080d0050bba177c761864b0af656245d6864b0042173c1ed83d31f6233540808e8117714016761857b0b9e165a800c53d27713fde2568506891312242b94b798ba22de25d5c5d117553fc62c988869fd302b49f14225844a0a3c1364fe7815a4da23f1c5dd0fc50de61bc933a9fbb15ec1ee8f589d3b3a742b945338a6615ca7ebc64b0afa56227e9c9d70aa6278209bd493026d3f4609d830895032d040d481af15013f2e89b82709f830f747dfccd51ead3ebe3218fae9f6300842e788e38b3a0f4c4714fafaa3616627d6c3690a721a027d5c5110ce53e96adf96649f47127c26f4f9f8d4a11c4295425584aa17fa7c9c4d3061114ae25085130a553e3e9db96f09eeb193425086469eb319342528d689e730d9c0614f37809209d21aec35d06be030a795c01504e53bee136879d04e1170632085c109bd3bd64d384791cd5055e1a981569dd7087c2e44ee58c2e18540614ed784fa008a762c0f506093b0e32a87049d8333544434dab895236aa75ec37f03dd36fe0f5920e9b67109c2fd44438596067c0cd84430611365684283089abf0ef48bc4c2b86aa) (q (ReplayFast.packedGroup 6 0x39ac4d3895f05960cd2124c34104e601f42bd859b0c963f341ea824919aa37947cd948b097e2a62428d30f10a12e0e430860f02161a2c1ab8e6b052654ea56ed45b07c20edc1d991231f3659ec2e64861821621842bd860f0c9621a41a0826d04ea166ca61804d15ba2c7e1ea8cd5223909261248f5895bb516c1f08fe9076e448a295c52b017107a616681e890d3183c61a48618c1e042c32a8add068209b4434834110c12c162f7859895bb183c08586550bde1a2c1ab8e6b0d220a743308b5695630d4cad248698bde436cadd8fe890c309d4a11824905c60cf443483530596192c1128d9510c2013486d452d8a2214b2307c10b2dce155c2be860f07aa3f0254cc38726fa0c02307ca1b0aae183c085857d07ba5b9c1ea8fbe8c1f042cb73860f135f1a3c1ab8e6b1dea3eb4815924e911f0d5c36d460f8d1e155c48186550c1e19c419e860d0aae466cadc8ecd1d55183e32585571206195494c888f0c1b15f42f7945b2526183430794ed04a21802447c64b02161fe6615916e8e37192c8c14625858a0c8a27fc6e7249107be08c89af1f2a195a085c1ef19fe07bc0858dc5252e194432b87c70e5213fc0f7960f164913fe0f788b6875f0464aa4960e83df195448185ef0216223c0f783af0c96234c325851d23050ebe0f7810b1206462432a85ef111e494428e871a83df195448185ef0aae042c8cd945b111e192c34781ef22ee0b5427f41ef911e36cc085c9f3111e0d0432a90db07ba450cb2284e1091a07bc08592970cba1f1c3e787290f560ebc67d8ceb15ba120c67f824d19b218943fc924c875f27cc44783410caa436c1ee91432c8a13840f7810b075e0afc94b865d0f8e1cf41a0865521b60f748a1823d0c962a645878d99120609342f78d270646053c4698d9295334a5c32e87c70e52465c32a90db091a192c2418235045e42cc55890a68ff3154c0b68235045e3b54b7090a6875f07bc15f92970cba1f1c39e89f3111e0d0432a90db07ba450c2708b1f1ba608f43258903049a17bc69b8323029e234c6e441ef98b627cc44783410caa436c1ee91432c8a0f1c270848d03de4a5c32886570f9e1eac0858c9128761ce409685530a3e0fac0d283af0bde163c58288b683df1384651410b970627cc5b7917509c2223c0f782af252e194432b87cf0f561f1c39482bf091a12c43258eef175a2a645e184832bb2042c2ab85530ff24f8c5588ee083df4a5c328865716de27cc8ba888f068209b411e87cf0f561f1c39e8729057e3bbc5e18bad1532120c0f78553172a059c191517589c22efa558c4c126f914ae10c852a8e37192c345935b0e3527ce5f380d9956227cc06c8bfa9b67155c8cd945b0afa192c9aa91750e35223e32a86a1111e36cc2ab801507ae414c27451bb867e09341fc44ad884202641258035095a46ec9f252a58a72030a91bd6db10251c8e13e836f0e4536ce3508557111e36cc8bbd6e5009a0fca6d9d2ab1b661a842ab857d0c96516c8cd917585aa520a6d9c88f0d424aac8ba84a10afa3f3432592870c1648dc8bb824b1b66040cb1c51758d42223c2be8fcd2dca2554955488f8d4245d44819189111e49463259287094e14f48bb8ea706564942447c6a10aae4aac8ba88e712060acc8c48655061e0f1c94b95050cba1f1c3c492a5111e2d62955d1750d42240c8c492a78afa4a84582488f927e223c5b952a5953a24fc54d52a3955e2fe4b078be4a2eb1a848b2c9030caa17ba38dc5570afa516c8cd92930c26459412891748437524c10d871aa54316dc2b4898aa53b450c20a80ad04b136566ca94fc9fd337947f48258a5331a3c7d552978b9e240c82c47b983161ee2949d6231316094406094eca4c752d49ce916096cb092c1fc490da4c62d92430c90d10c14a4633f868109961a5a947d5a5051a57e226cd58709b20c22946c07d00f2029c05994b6a51302f41b48690a50f182cb115285adce493a940c3691e71156e2ad848b06ce205284ac583212a3a9a93fc3e929ea17fa2d6c6410b5a1a12939cb2115a62982931c2a9184545de2c1860b1d0245dc2e6525f9d76057a92ec3d321b5494e8b9939a8d375aac753860b0d354946b55965b1d4d493e3098611018549266d08d4aa48b522c14b523f8d160d64af5523d86fe1a4291bc60b245b5914b57522993ae4152912c32327e2488e11e921b88224d4285fc64f217d234e305884d2436460a39dc1af0e75228646988a0a443089c8c488769b1738145a481af1b15487e3b486a4a43713ec84c521786b6057290ac5cf26e641626f4c68b017a02fc1ad8de899a7334ca3450bf855242fa1b5c6890c165abc0e48753048e0daa5a2cb451d0113fe2c181c909fe21328b5c48b22d5483e1ed859aa41700740485207a81a18628dcd1b9048147f6239867ca3e718042fd861328d147a682083b526a140be817860086d714e41b543b9a66a0ee42c65165803e0074309861104a210a430044d9895613649238680a1df05840cc819b0d01429630885fa9ee75b9402483f294bf297c526405fa1de012402f8091088e02bc85242b5807a0ad212bc8f504ae00d26d9d16500fa23d46d98034956f06c455b4d89890653da5a2ced92d552c363498ea692ab144c75a45f38a6217cc4aa8814956f06a455b4a4b9b12292c0d88b449497292c6c48b0c8d7f3dcc20486bea3cf) (ReplayFast.packedGroup 6 0x190c04f42dd8582053c16e86df08220c8c11e9350a01344b47ab42dd8232053c16e900927e13b3e32589570afa09347e78dd3195e266c75d914d0c8d38ce3259150976f00540a682748197032c0d3461b97724bf45db85ef0be25aac426860b175a415c7198ecf21b610cc30d90509d9f51ac30e903e9c674bf45db85ef11962d525dbd2fd1776415482c8bb70e0a182c7194bb7a5fa2eec7678bb6a5fb2a5c4ec84e325fa2eba7cdcf9b1dd14bf608981231e3d4bee987944e9d9f173c080905917b64a5c7168e3326e640cc99385a5209938ce82a90571d9e4dcc4c583b51206588c0ec80530afa41540108e331a9e51aa767c621207d114e2299162865b0cb4a1e44618da61d942308ecf04d140e601f80692d72033c81c4435886a19ca97ac2a913dd4bc60c9819521b94bbe1238272a5d33ee49bf826ca0bb101c82e52a981824aa28ccc01b23314b96a708428a5c30a4476d52dd976a58ec76d4f9d9e52050c7ce4f219e4206ac0d48d5ca5af28e42028eaea5ab21cc6a44ec58432047c66a8ec4a5a7307ca978c46a59b0f5c2ce43d59df20f528c8d191259319a4a4b52c7a15e118485a52078bca19927f7c2a916bd3c460d785529d67481c9794a3994723fbc51c8eb31e214b16ad1958f1db54afe2ab8fb8a57b524cad18332a56f192c1e983db0b1e3b0295ac341070a41ea471d5bb006a07d4471495f99aa257c01a52af83ea0f7486d49d593aa3f7a956c58103e6166a83dd07b1f954aae8b9902aa53b145487552998c9615f47e784ac963f192c2c78b1ea0430b3c810455b8ab6573a949c1eb0aad4476345911ca4e71284939528987ae436a939c64d24d64c4a92fc053006949462be950a826f075c09b4eab8942144c2be8f751d56258466a524b8b2e16640298886a3fb0f4c1ed8cd4963f0f7458f51af867e4c2a0bbd1af02ed479e6f8811916950c7e0a5831ea39b30fc08c8abca387182c16340e7811a039a447c341111d3e963248fa5060d46262679352a2eb053c6605143829e583288ece6b06ae3bd494486911d36424c1cc50bb859e570a08ec2cb06a60cf408e50a78432128a217d4e1085d107e138827503b22ac21e2c58307f6107c1e883c4a12b0b2c9fe508d8596405c19f927106c21a42815d48b2285405e165836127f93fde6d089a684ab106c12a4ff58bce1a722adcfad0ab53fa600c802d07ca57227e1c51b1ba60f4420f8261089914be28c95c70a5e030a736c3611cd93f0632288869f7f107c01a4f9ba4ce392a7cac4a11f1b1504aeb4f3988d24192252c4a51295061e10091fc8307060c80b8f8c8307060c0c38fc29d87372c3a74dd7840a17f412780349b9700cc7fa43f3ad5659147404363867e09341f9808f011a374c03c8caf1a8e479c1b1924f083617fa6e1c64d118935ae1aa8d92987b1a3c8e4904892ff2aec0f78c3c92af108404f897f0c82255a590c03102bd21860858dd9021632947618b211bae373c6b68d6b22aa370c4308dcb194a2c846198b951a7212dc5304ec382163b0c0858d6d1ad62c846eb8dcf19fa1a848aa8dc3035e576c1a38d39172a30ca6ebc10b194a375c0858101164213840f78dc29baf042c6528d6d16421a8467e86551e7234dc6eb82429e7304642708dc28faf0b443eb45378d1214da586c015068521a64348fb88a6f3eb4927867d0cfe14dc79c486190c214f4b1c8b0d08f50dae465836a9ee7147c1a28ea69eb3507c7b34ed5a0ee4232766c64f0ca22b923ebc58b0fad3aae25091cc944f079451345db8462176a0f4c58703d1110e34784429ba716248e14d51814e40aa194c64b06512a0628d8d5094a70db4540495b8656294a4abc95b12ad176e22a85da8dbf046436f4ae795ce449a6b6c10b1d8635b20dcc527037136ce34591c89adb35b4085882b134e147c9398dce9adb042c5e08d6d021637641a0868b021632946d98b832d1a34e44b58b2119fa372cb3b814f0f8e492c39e834527f25a5c8e4823d1b8b34fc1364db38d160d546ec8d93901a1a025bec2bf05822df26b6c10b186534de30592e28ea7182c3a94c2ba44e37b25cac24d2dca45dc7b9801b003e02e45ca864324be266a5cac09f103e10a25c1cb2122aa370a56ec5df16bd2396720822f1c9d183614f839e8a175bbca70424980f601fc285410b84920f54306928d0af6166c085864b11ca3f3458f48e587aa15ec306859b0492042c3258b8315ba15ec2cd919b0c165aa442688e5283a00545ca8275255253b25cac60b0586129c29e86691d4e51e42844add802a516c7dc804d15ba450a5c1c3d50af618342cd810b0492192c165833f272601341398275048a0ae4055930b29060b2c8a694548c1b1834085860f18692536633894c8c1b30d42ab83d51206042c32a945b0af6192c30596a9109a0ed4b1a866b170618348d4853d0d092e0e1658361212a4c2a54ccd1f1fed257e09d87a28437086c11248d1819a2342434c0492539218628989550a7a400493e94a121410f5608583d50c1e13841248c35116e377400a864f150629946b68b25022242ea307d6e70aae3f5c12c452d82322bf21ead29722ca0f5225cc5111d3e14b2107c4b9127e083c10989c287ab371445b81ef16490cd68f284de84b30f741ea8b8c84932184307810b170615ec4348341055e0ab42cd93e304e601f4124945b04b2))) (q (ReplayFast.packedGroup 6 0x82631190a283cf134406ad1710197031472480e501be038c8518ed1206601c401c80cb0f7e1b1c034881320e615ac74480d5215e22fc3d9859507da1ae42f8909f09ce09e4858845b0d89035610490b901ca428c06f8ed101961efc4098e8901c640cc2b586c720e6392426885b70aba42d426a83e90bde0e941df8fa92162138c22e92fb08263d047b487788197037c768803900e2038c81980e5214602ac0538e490ef6051c3ac8f4101ea135426984cf215e4b1c85a8181148e0a9435586af0eca0354065935907e242ac84f90ad074a46240f380510069291e07190330ef6051c7a088e589aa03d4446cb2b117d0a9607280c5014e01aca82874f074a0a94900420981be3b4401c80e3018a082444690b511ca22fc3df80691357134c3bd48e5911a234626890b4911b038c819818101be3b4423280e5214609fc10493c321591f7626a877a8f7f1ab435c80df0f3f3b4401c80c5010d08260719033041215ae0c0817d216a118e2698fa884130824857846301ca428c13f860501be3b4401c807101c640cc06280ab1efa1b1435786b90ad64834033877b0eb23d0409d8b2a8ad7037c76880e32066039485180a71d1254142ca80530f3e00c42b585ea8f3f1f747898f4084130394851827f01be3b4401c807101c640cc06280a71c920ecc26884d5099a42d47d4877b08ca060490682092a0a03a48b9925e8eb742cc8b8840922b242b23acd0330ef6051c8f68f408e3b21dc3ad46ff94d606bc4e046659c4a19ca2cec59d0bc71d2c29d853d1d650f4ea2d92ac865307ac94b406380c60ca41e992990685169e3358b0d0a7a46aa2cec649093a15ec8fe948288970d6cb4b428f821229bc92c41f18f7e293c58881111925017648192cd24b201720e7ca9b16e204444ee405d8b3a169c48195bb0c9601741a086730bc6111415690d11bc9017696681230b32190c2ce85a7120656ec325805d067e504495e8e330bc610fc3e18a83089501763258e830b32169c2ce81cf259a048c1e3864112061994170871d0eb2169c48195bb1e7a0a3c02e41cf87fe005495485e280bb3cf401e8f7b258a3d240e781f10dfe481402e91e31f1259ec7a7428f846a08bc7ad828f1e911d663ac85e10baa22346d18d310176326a3acc75911a21e7c5e685d3175d234654b85d315451e7e05d88b68eb32e4c2e98b9e8e3b4a342ce83db0b3219042d38e832b76192c18b895e8ccb58bc18686a11d9219945ee46df94a6291a225cf171e523c64796840d0895178e339844504e912deaf48727236e48ec9f8922327f10d1e62883471aaa26ac6ef8e0d1d9e38221a3c6df1b1a12dc68c834719a22d2c2f18e07035e1cec1b9814b029e1d443aa8e010e521eac8c3921f23cd178e5a586df1b1a12dc68c834719a2178c7f2814b029e380429886a50eb237c225bce0d096e0d145a58cd10e3a178c8a18e00896f12dc6688b4b0bc64fe40a78e010e3b314418c89ab1c12377c20e92988bc7334439f91ad230e49346ef810923ce07ac77c8e08896f1b7c6c68cd1047a12dc5a5937b1c0e06bc2f18ddf0296053c38e8e00896f0c6c36f8d8d19a20c644d58b4b26f6381c0d7887b1be212dc7008eab1c1112de66886df1b1a12dc5464759abd21c9c91d960d0296053cadc8e008dbf377c3ac86df1aaa31444d58e091c1a15f47e793fd049a374c65747598dbe0d546aa46df96963144704864b06821a2c6688e0d1bbe15f443c84f51c0237c40a782dd0dbe4fe40f5823d07f30fe42ab4177822252740d581768e8f08f490d84f889cf10cc24684e707bd19de2ca83de8be716e414e94888b8b445ca30911311a23b8a297c5f30a621464344863d0cde1424440868103320a7c297848b011a3e5cae780e104e10ea61d485c50eb20212083c6410c86041a135c51504d512ee25d83e4872b01d49b5434f9e02101c2069066869b13c43cf428782d23b8a116d423049e5a7c116857d0c960cf416592bd22de0d4c1848647032e520c8a6422da4ba040419e969f263a5b3c08e85e903f208b47209420845b5a7c19e9423049e0b2c95e835306124c7492e96cf03f20474b4f85e9069e19dc19e86730202508c12782cb257a0d4c18c836d05c2518c9be8395045a42f4854903b279a1d1c357834c845b0404170828721d2416c11692050d560d365a086c6850f0404170828711ca0d340c6817f09a641ba472c1f905c21d1c38486612ae50d3e92e8101067a508c12782cb2d3e4af41a982e11cd2393c143834f0e8e1c244729572869f04041a98e6906320db4170834ea4bb5b3c08e925d0c96313a98ec66d24bb5b3c3fc51bb9ada2f728bbc65524ba042a806c64b201902662be824d0aae46ec04c9176a633071478f53158716417c34386491d364c4626887ec9d370d5419e8d930cfe417c9868e9b015a45741cf530d9b261a42984c11512563fbe39487891fdd48ce08881ab2bc53fbe16d863724653ac698083611d61307e7f78c1e90cb1bac7d6886501854c1e3228c6705e2137a981c1f503e600d288cd11900d11f9e0ed87e680db033c03652ff81b644da57ac29d2cca1a5c2dc82ef15e94bf603b845b245d08b613d822d2ae544b620086bb0ebe0e9c1e64d85839e5a1c11696c896832ae40d58c4694a72d0452981ab1b094176029804d1f71415e205905c9ad71a2c6b5503f9336) (q (ReplayFast.packedGroup 6 0x48ac9ac408580e20b9c85c808505161a7a036c0251da206944d581471e821dec07a80cf2b5a13547fd90af258e05a44468007800e00e49ee9358804b06940a38f410092462c3bd4001814e02ac0439033024e3b4400081470eb23d040248ec48003049c76880dd2146084485a80872066060406590b30a96009422b800101aa031405581a7213e0554130950500da1c8c35586b121561bf419681bb1ff60a9c36b41a78302152c22b8e8d034e1bf435781bb055201b20aac1271da203748518211216a021c8198181019642cc2a584570002190c32280c5015a39240f2825115f60cac7fd90ab00e60dbc8fa4127842242d40439033019642cc2a58416810f021c35d80ab015a02bc5d3879e810f021c7a080ab015a02bc5d38ed1042242d406a86af1cfe050c7d484d5215e07ec2734087815602b40578ba71da200e407080010c8a035406590b3014e392407c8127010e076c3a783a502aa3adc0fe8595215a4eacb2483cc82ab02ac05680af174e3b4406a8f9a810f02ac05680af174e3b4401c80e101aa0314a828e4b0d5a1ae4043412781c202ac05680af174e3b4406a80cb2166013c0289505215a392c93393aa804b0844000864509d600940aa8ffb0a1219c428a81b91da205a40b590331e820384093804f2a0a09d45ab4127800213ac01281551ff606e4768816b1e8203e410886a5024d06e6108800109d605543528ffb004a036c81981671e8203e4a934155819642cc10890b508ae000405581030d26057485583310596063484f81551da2037406d90a320663a342a5836f0dfa1d6440741558002040c055815d06621a4c8558283042242d40c680cb2166084485a8457018a55d2012c0cb2166084485a80c503723b44038802520660384851803905f607ec857852709aa3ea435e81551ff615ac04290ab1dae1ada35ec0390d7915ae34980008a4f08440fd90af216a062c1dfc4d51f510bee0dc8ed1042215aa012c211216a060406590b30a9606940dc8ed1018a0bec0db877b09aa009485742fb842242d40c080cb2166152c22b85268373032c8598211216a115c00080ab01ba036c85190330a9606041df82fb21560dbc0dc42fb81fe0bec09f43bf819642cc10890b501b640cc2a580dd2146035406280af1f521dec38986fb0dee1abc2309039077e42bc31190ad22b216dc85c4211819642cc10890ad0eb65ae435587651d0e0fda3adc4d3042242b406590b309a242bc74387670d7202bc05580ad0ef62e9c366cee91da1084606590b3042211541fbc4d1215d0efe06a8e7f00da3b4406e8eb68423000406590b30156084426884d3215e3ea41fb8f7f22f60efa1fbc00102863d0407c8b2a877f4c6ca228ffa842342ac05380af015a08448198c75214609f41df8ed1007201c400080d5018a134426990af1f52062400686cd253e050c3b795051e8258a40ed80f91afa42c2108c0cb042242ca1dfc0cb2166036c819821189a20fdc85740018eb63b4406590b3077e42bc00080d5015e02b40538775206631d48518211056a1dfc3bc90ac8eff032c8598ee90d7648ac74342b5a14641cc15a926700851de62ca82408eeb032c1fb90b28eb7032c8598001077e42bc06d903307ef134c3d68fa8877f1344000c0cb216602bc72490b50002152c81980e1214607ec8578211063b13346af4211819642cc31590b683f742d405580ad015e032c859854b20662e9c76880e12146115c06a8ee90d7648ac3578413056a3a1c1fb90ad0b3e16542f54001a16a00042738ed0804b032c859845701aa03147b881a501aa032c859922b0d5e39fc3bd81471e8203d47438007965642b2000c001215e42d400390b1075a032c85990b501aa07ec01290ac83f700fc22982110f01009685883ad01b640cc0c080dd2146032c859845701aa0314012909f23fe069a012c04d2162037406590b3015a009415a826127ee07ec2ca959a856b541415a9072804b0eb406590b308ae0354a9e4007819642cc22b80d5018a0c7406590b308ae0354062848701b640cc06590b308ae03543c0877d245600944cb8006804b037485180af1c9209fc13c90b9213e17dc01294e10855009606e90a304f2427c13f90b901961d6c8594001819642cc85a84570002009485883bb0ad63b4406e90a304fe09e41df90b9213e1e0438686af0eb7023421d8c8d215a541410e456ba16a139e06590b3082f115c77486c10f0a0efa18ec6b50f0a121a012c0cb2166115c06a83bf0f021dfc3578777004a428c06e80e11da21f7473f402581aa032c859827d04fe09e485590b9213e0c747688025215a0bf42094025882e13ac27880251ff5104e7448e4a863b427c15080d5019642cc72480db20660c7485b8eb71d163274033877b20e63d041308cac863b42e406590b305fa5d548564001819642cc85a8457063a3b4406d83bf2066032c85980d5018a1f7400043bf81aa032c85980c5090d00063c0877d0d5e001c0008068863b032c85990b508ae0354062807109aa3ea40c58775262d0a9685186232171035606590b301aa103485b41e78c56428a06ac0d5019602bc0f385b70eb5079e06a80cb216603140578e4903ce42d415290ad063a13547d4818b077e428c06e80e11da240cc3bd854b07da3d04262812087db05b48fb856e877f42e4065862321650a9606584092165) (ReplayFast.packedGroup 6 0x42b40068ffb00e605ec05e800b00c201fc000827701860684855828b050609f485c90a30bee09749058252817b100422a83a701ae011c1c9400d80160184041843721660044856840108aa004c81980d700fe001c000819b018609dc2698fa902fa0032005c083086e42cc00890ad08021154009903301ae002c85a4061810610dc8598011215a100422a80132066035c01f8f41000e11c420c90b500c206042a581b7090e059c3be8ffb08c242147d440a5a2fa15ba041c1930105018603086f6802700040098ed10106119c21b856d0925020e04190b2814313ac2184025817a42cc0698001014242ac0c480a5004a3264b91909e814b42dc0f390b2814342dc859829f0149020e00890ad000e018435596b880c3004485687650da63a1c03090ae802702040388011215a00fc7a080070002031c009816b1ff6020c23783bb09a2135451590b51f5209dc01180eb031645ec8f886b108ca4a0c85c855d216d020e00890ad007e3d0400390af117e446435587650da64d6405092c708fe118a009c0c7007e3d0400890ad008e001c0098039917e020a009c03f1e82004485680470071004600980111da102269688068808342cc066803f1e820104003808901061aec8b8921d00c3134401190b48073134485a9389004700fc7a0800709aa061a009c43b009a0ed400382bb2da20182008c03f1e82001c00880d509a2135485a8fa9031611fc8bd86b11cfd004600890b30866064a008c0cd034e00fc7a08041000e01a435686b9002640cc00893751ff5004e01f8f4102da00e2008d0af034e0334003803f1e82010403484550d561d941f8801103823ea40cb84d3216a01c403f8001038611cc061801304ee008c85541c3800e00fc7a08041019a01a435580712172070c855828b0045070e9b782088383001c7bf917b00fe00fc7a080010f5a5aec1349033215642d4100895905220a920d3c47d22e1035626890b5034e11bc00080d50ad213ac0e082172165070601f8f41000e000422b84d51f521ee424281b927c63b4206ac46f086610ec8598ed1019a115c0dc80d51f5106e6038803f1e82001c00080eb031647c423f82770daa28ac35c8f132065069e268803f1e8200ec0038ffb034e10cc21d90b301aa3b4406693051f51069e1f483b5000215a4adc86a526860f841ef90b300a6591c0858e928327119c0008490831f00fc7a084371e263b420c3d62b1f51061627894ea82ab0084000862b0c3e428c44590b882535ae494a8452810f05a41d4403f810e00fa074c479018500e606b800700724ae2042c933137900fe01f812280c3297c859403f80c242cc26290ad081212c4003803f2d721ab43ae83ce80c312c400384c5215a00fc0308f39215e22fc4a887630d6a39fc0348ed101a24e8c8514061a15a000481980611fc622fa030c0cf007e001c03486ab0d5a1b4c3ae8951079642bc00884d50f763ea2003c0072066000403090b30ada14a40e1406180c2001c8198001010a159c0e1408580c202140039033032606440748fa9038a050c1d093991e8101860008007206604a40748061038103a6003903303223ea40a18f41010f138409140618252152407490af08aa021423e8007206645c4069806123f6013424390ad010e1e02030ce490002001c8198129037a0182094c007206600040e181911f5207140428e4902863d048c1921081d3021423e800720660004724812901d23d04228804924224bb40aa83bb07d210f42378061031e52042c1966282ab012422892eb088d04a63c68f4101d3050c1df40a58c3e42e2042c0a5215a02147d481430f1a3d02065c0010385021626a8ed1000e40cc0c8812923da3d0402095ad1ff605ac065813f00520094066847d215e021485891712d7d02160039033032247b47a080412b5a3fec0b5813f01d200c400d802f0002055485581851f06427c0428cb5038105560c8813f00520a445f98f6d0d12061a094ced1014a42b406581291e8242ec1708007206606440008e492586070427284e106da0e14a31903121564eb40808ffb216e05ac86c909f0d9e1c2c4304129814a0314856412792e23b0a06ac4d522e1032e05290ad21463b4423e86230c5642e485b82fd215e45c40658fa902863d043ef85950569032e0039033000206440e180c51e8213840f840c581ea2caa052c4091da20f1c23e80072066029406580b326de031493040cb800e40cc0128e4927561b043c291630a921f0c1cb838f258606447d481431e8237dc33940c5a15601ec03e807f2de63fec84f84490e2d029676880c50ebe3b4405280c58d763ba2052d0a3008a48ac35784131d0e42bc31190b90aba0e941e6406d89aa42ba012c45908ae42e469090b4801715c47434007834a1dec26a81a5028e3d043bd80f5019e42bc0038ffb024612c426290ad117e0e9c08f80491da205a43a24007834a26ac9638007216a06040a38f410ef603d4067800100f6065cad6885700163b44038802503564214a3c84eb213e029429282850f4242e43c192f7216645c4243400b80f604a4005835d0a761052012d0af0072009485888e52d790096038819701ea000459588e5215a4d643b3922b0d7248bc7a382771b1e42ca003c1a51356051c7a0877b01ea0094768806d0596239426a90af258e001c9db8ffa800f033c0b48006810f)))) (q (q (ReplayFast.packedGroup 6 0x414c7f08a0e841313d428d8ba91491080643b92c483f71a1c892836105963e4a0f3c6630001076e18681c3a5ba032a0e0c68724860d8416584d881ab274406a8a00837717544e841b9802a27a20dbc519282106d62ee8a06836759148ed826c834f2b9c9d4419786260bb493a41939be64dea0c8c04f2cd1063e4928840831b56bc2cc4187a0320a1c82a4185859636520c0c18123424e3a0c0d38f22b60ec20bec229292649020bdd1a124da26420b6c14f096d059e26993b282ab19bc31f8338825306fc0de923f0dd6030a083d1e9242903f6089811118b903b60d996170aa503ae0a792cb035e4fcc290852306e60ddc1a493c281af1e5c39f9224818f1a2c325860b247e031c0e440d58626032a066c57d013e07cc0fa96e9084e00d2065c20d0001031e94382c9058d02f632085930991025e05e8bef194a22dc6588097202e232c4ab8c651976507c8ea4097817a31dc6528cb1116e284456780c7012e57b43a58cba818f2b3ca0f88e114221d2c65d8a7f187a330a05ecb83018e033406580bd202e0d8c0f59111144a489c68240cd98562a22065d41f0fea3b5440140c793f6489c61d40bd946e489c6a040a58c9e1e942d74097991235d49138a44812b01f403f860081130c2c4474083a28a3994136406d979229ac0328d9e80d31274b2387ed00a64cda030c1f5201900e660f803905660c5c2f890e4807f1464430403995ba313a012c53111020a7c40a40239e6a08d47a84013a1ae4262006d0cd228216a489c400ba19e169489d40078162066c08380348003009485a800b215a004c0069033000e0004011917b0d625ae48598469251500962688012801700fc7a08013001a40cc00590b100ee001c000802505fa42e422f80392166034c26884d5216a3ea401180eb03161b5490e93a729220e5435c827704fe42ac84f90a3070a0ac412e86cc8073004c00084690922000400980691da211a400590b1004a0bf485c845f007e3d0421f80391f52137426d90b50a0e12542a48061210a3fea030c0ed02d60d3201cc001002601a47688469001642c401282fd2172117c01c80c7007e3d0401d8007031606e423f8ffb0daa05ac95840258026002c858803f1e82000401290b308d201847d480691da2031c26890b508ba062c01181b90daa3fec372818480d31104a3640618026456c23490b7004200fc7a0803b001a40cc00590b100ee001c000819109ba01b438a90b504ee117403090ab031a1a1404e90a31d6e03449064061802611a485b8021001a40cc00092f717e6171c75b85831771009685b8013001a40cc0128fa903220552012c007216e103401f8f410076034c03486ab0da61abc23e802100260034819800108fe4c6c0c58ffb216a11d40128a2a802742bc00590b1007e3d040038013216645c401d80d30111004e00690330ada003481980130322032a020c32f2b49004e7d490af001642c401f8f41000e00ec00980412c51004e01f8f411f5203ac00590b1215e0eb422d800722e2004c85a82690fca1b52020c76b0ede45ec35a809508fd00462b19592801b003402090b30a96035c00590b108ba060403b803f1e82001c041922f0d8a4cbc90c81671ff602940208061215a42cc06b800b2162003422e818100ee00fc7a080070766004443a8fa88023000402080111da20184856804d012201e407e9085276e00d46b98319065e0734932909e8107020c7d4809709aa029602090af22e2002c85883ad2456010459490b2812f01040088ed100c242b40268079001a42cc2a580d70302147c005803f1e82001c00086fb036e06ec0b382a70122208c7fd90a304ba099c07e908515325404283408384ee010400690b30a96035c0c080070002020c8518097243a1bec8f54097807e15bc7a04083807e3d04075800d008242cc2a580d70302001c15381bb0df64874134406180820034859854b001642c400381288083010403090af117e020a030c061001642c4006845d030201dc011917b019e4b6a041c061001a060400590b1019e5bf497e4061812e00fc7a08041215a011c00590b1000e01847d484d5215e22fc0444061807e3d042b7917b0d62487437d809704ee00fc7a08041215a011c0068181000e00040348067117e11a424a8549010606ea020c00d030200fc7a08007008202947d4856f243a45ec37d86b1017a09dc04b81b506da018403340bd801a02947d4803f1e8203ac00590b108ba060403b8007019e47c2052c0a51ff602f42759084817b135485780a51ff602f400590b1019e003422e818100ee1b143bb8f30817b03f40cb807b000209dc061846d21720a2c14290ab28f2427a036c40700d90296067803f1e82010400590b1001a11740c08077000e13c439b8e350dd21b8c96d86f704ee06d4041c36d00c30a8c9c390a2808300fc7a0816d1c1e3b42006d0b509a200348b88039a16a004e000846b2659003600690b4802300fc7a0816d0081003626890af001642c401f8f4109a658a40528fa88017002c00688d08017002c7688013206600fc7a0816d002242b402380070071003600990330302002c768803f1e8205b402084670192001c00084d500463ea436a83ed0d7215240c7848e8017020c21b90b3002640cc00690b5001642bc01186dd0e9a4112006c3f70017004c8198083086e42cc01f8f410022) (q (ReplayFast.packedGroup 6 0x1974328810113a50ec675183ad87ae3bca1d3c9e713ba03548aa89b084cb415c13243a591e23bba066d6e701990e5e37c871c872b0edc25d434d893e0f1205fc0bf06990ce62508338864f1a3c193401181c600421c9c5871dd5045e4008116871f14547c6436f9b7620f2082c83d02090d769538e80869b030436843398062108a193c0ab1aa109ae08c849b029e25b4b0f907083ab044496041d383aa0d345d98a9703a61dcc5c989d916da0cac32481ab0222578c5d88bad0a2a460c5aa41d38482074c135832a83ab09040e9832b03aa09ae3318903177107561a68bb3152e2e8c0d781c50c35074e54b832b03d62db419c81d309ca2eca0e9c1d31702465c39487510e5e1eac15f824106560c9c0ea8ba3065609045aa8bb9175a35ac271826b17262ebc0b68bb083ab06bc3958377068a075486e41d386560c2c4ec8ba3022206a416f872f0e521eac3a8837706e60d1486e851f069a074c5d9434d89ca0caa1a5d0971a9d0ce654b8b6d03d60ce41a58baf02320b7c39787290f1e0cac34394cd176200942798bb313b224ac5d14339952e2db40f58339175e0d2e271832a86732e048cb872f0f1e0cac08c86870482481ca668bb10bc62eb2195c32b17590cc6465926d250d0cae1208bbb06562db45aa864b152e45544628bae86570cac5d9824120a600545aa432da42a211a195c54917662e8c4ec81b1038a0c5c30d4327954e2ee2188cda522aa2c6a173c1ef00d90aee5ba80d500ca325a15ac1431fbd0846651821119850566250851b1f2a193419f91af2602448c0ad8159048a2a040614211916e321c1088cc517da2dd41548acd0af63f3c32588dd0c165aac42682e70faa232c5538719047a104401a8cb904ce3324987814f0d52045c630806d223e0b22108c59f0622330c65182b505760f5c10842bb99922fb4325859f11ba01b484787c70f1222dc2be8fcf054e0a1c65c42b597da330c6518acd0622099c64388dd0d0e2dd415482b518c20aec45b8cb90afa082403695ed01a90c466618ca317da237476788b6856b0ad464342fd8d0e423217dc74f2a59031e30595fb018d0b9e30582048593040432e42bb91ba167215aca2904cd0ac62be801f07ba3f34820855728d247cc0608428854f107425642a584620002151c64d204e0a46b77812e851f1404b6e40cd819a0262143c5ef211624fa142d2f5139d0a0e12781e884fb3a0c471427786ba430a134d5452a222f62133cb9b1a5a019451a42518cc63d8a107d2890215045e28d8a4881f71794a5c402589c2144440d80fb004a14c4344820f03921a8445582510ab63eb437588810c2e2e9c4328267224a14442bb90750a0a3e5ca2a8269189903ee12884e5041e220430b85310d12072434088ab094e58f40a581990916573c0d2903104ee03ec5a68c1517ea21ec61f40fb804a139429886890d020944b1e80fb022e0c9c1888e1f22a109de27286892062009407d851104ee045ca0883111c3d09de12885110a62129c344820f0392220430b88ab0d0258f40cc848b0dd6573c5d380250186099c7cb82698b4e09c2128d3af041e1bac29886890392181c3408b0b004a066430483270d42509c782907509ca469c3258dda81f7083c07d857b20ea3dd409140fb8a2214c407d820f11022cac134907502461934250825124c509a62988e310245094610788810c2e14c434481c90d0222acb1e819909160942133c0e101ca573a107c2670a621a2410742678a6214443f0425390c2376a128c219224d085e73984031cdd083e89284b8834f0c5c6c141938aea2b0a012c8ab041e00940df892e804b573c10796850a621a242888025015632fc0c981c9034e181a0c9c5112d0a3ad2012c20f004a064a107c0bf0a625a14288890f0aed0096298968511561a2428883412826083c10b82530a0e009405f8467084a11cc0ae95cf0d0600bc00d8cb3070a5694731826e804b144429886892d0a083c10b85071156094c1a082510d02009444085431a4a17dc15795cf01be09c2132d0690806418a129d6850a2214bc8c142518a2214c43449685041e085c2838341085600c40ae93ad0156110c26b8ea8842f12bc90b8680841f1a24288963d0c7a46020dcc9a9021506d611683171cd903560dc8a091422192c06a851b042d035606a81b503772a9c45b41b59412035450381b90c961a2c50b93390f9e1eac4f491830a32283c24182650a9903560dc8a090c96035428a821681ab284c50480d5142e423c3e387891416283410794cd078e17bc9b9828e81ab03541508a13037228244da864b0d161fdc4e889e923064a741a08519141a283c1288a0321de053c0dd888f0db64b2450092dd06b61584503820d09063ffa06aca0b01aa06d40dc80d51412094c94e89e884a706e450489b501aa09445018a0d029e1a2c8778a130c961fdc4e889e92306146450781bb111e280496e8a07041a400c2418ff910e63ffa0ddc9d1142606ec0dc830b14024b74106834a84a306e4325868b07163a6c4f441b5837228244da860525e63b6c73588b70a3e0d141aa8a0124a2280c44c8a0c81ab284c50b908f0f9a1a8c50b8a071426193c0da81b90c9622dc2be8251141e120c39c862d0a3e18144d385fd228a0352128c1b91412146410bd18313d1084631888b6837328145048a07142227444da82a90372) (ReplayFast.packedGroup 6 0xf2616682cb000a005424f864d1df6452c9b3434f8162005404a84f5059e0b2c321800504b2166c97f834f0722452c22c434f911e02c600a80b109c24b0ca61412783fa52f204ac4e10c9a19a48c181c4800b025409382cf023e0012129c5ef0b2d03a603f8fbe812b0014028804f0092138404a851b22f2113c20d8bb6812b138c0938005009e190ca698252800b049c16782cd0596190c24f8095003e0a54074834f0a7e02e4935800509a23cac35294790e1a1a121a7c0e9024e190c24f8095052a15a42fd8477003e15745d083fe848f0404430865d03d6246c65240e9824e02543218fcd093e0a5427080e900a609042468c6726821a72074c1270c86025400f849f052a0f241ae824709c60b2c00c84e1002a21841a7808b009a1324334847d04ba12142fd959718ce0bc417684df01d21afc1cf8470890b58cc301930686bb40bc2fe434f812a0d3c2608054869f127c04a8295024e0b2c43083c909c6190c7e684e1002a193423e835d038a0d3a1aec27526fa12342f8906a869f025424f84c909c20a5409382cb10c2138c1e4847d0c863f3400f801508e212142fd835d069d1216b1986032aca0bc47bc43c9824e0b2c2898e9f2c0d04e616782cb027255dc0b24095824e0b341678015012a52f401a84a30c1e138c129434f909a0d3a1aec873210d0d3e2f3834e86730f245934095824e190c04a81270c860b3416782cb093e00d47e18339090a132433484e3090e0d742cb449198ce3bdc042435d8bde0d743058e94890f0b340fe4485824e0b34167825903f9119e749911687e30da4b4b438785b20aea093c4e3024e13847ab857d08f6071418b85ed17b60cbe4e39054824f138c0938f570b1215f42c5847b002a127c326832f0052006c09d8e63044a17b45ed895f06120dfc1c083f0865f3d5c2be838712e20cbc1578194865f15f42c58015065d0e1e271812709c211ec7ab8015093e1934a5e894b052a15f42c582250bda2f6c180832f9df617d473543019ada3a4c246909b219a3e1488b822f07220ec40a3906c824f3d5c2be858b08f6005424f864d08ce0cbc27084e30986118c9be8387024e089418044638afa047c02780491e5607142f68462865f005424f864d065d11f66d88085193e34d46dc92331639119e23d84e30c9a127c7ab84c3034e04ec2be858b002a119c18496910449119e1bc87a288c70c5ca498bdb1d9248a2197d4c304321d3c79b811e8343138c19784e1038a398c09d82cf0c9a069c18b8467060640d40d0886108e228fc12041a18342398c01780150a8a118a197c13b059e00c400d8029005e0054326878d08fa408476084e3062e069c4198303065e208223ec02f1df5069e09d82cf005e069c787447194962a12235d1d10109119e25582cf2e5e42ea231c2751df6023463844618c9647f47f8445f8a7a3e3cb0344599d3209c222bd5a5002a4ba222ad5990605036e77a89a70d16192c1a08d3f04e20e7c06d915c88a70c4c36d41959b66352c00986131b4103a60ca80e888a344b49d5444383ae1e7221ecc4713f606ac55c4437815a49ea218c4831e0d10961f2804d04e9108eb1d91450bf903f6b6c80fd15be045455f441d8a321c7a20cc0ff20790e6e0658bb51cca0e6a1e4ca67195637341e48d3c882f41ac2e24415a0862402043d18704cd017e853805e808b0114043441385264b82200d2f124710fdea7c81d287e3198477883b087db07141f881d287bb0f741f643f193ae0d3a1f6c9b313de06bc4fc43dd956e307455643cf9f32050c79143cd8dfe29021e5ce831b950f1605484f32b650eb619483ad09ca099a1d6ca3b145e0ca451b874b14660eb42ab84e303d626e451880d50b6623221d6c3290d0e28dc517874b21de28cc04284830afa26e432483c707ae28c4090893f0f1227b43d380150aa619cc0d2843f088a28e2196d43708550ca61948a3683b719440ed4329947a035419483c50796286415f8651065a28c48aa89b8865b0f5c19683ac87971a24719801513d90f161948a1901aa28f408581eb246a17740424329945e28f406a89b913da005451d90531fae15f47e79155023e0eb451841dba35a1f248cb83290cad021606a808514b629644058241149a27c47678a2d058226f452c857d03b6455452741db83723ec40f585cf20c1021604281db143a047451680d514b2090452689f1253a43ac28d83c51379076e04280d514b209044f890eb1ad628b40ed81eb149a4a7428d89bd14a20b7452741db810a296412083b1154e295c4f890eb06820b8496e820d0002202c2ab81db04ea4bbc157837f1b4243720edc445149902160428a5904822a9c52b82e103b60ec20bec66b224a0d844049243038214040be408593e2287406a864914b21a1c80b8a2d07962934120941311d2145427a8085137a29447aa8a4e8797296480b8a2d048215f434380d5101626f4526820900c60f16527816d14a10ede1a084f4839f073c089811515210ec64f183a7841e192c4ed89cf002a23a2107c9db041e0e9c1d889e103a6120c331865f13ba192c3f789e5139e0054a09887913be3cfca6687890f4e47247e9855315f2069415792c8876326c41d389dd13ca240c9b981eb078e3ed406a43a789c6083e4f383a7041e07ac4ed89e7074e03541db87c70e520ec21dfc1eb02123be408543b78cb6))) (q (ReplayFast.packedGroup 6 0x4c4877813b1d2612341d196e1202a03940b48ee0827700540e892c320f5049e0888105a2ea31f2058c007016203ce6e0806517b903962468e9320a1033e93c8274817b0c4c1d140b585be22da058c6a1151d0256019804a811f00acb7381268097162c125835c800f193424f8005011e029c003804b1b96494a025c007014e138c0478005002a127c3268f57012a02d401b84e100a6013c935804b052a10bc058848d0be20904602869d09aa0c241bf841e81630c5c0e2960309a6421445785f10e0a02c488340b5893e19340539347000d025624f808f0c9a50b400380a7012a146c8c2849f000a029c047864d1eae16d404a851b0a2e02f406740b19dc6446c8899019229e0ea204ac64d000e127c8b980a724b607f2003c0a709c6023c002849f0c9a025427080b1016a001c072886b01e61c1418086612375039600380b1011e127c32680e501e71a5c73540e5816202d4003859f014e138c00a808f012a138424f864d2c6e039428d8295297a03cc85d85aa81e70054a5e83791fa216aa072cd6d07c6013424687051d260c04866909b21ee36147764007814e138c04a8005000e21ac4308e0a800f130400a94bd0162023c053849f0c9a001c13a804d034216aa003c015297a19340728673016209740f480a71952013406e80b5011e025427084e3093e19347ab942d0b560f8c09d844101e604f4082800709a24aec2e54105811e3d5c2e08104827b15141fe40f38b7a16fc07940e5893e025400a94bd016a02c404780a709c600143268f2b051a3d5ca16867326ce03948d783610a0616b4850813b027a52845408ee481cb0a349b38cc702ae0414b9783170572039422c41058b961354082960282af16f42df8157047e46bc800815e82af04ec81080410611047e92283610cfd02c605384e30bda029c058824081e70c5c76483ec816302c400a849f0c9a02542518005014e023c7ab858d291609b40f1851b09c603cc26a882d2c0503ce058809510d6128c00a849f0a36023c05384e3000a19347ab858d29163cac1368441105a41aa058c4e1014e123412080a7011e001400a849f0c9a3d5c1dc869d077a02c205ec3bd23ae5cbc2c64095814e138c0478005002a127c3268095017a007400f80491e563ee493e858d01e65cbcb01830915620c5a079c0bd003a0014053801500923ee413a8f2b048a014404a94bd09c63e8c1af87c101e6458205ec095002a52f405384e3011e001424f864d1eae02f408f91d7006a163407b82210b82130c3398679060653fc416826c823f025404783091eae580c00a864d09860e0c33940bd811e3d5c04a80150c9a00cc2c284c30ce602f4b01808f002a091a05ec015011e3d5c2c28033044902563c6813b000a005424f864d02ae025428d8e9f017a047a04ac09510d1055e04780b509c204f409d8015297a138c002864d02b2086408f804904ea4b0c0b386690a36144c0ab8861085e11c4825902920aa3afc82783c9046e550a0b3c4e1014e138c0b38861091a0d3a0b3c015009209d409e813b297a023c0028f9f0a762a0413b4159811e3d5c09d80a7000a127c32682f7248e061447e851302ce522c26a94e12262172c0ac870c819f12348b040bd8a363e7a05ac0a709c617c2053c0b5002a52f4053813b04b202f2053c015011e3d5c05a80a70b02127ca2a80cf0982504c123c225020b0e0c18440cf816a02f627190da816b023c7ab8593014e15fc24f945509c6001400a8317016a132405c8669017a4c0c059923d298502f61718105204102d605384e3062e130c38d40a7811e3d5c2bf8581093e515427180150c9a1e8c09d80bd0a2e146c05392af12bd029e00c80a7016a52f4666848f0b26253205ec64d011e127ca2a87a302763d5c00a80cf099202f4a5e8258819f1934047849f28aa1e8c09d84e3255e047a058c58d24a6025600e902a811f138c32180b1019e165c7e6808f09c20b3c0028015091a17bc04a8317154a2e341fd819798ce366204ac0cf0162190c7e6808f012a0b3c00a849f023e13240b182ad055e25ac7fb41638cd2065c96440cf89c6023c12380cf059a07f4025800505961f2c058852b09c20254170847d07a20bc42f88705091a3a4c4ea40cf85960b3c00280b10a56058c2708095093e218406784c9023e01242f88705091a3a4c83690251dda05a60b48b4c819f0b2c00280b10a561384430847d059a005443480cf07a20bbc18b85f10e0a0c021e8c5f123190f2687c8a3f1fce1ef2067c669059a0b2c0028015144e3bea047c0b1059e0b341658005011e047c43540b1812a0b3c16680b11a3e0f2403c803504b20f441d984e1090a138c6e58d6d091a17c42338e930e0a0bc417782ed227e44a489c906d1fbe4334067807708b605149a7448589c602c416682cf079201e401a825909c20ecc1e8831708cf12342f88459a0d609021e4c4e1059a02c41658005002a13147dc83c92a5a128c4b88cd487930b3416780b11a3e0b2c04a8015098a130432684e3000a127c3658673079209643458aa4879312341238e9314722c92123c2bd048d02c616682cb000a005482e4095812a13843218fcd003207146a683c8811f005424f808f052a013c7dc409589c207140588095111d0d3e3828466812b138c1a782cd059e02c401a8015012a13d417783911b9635b42f886611789) (q (ReplayFast.packedGroup 6 0x5220aad30b09fa44920a4c0f91086009442c81130d0e213c98487e881df03bc0a488351d961cf4012885902261a1c49587e88293055401282bb0292056601282bb022220720aac0ef022601cc03a93f50dda48ec2bc832081df13ac07c807301de210c4638ecb0e821bcc0ea88048267247c0668968822722e44d6811302aa1bb491d81331262255c4b94155822603e44a4886327ea00944cc411390c603e44a4898f02b24fd44cc815510c601cc038811302b301cc03b86ed236e4fc445c80131305055e08a806c81bb01bc06182e100e601d47159007174e037417a82f30f6d049e48b8ecb118d03e607c84e5024d05562708982824f26b409388b882574fc43c9940e824f218c07c868f00e201d41a0907d1306049c3a08133126209340958fab02aa3844475815b2a4e046470d412b90c601cc03b8071131e4fc43cd86f50225049e431807300e21bcc089d40f11d503e609380f9022604ac41241339d9623aa095c12701f2044c4c788eb027a260c07c81270226263c47580710c9a022c4318177246624543fc89308227055c089812b09c62042095c113026601dc039815909ee13e431b862f0c66126428f868d0c92138c82f9099134e437449188fb068a13bc39a82eb0256260426f91c90c160a441ff415980e61e6c37a81d509c6213a089c8b302b20354089883482b301dc03993f10f2e1e2c45988d702321fa20abc07111b2205c2718975022a0524493811d11fe05dc4294149934a3b2a09ec115116504ce27188d4824f01cc03880f9024e23ac3b689311d961d043798863281e260c3268513230622e2093c127106a01cc038807501aa06ac0b986ed247604cc4618323058a13cc45e41278d1601bc093882f06820224b468839109e1fa4099883f21824704765413386aa02a2093c073024e144c87591950fe2226c87f81d4824f01cc038813302ea049c37841338232229494e8964824f1e2c8d6806f1dde0b6c31b84b511f6022445240f980de01cc0388999057621644568089120a3a9440e40ef927a00944a040e59c4638743118e2681573d440a18fb2810f14548c14051810e0aea025c86f1f39004e32680070026014414884e3002a02ac07794c30096182c23d93c70e3200d408180f92c7203942b4886b0026012c23d80ab000e138c32680510522022c00a80ef2986160c3058719006a1064081963901ca4f1c07c856909c2071418a82bd07ae10ec13a88af03d63bdc06a846b20c22732072d6ab0c165a8cb5385f0809701444aa8015002603bca6180ab000e1934045829109c6138418a81c501ca3d5cb31804b006a03fc09384c123ca19ccab285450cea17ec8ab842907ae46e2093c4e1093e21ac264848d0cd212448e483fe80971934003801300a20a4400a849f009604f443540ef800e0144009864d0116138c2708015093e049c0998955027a0c54260867301ca3d5c07782d481cb15f407240ef89c6004c2708f5723ca03fcab2867501de17f48dc825b15dd04f68b9858b16c904ce15080ab01161934003801300a20a4427184e10c165aac3f5847b0b061c6411e825d006a1064081930f025f0c540e28ef7115e0eb44dd86a9136d049e055800700a2004c326808b0522138c27081271eae04bc30596ab0fd61c6412d825d006a1064081930f062a071477b886b115e21844e6412f800e138400984e300a21934148808b024e3d5c0558015093e0c540e2966310d6132424692ab0cd20b548e480ff07fe1242093c57d0b0603960998bdb01630c540e2832e8157022c02884e300261384003849f0c9a007400d82d50c8e11ec0558463052902ae2718013000e014400e801b05aa1934045849f0c8e15f4120813309c212346ed886100a60c3c602408b8c9a001c00980510522138c00a868b1b6613d4b46808f032a02ac1578429109a02c404582b104ea090402983130bda0e8c2b08c0481631934003801300a20a446d980150d165a3427a8429109a0ffc27184e10162123482082411b7a3fd2058c0b100260054326808f032a1a2c27a968d012a36cc02884e3000e10a401a884d07fe039424f864d0cf65c8407f82a281cb2134157898b048236f40fe827501be3fd2058c013002a023c271800708a5023e00c808e80a3004c6b58013049a232c0038015093e014428d84f50e960d8c6e9925b1a8e49fc33c80b11f450146009824d1196138c2708007093e19345ca831500a2123407281270c8e04bc75d8565026649fc0af824117b6592c87a41278c9a127c8b980130c860b4c8c78693013e35f426486691b25039600a80070026232c02880b1049a266c81f83370ad2256c7d140b1849a42144cd833705a60d9409f4051a3be2672009c4e3000e005402886a10d1613d4009853d20be04c2009c051000e1a8400a868b09ea25ac003849f002a0144350868b09ea10b482c84e10c9a0c4c3b986db21de49141ad8359256a12341d182af1a7e004c8768da108ee17bc88d910f222641ac0a4901880a3138400a80b10d1613d42468007093e0054058868b09ea04f409880e5003a006c16a8de30c9a138402883131d2640547b18b4d024e2a3a028c6470d16491400f8019003a0054028804f00924afc137858d055e498c009413d8162001c83c40e5800e0c4c072413b9a8e2c8419b40e5802a02c434584f509c2127c3268773248a) (ReplayFast.packedGroup 6 0x4b74077c1231e91037667781d304821a1c90381c31b5902b6a6c8c1a814b120caa3409b8a1610a2048c1151fdd023ea27864d0e9d01de0e990650d3901d61bd835b055e023c697924f234a17fa039c2bb19ba0e1a038c98b09f619ca037cb8f0ba22e2a024c1b100d900c6234831c803705840af801b0275009e5478a67004e29f406a8031075a27344ff8a8b0c9615f40b68fcf2cc6045c53940319516209c76789fe804f129c29e8a67128a2a3a00bd14b14a900261c081c4800703bc00187c70592000c3e3811301de002400b86510cae173c2e8885b0b06009c94b818d0661009e077801700061f1c32886570ba2216c0048113119622c200bc87101de000c3e38aff10b6002408988cb2cee225a004c0030f8e03bc00480030f8e1cd408980ef01f2005c32895ff0cae080c2e78e810ba2216a00bc0030f8e03bc32e88bd00ea01cc7ed81eb01de4a5c4844009a29223ba001c133112a1cf4765800311360024001811f0e7a044c00b81eb027a0f5c2ab40178e7a3b2c258872905be04240aa813c8013000c39e8ecb123d000e08f87950e5204cc00b800303d60b7c16c81090c6e02e403980770011000e001886101dd005e001813301de047c00b810b1161005e39481eb03fe465c93e88f8800704cc08f8003002e0f5c0fc4017823e1ca400181eb05be042416c8637026602e4454879500e601dc27c4003823e146c089872900060f642ab90c5002e10843ca8126802f146c39483d9218a1e548bc80490172049a004c4f91151000e0378729023e0524089864d000600cc01884a480071ca408f813302b2000c77c88b0800701bc08981490006093c01a82bf0012026c0398077021203dc07a82df002e484495980711fda2c248078145004d01c632681130bf24c3a00bc06f0226093c01a80f701f20db4077865500e601c44898ead0bf249f418a4003857e18d4077811300de000c04880171c5603dc47a80350372059a048c11300de01cc03b80752016180407b88f4802f044c037841b0876155c48480a5006a03dc04891dd067602b406e4003857e18d428d806f1df2000c0ad843b002e059e052890882b701dc03a907f05ae3d32001c07100ea3b1c16b8002814b03bc080811300de00bc3eb858b03d2375c101885b0c0a02920acc13301f203bc08f872906da195416d81091df200e20a4c645057a0b6c08484a3052a32ba099c013023d049e039807709f22622066c09903d60b7c16c8109057a045c0668564823f1cf4089806f023e049c4b2815912463b3c4bd4127823e1e54039807727e2049c09989890226255c39e813c826701cc3778071119e503c425412780ee01cc3ca93f1023e1cf4089806f0c9615f40998fcf024d04ce08988cf12ce3b2c09941279d9e0a9c093411f914a225403986ef00e20522089c1130f8e1cf408f899f0c96044c3e386ef01f222d419f816725f226549fa885c822703bc82c865c81f303bc08980f91202195c2ee81d281f303bc07c86510c9e216c0ad88bd2d3e22da0adc0ef0c9e216c32880f902b605a4477835526ca182c488415b82b605a607781130591056e76587410f3203bc328862f02b601cc03b84f911fd056e07c80ef02b605a4328864f10b614f434581c9122105a607781130cb5056e27980f882b33b2c46a413d91be3b2c49441278f2a1cf40398077024e0564765813c82b31e5439e89231d96049a09ed3f1124d049e0398077024d044e3e3873d01f2044c09e815b0e36059c6b5857d0e7a01cc03a8159117a189446141678f2a059c4c6851512dd059e039807727e2004c4c0415b933e237c7658d6b1251056639e8ecb0e521bbc077807300e223bc41f9197281e07ac0dc892282ab247c08b8922827b22d403980ef0f8e1bbc03888b1112e15f409e81b9112a22940a4d40f105d04f63e3872903d6465c44a412b818e4592093c8d527e22362089c11301f1047e45b8ecb1259044e0898895116e03bc080806f134e26bc28f82bb01aa2b4c41a41138f8e044c39e8ecb01de040432a806f023e24b44d3851f113626bc133832915a620fa08fc64b067a0b2ca11916f06a608b43458e6b134e49c4a9d857b051d044e39e88df1d9624a4116899e81f3227c08987c70e7a03e40939017128d044e07782c901f3231c44f88f301de1a84037894303b61cfc0938ecf126d03be07c811301de227a089c0ef112a044c077807300e21fc40d4811102de1bcc3aa944310cd044e41780ef8226138c0a480ef01f201cc03b8071023e236446388350576235424d81af162d047e0a481130d0e03bc32480f900e601dc0388075027a0714091812b12ea01b449c881127ea06bc0bb811124661bb458b8f031e363c9c47d8923236e1264ab8824d208e047a095c12b130a24f49848816825701cc03b8071025504f60778853109e04f43f4414989ca044a077c0ef022603e40128835118e0aec9fa81af0de61d549ff80a881df03bc08980f900e601c40a481550d0e056448b833f2d1a24e4a0781191e8505660a4815902264fd40d786f50de61ebc3aa8373068a1da486e415982aa0524039807102b61cbc379815902e9056e0ac8eee82ab03bc089802502aa099c48283610151055608984e302261a1c07780f902aa245c49193090ffd055608986870c920cfca08851502aa23e20a4c0ef022620fc343833f2d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x545499b859681cf016c07380170216334c8d090411869092e2859040849349b41ae4203892e153a0adcd3f02531a0423c867e81cf195405cc773003608b4189401780b61a2c09482030682005c1aa8d930d162cbc86840178406005c345834109ea025a00bc0171cd602e200bc1292cb2005c073886102b607466e594f5230a45820adc46d25cd039e00b81290caa2f6c10183412cb2090434580e70722399c474887329a241ac0e88e971a7d039e10180170682530c073916708da038c6a540e78406005c32a80e7134e157c0ad40e78252039c23b83e929ea4564223866d0fb1039eb2c82410caa0c4c83540178252195410183412cb21a2c125801701ce186477a8477049202f2139d231084909263458241247a41aa073c24904061844073886104e625c469f427384060d04345839f06ae02e2073c6110406092400b868b0682092ca688d3f01ce030a124c68b0895005e34582030682092c2368249002e14e4137c35b0d01092e149860c849311b41018129002e09bc11d8203002e09bc24580b990c207ac1244017840604a432a8bdb0682016c345814d092a530c1cf80df002e0d1413a81eb1a26092c32b91cb0171080e5f782031802080c09482bf1a262ae4aec89fa84070b244d387cf0f5620ac28f8c47087a153a00bc9a706ae1a2c00b839e8253080c30581291899080e97182028253080c375923f025209be1a083571f5a0c9ca6780c284bf1bac91f835520be5bcc19392a4825321b41a082030dd619543458129017a097669f82af04b9080e91f965904de097c1a2835506b609cc1a083f3040618544368dd9018634fca15808d1f79080e345867d247e21b46ec8d15116e194415f865b0f8a1ccc17482030b8e2084a158da084e7097c1aa9659168a313212fc26f04821954345867f0c16416432e87cf0f56097c83c90590cba1f1c39490fb283e37646e18c4c84df5a7c32a815b1899097e56780d508620aea12ec5391a95092e6318cbb159e31dc162814f0cb1091e66f949d15ed02e6926911119bd016e29e868b0eda091c340835b00b621840f580b9134e0926652911119f9091e3b68247049202e46ec42498d1614548c182490c7a0e3c28486811a5e3e5ca15424781723132122cbe7249a302a11fd49508be241c29994828443192c285847308565284386860b290649fc3f3960683d35c844c5413192fe22da05cc0b90caa009427440b98d1602e408584f511ce0cf44aa40b98a26192c345935b0d1607a409880b883d349ac289871b2cd104c61eb813083c70ec40f181d28017002c2d185a1218d02de34980b681d707a45b540738e5201cc3c486ef01d62b5c66d81ef18a903ae9268c5d157e317c075893e81273f2cb3d801d0126033a0afc57d02bd07f66ba864b043224ec6418d791ace30642be8fcf202e2c041538d1d1ae20b040a781fd1af60b243e387290e7a0b649fc81eb047a00541fc421983fe35ec0fec1fd09ca01b20ffcce319060afc10c8d770caa07fa10cc2191af6338c3288d590bba195c3e3873d0d42320c11083452d5608f49a68d1d11963062110c60b0d0a1d4c28f873900d9086607d8d748423155c4c58fd702160f6c68f41ff974a35d42cf8d7b0bde2bfc3e3872905b207ac4818d7883fb15245208d5900da2c04641870f035610c409181c51e3e1e9c33187291af235d47e3890283d3322c62b40a380da084413381150145078e025840d1de1076e0c6926c8343483c085416786c23faa0afc33f0c96093440f809f1d9e469c972415383ea3f3c085401b8d160cf482f889306aa1db4597854702be480c00d40e1ac8e15ec2cd86710c961a2c07081db0216054c33f909906fe068426384bf02ce1374b4e41a183aa134c0b341538ce215ec2cc80e103b6042c34590ef2c8e192c30585b702a6078c0f481d503422d320f4c6710af61664070859b2c8e131c0d08abc83c7182c2bd859b0b3219c432580db1f7252d425f945a81c31a2c1c280e104be19fca5e937083b715ec4d485192c8e13a20d0c68b115e06841bf85b90cfd0756325885083434b5c42481d281b7075406d81a083ab0d04a5e863f2306190c2cd85990d1619140448663262a130436d835b0386111421c827504e634fc85292448387466ca2d82d48343190c58240db868252f4321859b0d1618fc32281a12c8e070c1ab89a705960b347ee924501b614e427441c3ac8e190c2cd81a10d16070c83c8a268387190c2cd81a10c8a18fc91f94e7038618541a094bd04da0abc92441c3868252f434586430cfe173484c8ae906b611d46e241a18c7e460c345884d11a6472421c94ec8007000c442419b800616c20bbc00323f105d600192da82e7000c909416f800647820b4d1030b2a42420b3cef7004d056e00384e882b355448834155a47646dc0a7874727f1020e716808282934ab42ab95a4827b0cf454a8332826706640cd90dc824f198c633409d813a352208fc4e517a1044e3e3872900e503e661480f5192a2c4c8aa80131b3903deab686a081eb36c406ec0f506da03dc18680dc81ef03d40e98c9509c63674528811501ee1a1c984937b1b5103de64a834506c2471c7dd8d2a81eb13941208d5b01ea269c1ab8e6b0616224488e84d30c263e9207ac24101ea36b45538dae81eb294406e866319de32542718d9d022a074c2cf85d5041a) (q (ReplayFast.packedGroup 6 0x2b646738b7f0232193c20a402984560c3c0008ca718b608345b7401b802e1a82008cbe9246a2ff2006c4811b11002e006905f0016004427187730cc6417c08e801b09a24c548d9400d80b600a4008800d09a201642af864900161a2c03b911d25ba08ec26980011d2201d40458691071237dc11880aa81174bc4849407783a60e9c8c98c670fa6134c0e5405b8052157c006800b0d160e048a5869080b300a4268801104820164093869c80534bcc006800b1d6611dc86e838100520bfc0cb4029a1ba0e048ce800d281a269c114802928ca17ac2ca9505074d00a64d390dd070200a4a32837d0c921a2c02d91910ce5016e86e8381233a003497892f3134e503411482ff28ca0df402d87d3233619dc4bc813f2a0a159c0e5919303a5016e979800d134e08ec86e83810052352c23b82ff0016065a014d2f3281a003400580af0c310036978868b247e00a497989a721ba18541be94650702016c8ce920701c6003203ac3b114be4a6c8704029a47e00a403a86490996539a03ad4cb00e316e473540298abe00a476d953f259e01c433184d12a2a01648b040718d164674903800d8b6e0034120405b8186530c6f940298d160e0490382410abe1234268800d89c6454a005c68b001648fc2c181c92d3e182c0068649005213442e64029909a0f04a73400d80161a2c305867f06aa005c0d282c30671002e005800d002e376a006c00b0d164bc4006811d06aa5bcc404905f0ee60e2c96e867f1d22348c2af86631ad6134c0fc866107620904268807707ea464c3ef82b51f090036005868b001a0c2c80f400d801a184c9788611001608ecb1d8e91249e348c0df80290702198c86e81d10cc2134403b805989c60f7a014c00b0e210036005868b1db60e0480f400b8d16192c005800d1cd6262c76d92f3286e0d541be807101350036b73800b1d224bc4014857d0c22184c5d3805b001a36dc1aa866312060634936813c801b00a400592f12dce3a443098611174e016c325868b001a19cc1c4838d21ba15f432580590996134cb32966115d60c1c125400d8afa192c34584e30a3a003427994830442070c2cd405b8c961a2c1a0871b1ad609c441484e3001b08fc28e400b805212342be80170d160d1c74985ef1206165c09b820b00161844006808b09d100362be818d1206192c7d7948302f5002e005800c807f073c1074029adce02d200bc68b0caa005c063871b00ea107428b80290ab206f40df8093250a15f40e4894f131500a602d8017018e1c6c03a857b007e07d40f9841d0c9600a44b58daa8053031c00b871b00ea00fc05e805b0dd6036c0f983410caa0b54014825d02c5036e415807480b702f406380170e3601d401f81f50a2e10742a4805b0caa17bc3f180db06ae038407385970afe0f0c97191b11d7253d40578313024644dc20b40e78c96164c1f081c329d10386a00864b0afa4dcc48591e9038607a206dd37b00e902f606380170e3601d401f81f50d160d0402d83551ad6097c3fe8de9055e068c09d4093818e005c03a841d0e360d042ac81bf134e4d54971937b28ca024a05ac1bf032901d60708017025202f4063868b055e036c0d1807520b20d6492a838506fe0ac402d90ef016a061c457859103a902d605e812906b6039c063868b016a1944766883b0dce34fa05ac0c701ce0ac409480bd055e036c0d1807520b219743e3872901c207ac05a40e18116031a06dc12901ce0ac405e80c706b6005c1a094bd1a7e02fc345805b021643bc06d8557076e4a5c1c2837f0a8a048c32e87c70e5249647db805081b7005c06382af0e36016c411970f01c2036c15c91650b024a3a05ec1290562005c063871b068202f4085826d04ea11140a440b5816a416445b919707de20da05ad0590cba1f1c39480b4817b1954073868b018e0d0405e80c7068204a407381b30226173c82c8e810fc5044e1588129018e005c0f9834106b60d6408995a504e245fc5d341138d16016c15890ef02520694063801703d60d04a61835b06b2039c38d864b0afa45fc2b08113174e5a0c28f80130522072484c851d2606155422484ab051a0cd2094c0e7002e031c38d865502520c4c1d041138406044c32e4129818e0abc156868b0cfe1a0409480170562039c1a096971b421b8403d802d00f201fc01089530ff652f4144814d0aba1654224894c8563039c15842b98caa2c12158c65520f1039e0738017018e1c6c02d80a70a3909f62f7827c81cf1a2c06383b71435031e02d801701ce031c158805f9142064402f42b1a0b204c2151c68b1c661464824853526f60df4244428d8fce567a095d15519b5017e47381b90a360f541eb805e818f04ac7358613002e031c32a80e715de52244d383572dce15f432585ef0b2e063454a900508c104ae00b80c70c96016c32a868b02560cf41aa905f0cfe0dbc77385ef1f5d04ae00b828d02550a56328864f1a0e31940f78ae4851b005c063828d0ca2193c601428d8d160a34340834501ce005c02d82950afa031c3f191f303d6474c32a82a301f20ac45f886570f8a1ccc5a78bdf17b22f82158d23517ee2ff416e8aaa854715f4325919f0bde165c219843906f241aa146c017051a192cace4295802e0a3432593b4852717bc7d8428d802e15f414680c723e619542558d7d04a50a3600b857d0c964fa432342778af6) (ReplayFast.packedGroup 6 0xa74a9d4061801a006c01a86550bde005c16487c70f121ca482c8b0d244e41dc63d924d03d6436c2cc83c70d32190c49f8131044a115c1e289c280b70cfc938930c801b00d4008801700b2003403681fd17962cb46f585d90c9e201a006c059002e016c32a8035001a0c3c8aa8ae3168e2c1c55086a701962bdc55c8bb5044e07849fe400d80b60164030800d22aa2bda006c2c90fa21d5c3e787ab0f8e1e543c487290f8a016400b801100b600d492691872bd207ac08d810f168e2cfc5838aa110c2193c0f680ed238e510c3a5817f06922cdc24d893f001a580429083ab02ed018600b8655202e00e202dc011002e016401a8b771f92322485f8cca80b3005c02c82c90fa21d5c3e387290caa00442be803522ca04dc0f5805b249a0b6415e806100ee01b40398af115e62e5a03bc06100b200d48b281eb00b60b243e38729002e0b6415e82df0caa49342be81370fa21d5c08c80771526471c1a295b280ef016416487c70e5200d48b281eb00b6005c2be82d9057a195409b807386c256ca030c05b006a45940f5801700b207f416487c70e52493400b82df02323bfc80b8aac80b700d48b2805905921f443ab87c92dce15f43258011002e0aec030815303e6405c03981fd18d632041538c850db2016c06b407380b20b243e8875700220aec3e787ab00e62a4478881af1fa901ce00b805905921f443ab80110576195403090170afa054c01a87c70f125b9c3259443035e2b2456382a7050e2b2a037c3c704a501865a78be315e62aa202cc655002e00d4030830f22ca488400081eb00e60164037807705821f8c83040598caa0c3c000805901d501ce63c911102562b5a037c011006a45940f5865500e6493488882c10e5241843a8909d00de2bcc5c440738afa054c008803500c245940f596e70c960aec5bc865d0f8e1f3c3e887ab0eae022c62d82a700e5022e4fe90df035e2a42030c061002e5b9c168815f006a19542be8423061e45943f1800103d6022a030c57d2dce192c0309351011a06341a5408d8caa00d42f7408b80ee48d407e92d880ef2fc45ef820d169d018601a824d0afa19548b285ef03b500d604b864b0af6022c30587eb250e262c04680612d4e0eec2378035049e353c0d0818d03d6173c83082bd063900d604b808b0c16262c94380612d4e11bc01a864b168a01dc8d484d11d4d01de0f2831c80c300d404b808b002e182c04692870af6192c16487c70f12018403b8093198e076424c83750b35024e76c82c90f8e1ca432a8211235207ac99895b280c3182c0b390a10cd60a3c9854035812e022c305808d0af6262c3f5864b0282054c38c803505923b0444382110f8e109c10283fb095204e43948060806b022c3058719012e15ec0a98141002e0234943823d0caa00440ea898b0fd6192c14883f3111200d42e782bd01fe040c83081eb10c2166c21d8993054204ba046c655012e022c00882bb002e15ec0ea860b250e0234b5383eb012650cc32e87cf0f56025462b8c7f0ca2120c39c812d0aa6147c1e381a50d36155c187926f115d02560d794bf1ee6080a049c09701164a1c11e801715862afc4418ac111962aa2046c2bb250e08f400b860b05921f1c3e787d11fae1cf43d58757011a120c2a9854d0a3e072475390a10cd20d14a3c881b012606bc8e38a90812731ac36c8320811b0aec5628c7f15e6074a045c8b70622004400b801b05921f3c3d5905901160b243e38b310122272a045c2e722aa439c0fe4077802201b42be865505921f343b887c70e5204046068be9249a07ac2cd8c27078e120c20783eb23862bba03ac61104a9016e15e8886801b1534006938c80530b243e38729021607ac1224011802e00a432a805b002255b41a190530071004600b86550036004469b85e717b6048c18a8f588023016c00d86891c66005c014834300ee004403a4077ad560c943a940758052009407c85dd00ea2fac0f78ab480eb00940148c38802300a40088c27093601d490a85d1210642041e383af193501d614a86570f8e1ca49514011803645942ee802903d600442ee82950052126c559949a80b7016c0148be680b7016cab6802901b1016e4308029004a4dec971829f28d230d402d81071865016e014886103d643cc122402980b600a47d6868923924dec29a801506ce01d428c88a320a614dc245808d0ae645a48b58bf3076a09ca03ad37b068a00a402d90170d120094877809510c2005c16487d10eae1f1c394806116de471c640406183d60b6492682df057a04240c7902100c234e202dc02905921f1c394801700b601d443081eb116e493469d4075a6f60d9c00a85351f5a1a2428c905300ee01d42458e9d1d7101de28c8fe880eb1bac344810d1f5a0094432848b011a4f848b5405b802e03da014c029002e195400d836b00b62f6c689802500ea32c45678cbb1ffa035203ad41f0485016e0cf8029803615f40ea807500ee016c0148abe80ef01d400b801b06d6488432a830f000245940f5857d03aa48d40148a91041a2b42014c01700360dac3448655061e45940f996e70c96009401485191d9e4cfc2f790ef1dc63d9c0b5901880eb006c00b836b0fc5016e00b801b06d645940f5805b0e621f4403a8b8b0bbe0a5448040758caa193c32b8aff00dd016eb73924d05be0b6441b82bd02bd01660ff8bab246a))) (q (ReplayFast.packedGroup 6 0x397c35586ad240a1ae4b6580431c9e385c14d85c301be5b4473e80c31cea09fc0bc93ec816711a471b805b1cbe13441ff83e909aa39ec0198e751c5e12ccad1845d028a066c727407180b6397c11a864b0c9a0f7c2208071246e385a055d6d31cce016c33786670c9249d404dc6490c9a15b4274404181560102027cefb03f1010600296d3010a026cb69805b0c9619bc33384690152397c06881f91b960ffc2cf84d109aa39ec717818b009e170c72782310166117473a96d104e2033c904855500821a02059c27b02e64d2c0b7404f8316016c72f80d10cda18ec33786671cfa171c13f8465009e05d4332917b028611fa055c05300b6192c337864d03f2372c9e583e70882033a04dc64b0c92026c2f88e668137016c3138e52810b085c2038262809f013c36440718cda19bc3338e37028e051433280c51c5d016e038808500b618ecb6984d50b910216038809b010a18fc934830480e3026c042805b00e2026c170808506da192c324864d01560dfc1c882f7015239a471b8e2f02fe051401380d5026a487437d8e8f22aa29b2055c64b0c921c1473340a98c961924382409b810a52cc02d8095055a0abc33384fe812b1924325864d0117004462740858c92192c2f887050115016e32586490bd2192c3248bdb012a399c1bf86672d2e0254042809b1cce0dfc02d866702b5026e3258649189d0256325864917b6022e18b8e66810b1934008405b8c9618ec03e807f0c022682002c00509ca016c271800480b7090404a808b00b6001404d8c9b1b4636b4042811502a234c417e8c2c81370014045857b0bca1924343919d0136468c1799290813717948ce82ed05de43742689514812b022c00282410d0e025490384a701520bb4a2a40958482001404a808b03a6016c6da8c9b1b46025c17e8b191ac234c408c81af0552406a04ac08b0482001402d8095112230b204ac2b307ee021409181c503e23c8478e408b80b60014343808b012a326c6b08db5010a4c242718da2812b001412080fb0117001402d84e3010a022c04a8c2c8117001412086870fda3a8455392071d0a022a04ac05b19ea368c64d800500b61924a8e80dd010e365a045c00504821a1c27181d30c921274988857b02421a040f8809a80c7167c1cd405b812a022c60b80950116001402d84e51ab9016e04a805b01160014120859f05fa346c0428c7f126a1a1c3248d5715fa48cc06e887900c6358a045c1d3012a022c3a880852886471c1a2937b1e41022e045805b0b3e1ca43c480ab185e2f9412080850166309c4ae8115078e4a4c16f40b3848215f45f280050d0e13d44d4817d03d656d2055c08b00b600142cf82fd015602cc1208fcf000a2b1463688cd0dde1a1c3248085041206a40f891cf116e0a9c64a40b380b6022c00282410b3e0bf4055857d116d02ae12081d3015615f458d8d3302e20212055c0050f12090434386491f9e02ac699891d054e03e410488c1299a34a2055c2410e5249348c381eb135207c2045c00500b6167c61282fd1a4e32440e9808502e22c3a02dc00509c6016c5fc809500b600142cf81d325ba0fdc15985d5041a079c854405b800a09040e980950d0e1924055805b18fe24d40fe8afd1ac6355c2be8ecf1f9e346c153826b01f1016e00286870b3e19241548a29011601cc05a83451db64374059805b15da4074133405ba8220cfc986805b05322cbc05b8336811709041548a2918da022c45b40b5a9b601ca059cda5101a34a2055c0050d0e192462c8ced15b602ac678802501f209ac66b94110a3233aa055cced18b22b6c08c824119c20aa447b8af3035e33ac3a8901b0e52335c76788b7163633dcb078da4812b001427180050482074c2ea859f012a025c96e80ab18b20834000866303e203ba055c005012a09042cf8097262a4b7438d81d30baa07c409180ab015f083406586631e9102ae002868715b633b466b826b01ba1454675409b86fe198c3f940978d0e02241ab80b32dce1a4204ac0050d0e02545f28c27155e04646178c250a2a03e413583a5181208b45fc409597ca00148ca859f03e23ad407c8c0902a2309a046d43b0575003691a83bf04850016002808d185d0016120800d0afa025400282c90f8e1ca4008900903710256002807717c9024e2708010801b00345fc808d800a01de0098010801b01dc0e980052cee1f443ab89fd0bbe15f400681b903d648d45f2808b18d90036006800480ef0cac00280770afa177c0468c7f246a090c0f581b90a5a07f2046c0170009022eb738ecf192101de00b8ce0800b327c58e8077048237040028db9004a36c40b684e11b4d00161208dc10afa192c03b831912c630c40028d9b1f9e0a9a002c08b1aca30c46e0824100ee36c40a7816d0e76369c0028cf880ef34d403b8c30811730c46cd8dc11ad634d4120864b0d160d0464f8b1d010e13d46d8826b1b4d01de4b182411b823b3c6cd406180c200442728dee80c332c403680771a0a09040308a6c80ef29b45e5808b00ee07f2045c0111bde25f40448c3a80ef37b461d8cb1202e35040b88b2c80e7194c8e391c5237d01865968035a93a1ea42184011812e0036008800d006a455445b4011801a006c16487d10eae004400b81fd006a01b45798bce806b003445b8b31001a006c01a80170caa01841b082cb2b66524c9808eb10cd6) (q (ReplayFast.packedGroup 6 0x166119910e80870014246933720d500f663380048077174c002400d807600f400684e5004d00f601e8010807703e401e803b00221e1a01ec4e1001900ee272800c806b4a5cb528ef8801b010c58a803d001a298c565400d801a00f401a803d01f22a7415480a5138500d60d780f9090628542a982a90f4e1ca45cc8bd316b6461caf48109178e045c5de400d801a37d44c38c411b923b3c6fc400d807601cc02180f9001a321401a8a42801b003407c80730076019c021805b0b3e01642f594b880b301cc01d80f9012200d453d8073007603e40068091035e0164394919703d6120c0218099015a2852048c8db197622dc6508ecf17d5016e02d8cbb037632f202dc03514f2016c6fe88cb1885016e02180fa80b31d443d38373068a03e486e8483113900ee03980670086317c6728d09170e2bcc3a887290f12343468580591a06046416f82811f21003603980670086016c006803b18be33946848d0f22aa2bcc68187511a161ca402cc0cd17fd00ee02d800d00e60244021803b012a016415d4095acee1f443ab8043012a2bcc64240958086016401d409180b6003402180731b0233046fd82a915e640743a88c451bce1ca40668dfe80b7010c03386a11c0500360398067008602446428d8119ca455401d821900b60032048c0f9012234243818d0e812303e40218095012200ec6ff409599820aec32885dd0cae06bc2418e14812303e45ea80110bba0032045c00d002101ce033804315962b840398b3d0d4200ec54e80598bbe003402c407380ce2b8454e8b3b1596010c5818687166e2a9c59c8073156a0d146c9406780060d8403382cb011637ec76d90dd012a3102045c06701160d8404881af0136380c84a8c448137000c07c848306c20b2c0218edb21ba147c2a887af0eae0ddc0568095a35e23f40c282fd0b7e0a3a048c3611676425455a408b86c2010c6bf90951835019e008800701f20b243e787ab0086306c62090e71569010e021801700cd021600181b6809f5b9c7eb857d093e146c4b088448087010c0278819011227da027c4e3009e1f6c0028065178e047c04887a70861013e06a804f000901ae38c80e880cf03d45ea8065004d010e00b80431bfe010c00b8c450086005c6e68043002e330459e8067083a37ec1a08d0f057e03e4345848309ea379c5ea82db0bc21cb439787b10f1e1eac25a854d0c66147c84c86051c0655140e4834680cf042408c81171bcd016e2ee800480af4dcc21c959a808713942718005007a010c06a89c314d2288453b8213057e0ec42f084832c1e422439687270e5e0f1c3d887330f1e1eac25a854d0c66147c24e905f14f209a41d64043800a010c027c06516e5010e0028041153a00d45c3404180ca001201ec00518e629d201dc03b160e194400285dd0cae1f1c3948c89293a291201dc2e10caa00f42cf8011007613842f380b0807b00f42e782e10d420fccb38403d8ca2195c3e38729007a01045a3949d150d010617086a1246a07ac43086510cae1f1c39e87290caa5aac11e91470082091c1d6404186c600e201ec01100262fba01dc59f2ce100de0368fc50575000e001804100b6192c324804f0b3e015c021803d1ca2391cb6a9553240a1aac01b870100cd00de02d864b0c9a4e7c0358e3b006e00ec73181251c3900f6324804300ae013c2cf80030082016c325866f007a07e47318efb003a0734b6a808b1c9a09ecb648709240a1c8435582ab06da021438085f11ced022e02d96d50cde192c0fc8efb039a0074731859f0cda199c326862b011602541b6809b00d600ec0928e190cca03942ed85b71c41026e35586b3240a1c94b6482ab04f2391204ac08b0c92016c337864b03f23bec0e6801d1cc6167c04286ab240a5b2418b80008117192c32485f121f90216326806b007604947d04043800602143258042810b016c32580030c92391c11980678be2397a02bc04100b6015c0ec93cb00a6019c72e8e5701031024002406780ce192c00180438c9208e4118804280cf015c937804103b24f2c029866d089e192c5e0405780b600f4b6980a91cbd00f632480030082192c01e8e4d0c56010e2f88e4e807b013c324800300ce020401e859f0082192cb658707240a1ae4355936d0e02015c2f88e770086087476e8e6e8103167c00180411c7238fc2ed862b0c4638f472085b71c85019e0338235046238e2033c05b1c7608bc723404f8082016c32586490bd22f6c72f86291ced000e02d864b0cde192400185e917b6524c72f804f1c8209b411a8b5e809f016c325866f03ae013a02bc0410c9619242f896d6800719243258003010a01042f880568007000c04280410b76170c73b86231cf9015eb6b8004800702142cf804100b619bc72f8e5d0b7616e40698e591cc2101403380811c26025413696451ca6015c17b8e551c520a2c0c480031ede026c72b408180b63974033864b0cde1924326808104ea022a033c05b0c96019c36484431cae00dc2288e12810b016c04280411cba02ae206800481373e9c72d4085808218843158e790b8639c4038c4070009019e02986c8808302a402040439c82016c72f80431c2d010600280ab0082016c336864b0cde199c324864d013617c472f8e411c6e08d4068803d00e202145e080b31fd202d43638067028a199473392771c5d02d62cf846900b6) (ReplayFast.packedGroup 6 0x10c09a80cb00cd01be0098124807312c4af48727236e00d40588039025615f403780ba81db01cc05840cd82a602e6886901309e24422053c07101f1024e0ad8f5c811b3cb479786211e3901de0a580f280cb01cc072844680bf15f4b7380ec803702e400d801300be04c4088808d00ca04bc08f807705be07ac2ab8903256e0a0c577407781261ca43a8812d0ec2001a032c07700be01940b28013022203340538093025a40720b2c077004a004c066813107490196032805f0026059406683a500ed059609c905e80cb017c098801389c6004c00e40299f0a01c47bb401389c600a4a9680128053019401484c50aad00a62718028812f440c002910a810f049c78340398cd221340e488cb0822147c04b8039271a021a0a7c16d0249004e009811e80734e3427b814f0071058e08d82a900cd05869818b0482bf3e047c384f11e29056e0028f5e8137026c1d6415980e23aba07cc153222d026607280731da603e404c802f2c99030630880c10cf9003603a81390019041634580b100e624841378104800b100c0024153880a00120a4c40b0009049e2418004823b1784002410b89d61472082c4eb02c1040e2758164801b142400640f98a1a0032079c50f00190396210800c8193109c00640c18a82003204bc4fb001901d6253800c80d706640ae405b818201d2027c891012d011606480448087016c9104011916e01ac3058135023a017c093801d1d9e013c2be8fcf01f204140a9810b0206010c2eb80f31fae0042035c1530216047402f88b7024e007476781030afa3f3c027925100d60414072879b0e863f940a440e5823a017c45b8127003a3b3c027925113161044082800d27e2004c0724153823a017c45b8127003a3b3c081857d1f9e013c20e82bb01f21c6c006851b01ca081c00341499fae03ca0a2c74b00190506331904c827b0994002413b833a04fa080c101065904e629e800c804f1cf4394924d1b7e4d32003c007004d04160038104826b001c1a34131800e4732097c007189d04b6003890c8257001c6ed4129800e268a093c00711d904960038dc68243001c680411f800e30da08ec0071955046e0038d6e822f001c6ea4113800e2c9a088c0071579042e0038c8e8207001c63e40f3800e31a2072c007196d03360038c3e814f001c6254093800e308a046c0071175022e0038d3c810f001c6a24077800e301a033c0071789017e0038bf4809f001c56a4043800e2dea01cc007166500d60038de08053001c0798026803b001c043401b800e314a00bc2cb01490046b73827c800f01dc00e801b000e19542ef8017002200e42be9165026e0a4c01a808b17f606d401440358caa007400b80390022006c2be829317cd007e1548c20803b019c00d8d3700365b9c0468fd70b0600744819373031a096400f846123fa087c081401f8086033c1778276803b013c0858035003a49ac008401d809e042c01a81f5003e007400d808d0b064a841ae801124fa45b41634035809e042c00d808d0b06024c02f80350491024e32a80a709d101ae035898a809f006c046804f0021017e8d09176809f0d3402740358b2253048d080cc8037004400980110036313402f8c348037004400b865524e621849448038800f001c03b8b62800f019c003857d002249f400d400780ce024c00380050022006c16487c70f9e1ca43d580351526005c8738b90806b49340f58034812700440098b4e80a31d240064007800e023416487c70e52024c15d8a9f02220142047c1131521001e04682cb01ca195400b8011022e0f5c40090db000e54b481681a7093e468404741178022045c5b7886103d6023416487c70e520b7c088c1110761045e2708a9e81cb005c5508b77011a0b243e3872901ca2e748c3811113c503965eb8bc10a3219540728038806b00d40854113a30e2a4a04cc5070019021e04380991c15021e62780871ad6382a043c113010e376a089cccf1aa60d04345800d1692376c27a826b1bdd039619f80d6813303942a48c4f01321d2c6ed40999692333c0098def0232003404c9017074a345a072ce05189e00540728dda817b146405e410f8b6a0292086d105220213c48084107839e3cfa012c0250019000e00193128207000c8d141018006142a043c003010d00c6001803081f7000c22a40f980060a9a07bc00315e903d6001843481df000cb3240ed8006492a075c003248903a6001959881cf000c1bc40e5800623a2071c0032e5d0386001835081bb000c6c340db80063fca06cc0031ad1035e00192f881a7000cb1740d180065622067c003272503360018cf2818f000c98740c58006077a061c00326f902f60018f08816f000c9ad40b58006475a059c00329cd02c60019182815b000c8b940a9800619ca052c0030c8d026e2d98af1022a2b0204ccb491b16333caf18d52812b000c3208fc081235b9c4b8408d8022006e270801a80cb004c0c8401b800a019c04880990bba006c04a81eb0cba1f1c3e787290f560194888924d019a3362032c00501aa023415d8f0700ca2a4204cc9f3012b02440338655000a0f5c28d90a7242a0254450918f097a0c4ca2a85ef2b8a056204ac0030afa02549579663022d025685393e70006200424f82fa8123019c00d857d03720042039c5150019019e0498017002200140098c4725a606b202dc3972459)))) (q (q (ReplayFast.packedGroup 6 0x264036800b0616002401f8b8515363bbc39787ab010d003601c801314ba001c027800b061600e40098a1f07620264036866300122704006807313ea016c0f591970e4e1cbc3d58a71262a4dcc1d6843f0872049c08e8155227e13b42a6404f809e00e4009804114d9013e01c801317950036003800b0cc6003201cc0090072046408a89bf0072001c00980090016198c185804f21d601cc92b941f09364c549b9890301360f1c0f590c8809f004c5594039800e002c18580990072013c4f5804116a1013e003800b0cc6002415f83a523de0f1c02780730019013e6199373186900e6003800b0cc60024875804f057e0e948f78073078e00e4532937314c100e6003800b0026198c8758009009e0e9409182bf23de0f1c039830b00ba56ec01c9373044e37740478bc280bb01045e0404f800e002c1858009009e01cc0a894cd0f221cc416d82df057a07ac02d8d1519be3af49fe405b800e002c331868d00b9013e003800b0616198c0048cff19fa240c8da93728073001c005830b002601a2011c6392ce500462c781d48017001c00881270046002c8ce80130ee6048c6078ab3189a00e403040238022013c0938022809f001c272848d21d610fc63780890139008e005800900c6004c030811900c9002e00380110ee625dc093800b00460d04027808304760274003897700c6004c3b980090002022c08c805b172d027600383410db60d6c3b984e50d1a027405f90651669022e009806582463d8a02dc009002620dc08c820d1a85008e0058011024e002403180130ee6008c609808b1819008e00384e5237a123400589770ee6304c5a98c1100b641941cc8357176a032c5fb400b800e0044093897700c646742728013001601bc24691bd030201940918ab301261654011406f800e01bc8ce408b8afa04640ea8f6280df001c009812315660942032c0070012004c3468b5916c609ac0a2400b800e0044031812712ee004c3b984e50d1a0d040279413010608ec36d834506b601940058b35013a34fc037810b018233fc0658bc280df018c3b980ed020a4352005c00700120694005855301da1e9c39e914280cb001c1a086db06b60d1403180130d1a048c34a8f63014e0192031c00700261dcc031806f00224674093812300c22bdca0f803880c7018c037c01324b2001c00881270026048c272919d0d1a09442948ce910be2aec032c09d1669018e003919d0022004c3b984e50afa07540318a931536049c01f803880c71dcc045801300c601044e04063800e004c2be81d52dce46744bb801100121a340938039022a1a5455983410112018c4db4039800e1394004815104a205142464011800e1394057801100822712008c007002613940368009023202bc3b982672bd21cbc3c784b5093202ec1e3868d04d60044032806f12ee155c027857d007204dc67d80cb1ba101be00384e5002601b400481190ee6099caf4872f0f1e12d424c8727247602ec1e3868d04d60044160919d00ca155c2be80392342123415b855d0079019600384e5002601b4004868d04d602ec1e38dcf00ca039403980c100dd02be003801109ca004c3b98267001201b43468a9f04d605145df4011800e13940088b42814f001c00481a500162c8c0764011800e029c1a084e500261dcc133800900da1a3408c826b2bd203b4397800b0f1e0e7425a834506ae126483881010021029e00384e51891027e08184ab206d02662728006811f17540574009800e139415d8127001100a60a98f5e8013002426989a7116e001c0148b770012133c346857d014a012e07f813a8053010406a400981aa010400380d509ca023c02580092296198c18580130246041c5b38ce91ed600a477e82e5099a02cc7a2404b800e035427282bb011e198c009812300963bc404c80a70356027a053c11d1521027e0a483ce8133001c33184e5091a10fc006408f8026048c77b80070026048c2728ce9039502160ab82ba801b001c00990eb1566001c0069195010a022e02083ac810b001c06194cb0026048c8758979071a003404280e7232a022c08e861d1f110036003801301ce46548758979071a048c34681070132027c54d8a91011e0544393923b0019027e1d88b5d000e1a340d58f2d00e23c9426886808133001c00981070762048ca65826715262e5c5b481ab16fa3cb40a4908881171fccb228f5b1ea63d2c11b831b1e663c2c9f391d902b902167c587f3072e10f2001c053000501de96a800680df4e14246405981560162033c005227101660408153225d007600e810c806b029c01a910e809308c41d840459fb2054c7ef4043a19a054c86540358156442a018c00100b23adc42a80a6804b07f402483cc803b001405c401b800e198c079810d000a006c884910d1dbe0114809401b800e0204002905100620502003c013000e13a400d80bd006a20ac43f82a30039006e2748689000e0094042801a804b13a40038519161a035a006c139004a003201cc0730afa03942ab8099089a09849a84035800e146434480b6804b0c7c3404011827201da003c129025600d408f857d0086001c045809f11965ba40648160800f010c0128117002201bc01c811b02c6001c08a81b1203500e6037811f002200e40894043806a04ac00881130086022c009814e8087047c01a812b202e232c6b58121061e) (q (ReplayFast.packedGroup 6 0x78a00fc0010076008403184a9099a132c04a930300560e4c038801f21e100b600080230b26034400e80290206002c0298027165603840038063005a13342658045011e057c01582f30286010c02490f6805b008c2c9802900a6004c04c8073015a000c00a80b9282611840854029800204e403a8066804f01fc04d83b5014201d406c400b8002004c031807326e6035c2be80ed01ce002cadd945b00ae009605d80a88017000406b80630afa4dcc7eb801d01c2008c029807304160244009809903ee017c230800b2aca042c09c40078002008c009806300d20414003803f03ea56ec04a8011004e00949b9857d0c0211844854027ac6e15ec06c40258002018c03495bb004607d4082809900ee001c061801300e6030434884d105da002423080ce804700040318903004601a400380c7002a0324add80f91f71008e0008063120601cc0118015019256ec13680f9052d008e00080631206009404784d10996003c01140258002018c48182f3004719845b1401d80e60fc200cc09900de048ca0f80191e5a08dc78b401b80de048c0788ab31f15006604c805c8023000407780e3001f000417980f7010d0026000806300b200c2000c001011600240088019163e01cc05e800f00b6516c05a94930b1e132c00d8039086600dc30080c0803700040398019017a082c004800f0116016c05a8011163e0264265858f059a03ec1b4912500ea027ca2d94930b2a033421d8f2b0045003e0008073003202f4105808b0012004458f80990036123401c804f14be003c014401b8012000404580110032163c8fe80e9060900660098118802f0444b2e401180020064016801100260f92008c01700f201f403d8001011602644538801020a5a0c00880af115e20c200bc02d0032000400983e08003004c04c800900820424000803d091a10dc01b814d092a037c6378017004a0d8401380990a52123403984cb00ea027c00d801c804f002404c80410212000401e848d086e00dc0a6849501be31bc00b802505f2022c05a810f2b4500960458009011e021c26984cb0b7217cc18180b50c32015416782cb1326095a00bc009002e02c418340178132002485d8001007a12346378037092a037c0a680250082005c559805d2606264a00bc099001239b4000803d091a01cc00b801b817603d200bc099001242ec7368035000200f401b849501be00940d2808b1a224454035960309a6006a000c04102120264039800905c214cc74b84d5099a134401980db002e034404e808f012e00b41fd83bb068a0be4940861900d600040798183021a011c04080390202123489080df1dee474c87188af01aa0eb400a89c5022e009c290875103360dc2020c09900e6002409180931eba14cc74b84cd09a200cc040801701a23d9404e808f012e0fec1dd80390c323d84035848d1e1a0142019c08b006616dc2688096806f15142368096806b0024267887c805f004c1d9805326ae1184918400f810a12340078039022a3642011c0130102049c05189f8801b05640114009801a004c26a800901160184017803d233204ea017c009001a133c26a8099002614a421b80bf027e02cc8cc8e63004a54140534009801a026401a8529027e00bc21b84d50026088c01b8009020d00de0068099006a14a409f80ff01d202fc21b802f0446004c2c89505020d00d600684d5006a00f4030858f009603a2015c153015644d489e84f12045009601e8ce90009003e246943b0071003600980990232046c037811d001a03f401b8127007202fc00780d5016e0aa48728a1500c201b44e48ab3019600ac113400d823a048c0068f67004a01b4020811301aa020c51183a5019601d40694083823a3d9c036800d024e00e407880bf002a3d4404182a482370264083c12300de041c0538f1e82330264a0f812300ba003200fc01f16c100cead08118805700cc017802b255a4c0c1e98993002a1114054408d814e041c0464067811e0bb4052403180ce00c2071c2ef01c50466a7a809680cf05240334031a26601c48954011a1a600448af4009801200c2012c0090049045e0048192800f104c003401f8012007a051c0090145044e00486de822304cc0034105801252ba080c0090802001a07cc2fd000d03c600483dc81db080400340e78382001a072c1fb000d035e55380068193591c00340c780124b7a061c009255103067598006817f002442a40bda40e001a05dc009161902e60048aa4816f00242ba40b18f6a001a057c009038d029e00489d6813b5034003409ba86e001a04bd2f3000d023e86e800681174674003408980123cea043cedb000d01ce343800680df00240e2406d8bca001a034c00905650196004830c80c7198c00340618cbe001a02dd2c5000d00fe00480f080730024003803909ca071201cc00709ca001c00490510026016c7b1803f01aa0f342ba811900c601844df941f0bca00e41d882a921c24aa492b809707fe155c12d8dd280c700fc88b811d076101860038009078e00fc1d8806f002a01742f281690b2a08d411790e10002086c732405d8012271a02dc0130245013e59587df0b1e031a01fc00709ca004c00481c5024641440a38f62807300241428214800b001c09e866302820014825400d800e00242729318801700540544009801201040064009800e003402780390026) (ReplayFast.packedGroup 3 0x5600586410c86003c00a8f93011d0056000800b001e002404c8037092a037c05f810100c6004c17082f509be19ec091891901190046000800b00c600240808005013202fc33080a680130024005c00100e6134429980db05da023a003c0010006002c00380230026018c04c8073006e123421b849501be165c1e5864103ba15ec00880c10d22039409c95a501421134b41801b16c5000e011809900e6164c00a8003091a10fc012401581a20074b7a82cb06c2039c06280dc8007000401185930052002c029802701a22cac00e80e1000e018c0398103005a008400f80ad000603ac017801509be504c1388089023a))) (q (ReplayFast.packedGroup 2 0x1e0008013000a000c9a486c300160264031806f0032003455040058002002c00e801300c602641708009006e040405f849501be001400a80d101c2001c265808f05e6048c00d400780020264004801501a20074070800b00c604040028007006e125406f80bf05c2029400782cd00224f7c00dc919014d) (q (ReplayFast.packedGroup 1 0xbd404740038002004c002800307be4664005800909be04e400b93490d86018c04c806f0032001c22081e2801300140098003233201d41ca8017009a) (ReplayFast.packedGroup 0 0x20194001800109a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40757 : (runProg 6 (evenMask 217) (s40757,get4 s40757 0) p40757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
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
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h76 h78 h84 h90 h100 h107 h108 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u76 76),Z7330,(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4784 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,(R (R Z5216 u22 22) u50 50),Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),Z5830,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4150 u84 84),(R Z7512 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R Z4884 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),(R (R Z5341 u38 38) u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6885,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4340,(R Z7742 u28 28),(R u65 Z428 65)⟩,⟨(R Z1389 u123 123),(R Z4981 u78 78),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2334,(R Z5462 u38 38),Z2334,Z2334⟩,⟨Z3489,Z7051,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R Z4575 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R (R Z5090 u84 84) u100 100),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z5630,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7161,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4030 u76 76),Z7378,(R u65 Z24 65)⟩,⟨Z961,(R Z4805 u76 76),Z961,Z961⟩,⟨Z1905,(R Z5242 u22 22),Z1905,Z1905⟩,⟨(R u56 Z2885 56),Z6142,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4208 u22 22) u100 100),Z7571,(R u7 Z315 7)⟩,⟨Z1182,(R (R (R Z4915 u50 50) u78 78) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R (R Z5365 u38 38) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,Z6909,Z3333,Z3333⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4380 u38 38),Z7773,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5006 u38 38) u50 50) u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z5515 u50 50),Z2403,Z2403⟩,⟨Z3547,Z7073,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4680 u50 50) u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,(R Z5113 u84 84),Z1657,Z1657⟩,⟨Z2619,(R (R Z5666 u50 50) u100 100),Z2619,Z2619⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4068 u78 78),Z7436,(R u1 Z40 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4828 u76 76),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1963,(R Z5285 u22 22),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z6394,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4258 u90 90),Z7607,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R Z4938 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2173 108),(R Z5395 u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3380,Z6939,Z3380,Z3380⟩⟩,⟨⟨Z547,Z4443,Z7848,Z547⟩,⟨(R u126 Z1541 126),(R Z5037 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2441 127),(R Z5545 u50 50),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3595,(R Z7097 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4741 u76 76) u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1703 65),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R (R Z5703 u53 53) u100 100),Z2655,Z2655⟩,⟨Z3840,(R Z7252 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4114 u78 78),Z7465,(R u4 Z159 4)⟩,⟨Z1108,(R (R (R Z4853 u38 38) u50 50) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5320 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3116 108),Z6530,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4292 u50 50) u90 90),(R Z7692 u28 28),(R u71 Z368 71)⟩,⟨Z1341,(R Z4958 u78 78),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5431 u100 100),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3439,(R Z6996 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z649 u78 78),(R Z4506 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u127 Z1592 127),(R (R Z5068 u22 22) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2488,(R Z5593 u100 100),Z2488,Z2488⟩,⟨Z3639,(R Z7131 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4761 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R (R Z5194 u22 22) u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2685 56),(R (R Z5748 u38 38) u53 53),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨(R Z3927 u100 100),Z7293,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4002 u76 76) u100 100),Z7336,(R u1 Z12 1)⟩,⟨Z922,(R (R (R Z4788 u38 38) u76 76) u90 90),Z922,Z922⟩,⟨(R u4 Z1831 4),(R (R Z5223 u22 22) u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z5855 u50 50),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4168 u50 50) u84 84),Z7516,(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1148 7),(R (R (R Z4890 u50 50) u53 53) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R Z5346 u50 50) u90 90),Z2058,Z2058⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6889,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z440,(R Z4347 u50 50),(R Z7748 u28 28),Z440⟩,⟨(R Z1393 u123 123),(R Z4986 u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2344 u125 125),Z5481,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4627 u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,(R Z5095 u84 84),Z1642,Z1642⟩,⟨(R u121 Z2550 121),Z5636,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,Z7172,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4050 u78 78) u84 84),(R Z7401 u28 28),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z4811 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z5250 u22 22) u100 100),Z1919,Z1919⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6190,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4223 u22 22),Z7586,(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z4921 u22 22) u78 78) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5369 u38 38) u53 53) u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,Z6919,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4399 u50 50),Z7789,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R Z5013 u78 78),Z1478,Z1478⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5522 u100 100),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3564,Z7077,Z3564,Z3564⟩⟩,⟨⟨Z770,Z4703,Z770,Z770⟩,⟨(R u1 Z1666 1),(R Z5120 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z5680 u100 100),Z2632,Z2632⟩,⟨Z3760,(R Z7217 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4076 u78 78) u100 100),(R Z7444 u28 28),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z4834 u53 53) u76 76),Z1054,Z1054⟩,⟨(R Z1973 u118 118),(R (R Z5294 u22 22) u53 53),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4264 u90 90),Z7615,(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R (R Z4942 u78 78) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,(R Z5401 u90 90),Z2187,Z2187⟩,⟨Z3386,Z6948,Z3386,Z3386⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4463,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1555,(R (R Z5045 u50 50) u78 78),Z1555,Z1555⟩,⟨Z2454,Z5564,Z2454,Z2454⟩,⟨Z3610,Z7105,Z3610,Z3610⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4746 u76 76) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1714,(R Z5150 u84 84),Z1714,Z1714⟩,⟨(R Z2663 u123 123),(R Z5725 u38 38),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3860,Z7260,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4124 u22 22) u84 84),Z7472,(R u4 (R Z163 u3 3) 4)⟩,⟨Z1116,(R Z4860 u76 76),Z1116,Z1116⟩,⟨(R u71 Z2010 71),(R Z5325 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3202 126),Z6594,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,(R (R Z4300 u53 53) u90 90),Z7703,Z387⟩,⟨(R Z1363 u28 28),(R Z4964 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5439 u53 53),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3446,Z7011,Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z4531 u38 38) u50 50),Z654,Z654⟩,⟨(R u127 Z1598 127),(R (R Z5074 u84 84) u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2495,(R Z5601 u38 38),Z2495,Z2495⟩,⟨Z3645,Z7138,Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R (R Z4768 u22 22) u76 76) u90 90),Z859,Z859⟩,⟨(R Z1764 u100 100),(R (R Z5198 u22 22) u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5772,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R (R Z3975 u76 76) u78 78),(R Z7297 u28 28),(R (R Z3975 u76 76) u78 78),(R (R Z3975 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u76 76),(R Z7354 u28 28),(R u1 Z16 1)⟩,⟨Z935,(R (R (R Z4793 u50 50) u76 76) u90 90),Z935,Z935⟩,⟨Z1871,(R Z5230 u22 22),Z1871,Z1871⟩,⟨(R u127 Z2865 127),Z6054,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4182 u84 84),(R Z7526 u28 28),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5352 u38 38) u90 90) u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4355 u53 53),(R Z7754 u28 28),Z452⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4992 u78 78) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2377 126),Z5489,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,Z7063,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),Z4654,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,(R Z5102 u84 84),Z1649,Z1649⟩,⟨Z2590,(R (R Z5653 u38 38) u100 100),Z2590,Z2590⟩,⟨Z3715,Z7181,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4056 u22 22) u78 78),Z7412,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4816 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1923,(R (R Z5256 u22 22) u100 100),Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z6266,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4231 u22 22) u50 50),(R Z7591 u28 28),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4926 u22 22) u38 38) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R (R Z5376 u50 50) u90 90),Z2136,Z2136⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u3 3),Z4415,Z7809,(R Z514 u3 3)⟩,⟨Z1490,(R (R Z5017 u53 53) u78 78),Z1490,Z1490⟩,⟨(R u127 Z2430 127),(R Z5527 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3570,Z7082,Z3570,Z3570⟩⟩,⟨⟨Z777,(R (R (R Z4733 u76 76) u78 78) u84 84),Z777,Z777⟩,⟨(R u1 Z1675 1),(R (R Z5130 u84 84) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z5685 u100 100),Z2640,Z2640⟩,⟨Z3784,Z7225,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u78 78),(R Z7448 u28 28),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z4841 u76 76) u100 100),Z1070,Z1070⟩,⟨Z1977,(R Z5305 u22 22),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6450,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4272 u38 38) u90 90),Z7630,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1279 121),(R (R Z4947 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5410 u90 90),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z615,(R Z4482 u100 100),Z615,Z615⟩,⟨(R Z1578 u63 63),(R (R Z5058 u22 22) u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5570,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3615,(R Z7118 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5165 u84 84),Z1743,Z1743⟩,⟨(R u56 Z2671 56),(R Z5733 u38 38),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3864,Z7270,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4131 u84 84),Z7490,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z4864 u53 53) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5330 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),Z6634,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4316,Z7713,(R u1 Z401 1)⟩,⟨Z1370,(R Z4969 u78 78),Z1370,Z1370⟩,⟨Z2310,(R Z5447 u100 100),Z2310,Z2310⟩,⟨Z3454,Z7038,Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4540 u38 38) u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5078 u84 84) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z5609,Z2500,Z2500⟩,⟨Z3656,Z7147,Z3656,Z3656⟩⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R (R Z4772 u22 22) u76 76) u100 100),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5203 u22 22) u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z5781,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨(R (R Z3983 u22 22) u76 76),Z7305,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u76 76),(R Z7360 u28 28),(R u65 Z20 65)⟩,⟨(R Z943 u3 3),(R Z4799 u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1899,(R Z5237 u22 22),Z1899,Z1899⟩,⟨(R Z2874 u120 120),Z6118,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4196 u22 22),Z7547,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4910 u38 38) u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R (R Z5357 u50 50) u90 90) u100 100),Z2083,Z2083⟩,⟨Z3322,Z6898,Z3322,Z3322⟩⟩,⟨⟨Z459,Z4372,(R Z7762 u28 28),Z459⟩,⟨Z1447,(R (R Z4997 u78 78) u100 100),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z5501,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7069,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),Z4667,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,(R Z5107 u84 84),Z1653,Z1653⟩,⟨(R Z2608 u118 118),(R (R (R Z5659 u38 38) u53 53) u100 100),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3739,Z7194,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4063 u78 78),Z7418,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4821 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1955,(R Z5269 u22 22),Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6350,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4247 u22 22),(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4931 u22 22) u50 50) u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5390 u90 90),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨Z531,Z4431,Z7825,Z531⟩,⟨(R Z1498 u125 125),(R Z5031 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),(R (R Z5536 u38 38) u50 50),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3579,Z7090,Z3579,Z3579⟩⟩,⟨⟨Z782,(R (R Z4737 u76 76) u78 78),Z782,Z782⟩,⟨(R u65 Z1695 65),(R (R (R Z5134 u53 53) u84 84) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z5691 u100 100),Z2646,Z2646⟩,⟨Z3829,Z7243,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4095 u78 78),Z7454,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,(R (R (R Z4845 u53 53) u76 76) u100 100),Z1075,Z1075⟩,⟨(R u7 Z1987 7),(R (R Z5315 u90 90) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6506,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u90 90),Z7667,(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4953 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),(R Z5420 u38 38),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,Z6984,Z3427,Z3427⟩⟩,⟨⟨Z641,(R (R Z4491 u50 50) u100 100),Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R Z5063 u22 22) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2484,(R Z5588 u100 100),Z2484,Z2484⟩,⟨Z3620,Z7123,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5178 u50 50) u84 84),Z1756,Z1756⟩,⟨Z2675,(R (R (R Z5739 u38 38) u50 50) u53 53),Z2675,Z2675⟩,⟨Z3881,Z7276,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u84 84) u100 100),Z7498,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4878 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5335 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3247 127),Z6686,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4327 u38 38),(R Z7734 u28 28),(R u65 Z421 65)⟩,⟨Z1378,(R (R Z4975 u53 53) u78 78),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5452 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7045,Z3470,Z3470⟩⟩,⟨⟨Z705,Z4564,Z705,Z705⟩,⟨Z1633,(R (R Z5083 u84 84) u90 90),Z1633,Z1633⟩,⟨(R u57 Z2522 57),(R Z5613 u53 53),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,Z7155,Z3665,Z3665⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4777 u22 22) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5210 u22 22) u100 100),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2764,(R Z5819 u53 53),Z2764,Z2764⟩,⟨(R Z3990 u76 76),Z7321,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u76 76),Z7331,(R u1 Z5 1)⟩,⟨Z917,(R (R Z4785 u76 76) u90 90),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5217 u22 22),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2771 u125 125),(R Z5833 u53 53),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4152 u84 84),Z7513,(R Z268 u22 22)⟩,⟨(R u7 Z1143 7),(R (R Z4885 u53 53) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),(R Z5342 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6886,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,(R Z7743 u28 28),(R u65 Z430 65)⟩,⟨(R Z1390 u123 123),(R Z4983 u78 78),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2336,Z5465,Z2336,Z2336⟩,⟨Z3491,Z7053,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,(R (R Z5091 u38 38) u84 84),Z1639,Z1639⟩,⟨(R u121 Z2544 121),(R Z5632 u50 50),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3692,Z7164,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4042 u76 76),Z7381,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z4806 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1908,(R Z5245 u22 22),Z1908,Z1908⟩,⟨(R u56 Z2888 56),Z6150,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4212 u22 22) u38 38),(R Z7578 u28 28),(R u7 Z316 7)⟩,⟨Z1187,(R (R Z4916 u78 78) u84 84),Z1187,Z1187⟩,⟨(R u121 Z2117 121),(R (R Z5366 u38 38) u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,Z6910,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4383,Z7776,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5007 u38 38) u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2405,Z5516,Z2405,Z2405⟩,⟨Z3548,Z7074,Z3548,Z3548⟩⟩,⟨⟨Z754,(R Z4688 u50 50),Z754,Z754⟩,⟨Z1658,(R (R Z5115 u84 84) u100 100),Z1658,Z1658⟩,⟨Z2620,(R Z5667 u100 100),Z2620,Z2620⟩,⟨Z3756,Z7208,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4071 u78 78),Z7437,(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R Z4830 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,(R (R Z5286 u22 22) u50 50),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z6398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4259 u90 90),Z7609,(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R Z4939 u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),(R (R Z5397 u50 50) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3382,Z6941,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z548 4),(R Z4447 u50 50),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5038 u53 53) u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u127 Z2443 127),Z5546,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3596,Z7100,Z3596,Z3596⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4743 u76 76) u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R Z5711 u38 38) u50 50),Z2658,Z2658⟩,⟨Z3854,(R Z7254 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4115 u78 78),Z7466,(R u4 Z160 4)⟩,⟨Z1110,(R (R Z4854 u38 38) u76 76),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R (R Z5321 u50 50) u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3117 108),(R Z6538 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4295 u90 90),(R Z7694 u28 28),(R u71 Z369 71)⟩,⟨Z1352,(R (R Z4960 u50 50) u78 78),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5433,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3441,(R Z6999 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u78 78),(R Z4508 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1594 127),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2489,(R (R Z5594 u53 53) u100 100),Z2489,Z2489⟩,⟨Z3641,(R Z7132 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4762 u50 50) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R (R Z5195 u22 22) u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2686,Z5761,Z2686,Z2686⟩,⟨(R Z3931 u38 38),Z7294,(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4004 u76 76) u100 100),Z7337,(R u1 Z13 1)⟩,⟨Z924,(R (R Z4789 u76 76) u90 90),Z924,Z924⟩,⟨(R u4 Z1834 4),(R (R Z5224 u22 22) u38 38),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u127 Z2862 127),(R (R Z5858 u50 50) u53 53),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z285,(R Z4170 u84 84),Z7517,Z285⟩,⟨(R u7 Z1149 7),(R (R Z4892 u50 50) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5347 u90 90),Z2071,Z2071⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6890,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z446,(R Z4348 u50 50),(R Z7749 u28 28),Z446⟩,⟨Z1427,(R (R Z4987 u53 53) u78 78),Z1427,Z1427⟩,⟨(R Z2345 u125 125),(R Z5482 u50 50),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3503,Z7057,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R Z5097 u84 84),Z1643,Z1643⟩,⟨(R u121 Z2551 121),(R Z5641 u50 50),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,Z7176,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u78 78) u84 84),Z7404,(R u65 Z29 65)⟩,⟨Z969,(R Z4813 u76 76),Z969,Z969⟩,⟨Z1920,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1920,Z1920⟩,⟨(R u56 Z2897 56),Z6202,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4224 u22 22),(R Z7588 u28 28),(R u71 Z320 71)⟩,⟨(R Z1203 u22 22),(R (R Z4922 u22 22) u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5371 u38 38) u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4403,Z7798,Z493⟩,⟨Z1484,(R Z5014 u78 78),Z1484,Z1484⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5524 u100 100),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3566,Z7079,Z3566,Z3566⟩⟩,⟨⟨Z771,Z4704,Z771,Z771⟩,⟨(R u1 Z1669 1),(R Z5122 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2633,(R (R Z5681 u50 50) u100 100),Z2633,Z2633⟩,⟨Z3762,Z7219,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4079 u38 38) u78 78),(R Z7445 u28 28),(R u65 Z67 65)⟩,⟨Z1056,(R Z4836 u76 76),Z1056,Z1056⟩,⟨(R Z1974 u118 118),(R Z5296 u22 22),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6422,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u90 90) u100 100),Z7616,(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z4944 u78 78) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5403 u50 50) u90 90),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3388,Z6952,Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z4470 u38 38) u100 100),Z599,Z599⟩,⟨Z1564,(R Z5049 u78 78),Z1564,Z1564⟩,⟨Z2463,(R Z5566 u50 50),Z2463,Z2463⟩,⟨Z3611,Z7107,Z3611,Z3611⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4747 u53 53) u76 76) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1734 u38 38),(R (R Z5151 u50 50) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2664 u123 123),(R (R Z5726 u38 38) u50 50),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3861,Z7265,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4126 u84 84) u90 90),Z7474,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1119,(R Z4861 u76 76),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z5327 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),Z6602,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),Z7707,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z4966 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z5443 u38 38) u100 100),Z2295,Z2295⟩,⟨Z3447,Z7017,Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R Z4532 u38 38) u50 50),Z657,Z657⟩,⟨Z1600,(R (R Z5075 u84 84) u90 90),Z1600,Z1600⟩,⟨(R u108 Z2497 108),(R (R Z5602 u38 38) u50 50),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3647,Z7140,Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z4769 u22 22) u76 76),Z864,Z864⟩,⟨Z1765,(R (R Z5200 u22 22) u90 90),Z1765,Z1765⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z5774 u50 50),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨(R (R Z3976 u76 76) u78 78),Z7300,(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4012 u76 76),(R Z7355 u28 28),(R u1 Z17 1)⟩,⟨(R Z938 u3 3),(R (R Z4794 u76 76) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5231 u22 22) u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u127 Z2866 127),Z6058,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4184 u84 84),(R Z7528 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z4907 u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R (R Z5353 u90 90) u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z453,(R Z4356 u53 53),(R Z7757 u28 28),Z453⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4994 u78 78) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5494 u50 50),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z7065,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),Z4655,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,(R (R Z5103 u84 84) u100 100),Z1650,Z1650⟩,⟨Z2596,(R (R Z5655 u38 38) u100 100),Z2596,Z2596⟩,⟨Z3733,Z7182,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4058 u78 78) u90 90),(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4818 u76 76),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z6310 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4235 u22 22),(R Z7592 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4927 u22 22) u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5377 u90 90),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4422 u100 100),Z7810,(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1495 u125 125),(R Z5019 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2431,(R (R Z5528 u53 53) u100 100),Z2431,Z2431⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩,⟨⟨Z778,(R (R (R Z4734 u22 22) u76 76) u78 78),Z778,Z778⟩,⟨(R u65 Z1689 65),(R (R Z5131 u84 84) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,(R (R Z5687 u50 50) u100 100),Z2642,Z2642⟩,⟨Z3789,(R Z7238 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4091 u78 78),(R Z7450 u28 28),(R u65 Z71 65)⟩,⟨Z1072,(R (R Z4842 u76 76) u100 100),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R (R Z5308 u22 22) u53 53),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z6494 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4274 u90 90),Z7636,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z4948 u53 53) u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5413 u53 53) u90 90),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3422,Z6964,Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z4484 u100 100),Z620,Z620⟩,⟨Z1580,(R (R Z5059 u22 22) u84 84),Z1580,Z1580⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5575 u50 50),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3616,Z7119,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4753 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z5166 u50 50) u84 84),Z1744,Z1744⟩,⟨(R u56 Z2672 56),(R (R Z5734 u38 38) u53 53),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3866,Z7272,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),(R Z7491 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),(R Z4866 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5332 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6646,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4319,Z7715,(R u1 Z402 1)⟩,⟨Z1372,(R Z4971 u78 78),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5448 u50 50) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7040,Z3456,Z3456⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4547 u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5080 u84 84) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z5610,Z2504,Z2504⟩,⟨Z3658,Z7149,Z3658,Z3658⟩⟩,⟨⟨Z897,(R (R (R Z4773 u22 22) u38 38) u76 76),Z897,Z897⟩,⟨(R Z1788 u3 3),(R (R (R Z5204 u22 22) u53 53) u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2757,(R Z5784 u53 53),Z2757,Z2757⟩,⟨(R (R Z3984 u22 22) u76 76),Z7309,(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u76 76),Z7370,(R u65 Z21 65)⟩,⟨Z954,(R Z4800 u76 76),Z954,Z954⟩,⟨Z1900,(R Z5239 u22 22),Z1900,Z1900⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6122,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4199 u22 22),Z7559,(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z4911 u78 78) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R (R Z5358 u90 90) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z6899,Z3323,Z3323⟩⟩,⟨⟨Z460,(R Z4374 u100 100),(R Z7766 u28 28),Z460⟩,⟨Z1461,(R (R (R Z4998 u53 53) u78 78) u100 100),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R Z5509 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7070,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z4675 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5108 u84 84),Z1654,Z1654⟩,⟨(R Z2611 u118 118),(R (R Z5661 u38 38) u100 100),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3741,Z7195,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4064 u78 78),Z7421,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z992 u28 28),(R (R Z4822 u53 53) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1957,(R (R Z5271 u22 22) u50 50),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6358,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4248 u22 22),Z7598,(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4933 u22 22) u53 53) u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 Z2164 108),(R (R Z5391 u50 50) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z535 107),Z4432,Z7826,(R u107 Z535 107)⟩,⟨(R Z1499 u125 125),(R (R Z5032 u53 53) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2438 107),(R (R Z5538 u38 38) u53 53),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,Z7092,Z3589,Z3589⟩⟩,⟨⟨Z783,(R (R Z4738 u76 76) u78 78),Z783,Z783⟩,⟨(R u65 Z1698 65),(R (R Z5136 u84 84) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R Z5693 u50 50) u100 100),Z2649,Z2649⟩,⟨Z3830,Z7246,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4103 u78 78),Z7459,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z4847 u76 76) u100 100),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R (R Z5316 u38 38) u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6510,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4284 u90 90),Z7668,(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4954 u78 78) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),Z5421,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,Z6985,Z3428,Z3428⟩⟩,⟨⟨Z644,(R Z4494 u100 100),Z644,Z644⟩,⟨(R u127 Z1589 127),(R (R Z5065 u22 22) u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2485 108),(R Z5590 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3632,Z7126,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5181 u50 50) u84 84),Z1757,Z1757⟩,⟨Z2676,(R (R Z5741 u38 38) u50 50),Z2676,Z2676⟩,⟨(R Z3895 u76 76),Z7278,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4144 u84 84) u100 100),Z7499,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4879 u53 53) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R (R Z5336 u53 53) u90 90),Z2024,Z2024⟩,⟨(R u127 Z3257 127),Z6702,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R Z7736 u28 28),(R u65 Z422 65)⟩,⟨Z1379,(R Z4977 u78 78),Z1379,Z1379⟩,⟨Z2323,(R Z5457 u38 38),Z2323,Z2323⟩,⟨Z3471,Z7046,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4567 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1634,(R (R Z5086 u84 84) u90 90),Z1634,Z1634⟩,⟨(R u121 Z2535 121),Z5615,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7156,Z3670,Z3670⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4778 u22 22) u50 50) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),(R (R Z5211 u22 22) u38 38),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5821,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z3992 u76 76),(R Z7322 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3999 u76 76),Z7332,(R u1 Z6 1)⟩,⟨Z918,(R (R Z4786 u76 76) u90 90),Z918,Z918⟩,⟨(R u4 Z1825 4),(R (R Z5218 u22 22) u53 53),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2825,(R Z5841 u50 50),Z2825,Z2825⟩⟩,⟨⟨(R Z269 u38 38),(R Z4160 u84 84),Z7514,(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),(R Z4887 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5344 u90 90),Z2048,Z2048⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6887,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R Z7745 u28 28),(R u65 Z431 65)⟩,⟨(R Z1391 u123 123),(R Z4984 u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2339,(R Z5467 u50 50),Z2339,Z2339⟩,⟨Z3498,Z7054,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),Z4623,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R Z5092 u84 84),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z5633,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7165,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4043 u76 76),Z7390,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z4807 u50 50) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R (R (R Z5247 u22 22) u38 38) u100 100),Z1911,Z1911⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6162,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4215 u22 22),Z7581,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u56 Z1189 56),(R (R (R Z4917 u53 53) u78 78) u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2119 121),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z6912,Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4384,Z7777,(R (R Z490 u76 76) u90 90)⟩,⟨Z1475,(R (R (R Z5008 u38 38) u53 53) u78 78),Z1475,Z1475⟩,⟨(R Z2423 u43 43),Z5519,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨Z758,(R Z4695 u53 53),Z758,Z758⟩,⟨Z1659,(R Z5117 u84 84),Z1659,Z1659⟩,⟨Z2623,(R (R Z5668 u53 53) u100 100),Z2623,Z2623⟩,⟨Z3757,Z7210,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4072 u78 78),Z7439,(R u1 Z42 1)⟩,⟨Z1051,(R (R Z4832 u50 50) u76 76),Z1051,Z1051⟩,⟨Z1968,(R Z5290 u22 22),Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6402,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4260 u90 90),Z7612,Z334⟩,⟨(R u57 Z1248 57),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),(R Z5398 u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3384,Z6944,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z551 4),Z4451,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,(R Z5040 u78 78),Z1553,Z1553⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5549,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3606,Z7102,Z3606,Z3606⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4744 u76 76) u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1706,(R (R Z5146 u38 38) u84 84),Z1706,Z1706⟩,⟨(R Z2660 u123 123),(R (R Z5713 u38 38) u53 53),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3858,(R Z7255 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4116 u78 78),Z7468,(R u4 Z161 4)⟩,⟨Z1113,(R (R (R Z4855 u38 38) u53 53) u76 76),Z1113,Z1113⟩,⟨(R u7 Z1997 7),(R Z5322 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u123 123),(R Z6542 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4296 u90 90),(R Z7695 u28 28),(R u71 Z370 71)⟩,⟨Z1358,(R Z4961 u78 78),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5435,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3443,Z7002,Z3443,Z3443⟩⟩,⟨⟨Z651,(R Z4515 u38 38),Z651,Z651⟩,⟨(R u127 Z1595 127),(R (R Z5071 u22 22) u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 Z2491 108),(R Z5596 u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3642,(R Z7134 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R (R (R Z5196 u22 22) u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2694,Z5763,Z2694,Z2694⟩,⟨Z3947,Z7295,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4006 u38 38) u76 76),Z7346,(R u1 Z14 1)⟩,⟨Z926,(R (R Z4791 u76 76) u90 90),Z926,Z926⟩,⟨(R u4 Z1837 4),(R Z5225 u22 22),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2863,(R Z5864 u53 53),Z2863,Z2863⟩⟩,⟨⟨Z289,(R Z4172 u84 84),Z7520,Z289⟩,⟨(R u71 Z1158 71),(R Z4896 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5348 u53 53) u90 90),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3303 126),(R Z6891 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z447,Z4351,(R Z7751 u28 28),Z447⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4989 u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u125 125),(R Z5484 u53 53),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4635 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R (R Z5098 u53 53) u84 84),Z1644,Z1644⟩,⟨Z2556,Z5645,Z2556,Z2556⟩,⟨Z3712,(R Z7178 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4054 u22 22) u78 78),Z7406,(R u65 Z30 65)⟩,⟨Z971,(R (R Z4814 u76 76) u100 100),Z971,Z971⟩,⟨Z1921,(R (R Z5253 u22 22) u100 100),Z1921,Z1921⟩,⟨(R (R u56 Z2903 56) u64 64),Z6206,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4227 u22 22),(R Z7589 u28 28),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z4924 u22 22) u78 78),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z5374 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6922 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z496,(R Z4407 u53 53),Z7800,Z496⟩,⟨Z1485,(R (R Z5015 u50 50) u78 78),Z1485,Z1485⟩,⟨(R u107 Z2428 107),(R Z5525 u100 100),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3568,Z7080,Z3568,Z3568⟩⟩,⟨⟨Z773,(R Z4715 u53 53),Z773,Z773⟩,⟨(R u1 Z1672 1),(R (R (R Z5127 u38 38) u84 84) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z5682 u100 100),Z2634,Z2634⟩,⟨Z3763,Z7220,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u78 78),(R Z7446 u28 28),(R u65 Z68 65)⟩,⟨Z1058,(R (R (R Z4838 u38 38) u76 76) u100 100),Z1058,Z1058⟩,⟨(R Z1975 u118 118),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6430,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4268 u90 90) u100 100),Z7625,(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z4945 u78 78) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3390,Z6954,Z3390,Z3390⟩⟩,⟨⟨Z602,(R (R Z4472 u38 38) u100 100),Z602,Z602⟩,⟨Z1574,(R (R Z5052 u53 53) u78 78),Z1574,Z1574⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5567,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4749 u76 76) u78 78),Z811,Z811⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5152 u84 84),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2665 u123 123),(R Z5730 u38 38),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3862,Z7266,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4128 u84 84) u90 90),Z7481,(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1124 u118 118),(R (R Z4862 u50 50) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z5328 u90 90) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),Z6610,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),Z7709,(R u1 Z392 1)⟩,⟨Z1368,(R (R Z4967 u78 78) u100 100),Z1368,Z1368⟩,⟨Z2306,(R Z5444 u100 100),Z2306,Z2306⟩,⟨Z3451,Z7029,Z3451,Z3451⟩⟩,⟨⟨Z663,(R Z4535 u38 38),Z663,Z663⟩,⟨Z1606,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u108 Z2498 108),(R (R Z5604 u38 38) u53 53),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3649,Z7143,Z3649,Z3649⟩⟩,⟨⟨Z866,(R (R Z4770 u22 22) u76 76),Z866,Z866⟩,⟨Z1768,(R (R Z5201 u22 22) u90 90),Z1768,Z1768⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z5775 u50 50) u53 53),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7301,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4018 u76 76),(R Z7357 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z940 u3 3),(R (R (R Z4795 u53 53) u76 76) u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5233 u22 22),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u127 Z2868 127),Z6074,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4191 u22 22) u90 90),(R Z7529 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z4908 u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5355 u90 90) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z456,Z4363,(R Z7760 u28 28),Z456⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4995 u78 78) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2382 126),(R (R Z5495 u50 50) u53 53),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z7066,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R Z4659 u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,(R (R Z5104 u38 38) u84 84),Z1651,Z1651⟩,⟨Z2602,(R (R (R Z5657 u38 38) u50 50) u100 100),Z2602,Z2602⟩,⟨Z3735,Z7183,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4059 u78 78) u90 90),Z7415,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4819 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1952,Z1952⟩,⟨(R u57 Z2946 57),Z6322,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4239 u22 22) u53 53),(R Z7594 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4929 u22 22) u78 78),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5378 u53 53) u90 90),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4424 u100 100),Z7821,(R (R Z518 u3 3) u43 43)⟩,⟨(R Z1496 u125 125),(R Z5029 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5530 u100 100),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3574,(R Z7085 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z779,(R (R (R Z4735 u76 76) u78 78) u90 90),Z779,Z779⟩,⟨(R u65 Z1692 65),(R (R (R Z5132 u50 50) u84 84) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,(R Z5688 u100 100),Z2643,Z2643⟩,⟨Z3823,Z7240,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4092 u78 78),(R Z7451 u28 28),(R Z87 u68 68)⟩,⟨Z1073,(R (R (R Z4843 u50 50) u76 76) u100 100),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R Z5313 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6498,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u90 90),(R Z7647 u28 28),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),(R (R Z4950 u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5418,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3424,Z6966,Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4486 u100 100),Z621,Z621⟩,⟨(R u127 Z1583 127),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 Z2481 108),Z5579,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3618,Z7121,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4754 u76 76) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1746,(R Z5170 u84 84),Z1746,Z1746⟩,⟨(R u56 Z2673 56),(R Z5736 u38 38),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3868,Z7273,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4138 u84 84),Z7494,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),(R Z4876 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5333 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3245 127),Z6666,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4322 u100 100),Z7716,(R u65 Z415 65)⟩,⟨Z1373,(R Z4972 u78 78),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5449 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z7042,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4559,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5081 u84 84) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,(R Z5611 u50 50),Z2507,Z2507⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩,⟨⟨Z909,(R (R Z4774 u22 22) u76 76),Z909,Z909⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5206 u22 22) u90 90),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2758,(R Z5817 u50 50),Z2758,Z2758⟩,⟨(R (R Z3986 u76 76) u90 90),Z7313,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u76 76),Z7372,(R u65 Z22 65)⟩,⟨Z956,(R (R Z4801 u76 76) u100 100),Z956,Z956⟩,⟨Z1902,(R Z5240 u22 22),Z1902,Z1902⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6126,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4200 u22 22),Z7564,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z4913 u78 78) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5359 u53 53) u90 90) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4376 u100 100),(R Z7768 u28 28),Z462⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5000 u78 78) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2396 u78 78),Z5511,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3545,Z7071,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z4676 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,(R (R Z5109 u50 50) u84 84),Z1655,Z1655⟩,⟨(R Z2612 u118 118),(R Z5664 u100 100),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3750,Z7197,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4066 u78 78),Z7427,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4824 u76 76),Z1023,Z1023⟩,⟨Z1959,(R (R Z5273 u22 22) u53 53),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6374,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4255 u90 90),Z7603,(R u71 Z330 71)⟩,⟨Z1235,(R (R Z4935 u22 22) u78 78),Z1235,Z1235⟩,⟨(R u108 Z2166 108),(R Z5392 u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3376,Z6935,Z3376,Z3376⟩⟩,⟨⟨(R u107 Z538 107),Z4439,Z7830,(R u107 Z538 107)⟩,⟨(R u126 Z1530 126),(R Z5034 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5540 u38 38),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3591,Z7093,Z3591,Z3591⟩⟩,⟨⟨Z794,(R (R (R Z4739 u76 76) u78 78) u100 100),Z794,Z794⟩,⟨(R u65 Z1700 65),(R (R Z5140 u38 38) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R (R (R Z5694 u50 50) u53 53) u100 100),Z2651,Z2651⟩,⟨Z3833,(R Z7249 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4107 u53 53) u78 78),Z7461,(R u4 Z156 4)⟩,⟨Z1105,(R (R Z4849 u38 38) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5317 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6514,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4288 u90 90),(R Z7689 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4955 u38 38) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2233 107),Z5424,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,Z6990,Z3430,Z3430⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4498 u53 53) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1590,(R (R Z5066 u22 22) u84 84),Z1590,Z1590⟩,⟨(R u108 Z2486 108),(R Z5591 u100 100),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3633,(R Z7129 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4758 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5188 u53 53) u84 84),Z1758,Z1758⟩,⟨(R u56 Z2683 56),(R (R Z5743 u38 38) u53 53),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z3903 u84 84),Z7284,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4146 u38 38) u84 84),Z7501,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4881 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5338 u90 90),Z2030,Z2030⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6710,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R Z7739 u28 28),(R u65 Z424 65)⟩,⟨Z1381,(R (R Z4979 u78 78) u100 100),Z1381,Z1381⟩,⟨Z2325,(R (R Z5458 u38 38) u50 50),Z2325,Z2325⟩,⟨Z3472,Z7048,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R Z4568 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,(R Z5088 u84 84),Z1635,Z1635⟩,⟨(R u121 Z2538 121),Z5625,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,Z7158,Z3689,Z3689⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4780 u22 22) u53 53) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5212 u22 22),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5824 u50 50) u53 53),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z3994 u76 76),Z7325,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4000 u76 76),(R Z7333 u28 28),(R u1 Z7 1)⟩,⟨Z919,(R (R (R Z4787 u76 76) u90 90) u100 100),Z919,Z919⟩,⟨(R u4 Z1828 4),(R Z5220 u22 22),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2831 56),Z5845,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4162 u84 84),Z7515,(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z4889 u50 50) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),(R Z5345 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6888,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z436,Z4344,(R Z7746 u28 28),Z436⟩,⟨(R Z1392 u123 123),(R (R Z4985 u50 50) u78 78),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2342 u125 125),Z5468,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3500,Z7055,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,(R Z5094 u84 84),Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z5634 u53 53),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7170,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4044 u76 76),Z7398,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z4809 u53 53) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,(R (R Z5248 u22 22) u100 100),Z1914,Z1914⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6166,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4216 u22 22),Z7583,(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R (R Z4919 u78 78) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5368 u38 38) u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3339,Z6918,Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4391,Z7780,(R (R Z491 u78 78) u90 90)⟩,⟨Z1476,(R (R Z5010 u38 38) u78 78),Z1476,Z1476⟩,⟨(R Z2425 u63 63),(R (R Z5521 u38 38) u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3563,Z7076,Z3563,Z3563⟩⟩,⟨⟨Z761,(R Z4696 u53 53),Z761,Z761⟩,⟨(R u1 Z1663 1),(R Z5119 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,(R Z5670 u100 100),Z2629,Z2629⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4074 u78 78) u100 100),Z7442,(R u1 Z44 1)⟩,⟨Z1053,(R Z4833 u76 76),Z1053,Z1053⟩,⟨(R Z1971 u118 118),(R (R Z5292 u22 22) u50 50),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6406,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4263 u90 90),Z7613,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z4941 u38 38) u78 78) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R (R Z5399 u53 53) u90 90),Z2180,Z2180⟩,⟨Z3385,Z6947,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z557 4),(R Z4455 u53 53),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1554,(R (R Z5042 u50 50) u78 78),Z1554,Z1554⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5559,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3609,Z7104,Z3609,Z3609⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4745 u50 50) u76 76) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1712,(R Z5149 u84 84),Z1712,Z1712⟩,⟨(R Z2661 u123 123),(R Z5715 u38 38),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3859,Z7258,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4123 u22 22) u84 84),Z7469,(R u4 (R Z162 u3 3) 4)⟩,⟨Z1114,(R (R Z4857 u38 38) u76 76),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5323 u53 53) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3200 126),(R Z6562 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4298 u53 53) u90 90),Z7698,(R Z386 u68 68)⟩,⟨Z1359,(R (R Z4962 u53 53) u78 78),Z1359,Z1359⟩,⟨(R u108 Z2280 108),Z5438,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3445,Z7009,Z3445,Z3445⟩⟩,⟨⟨Z653,(R Z4523 u38 38),Z653,Z653⟩,⟨(R u127 Z1597 127),(R (R Z5073 u84 84) u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 Z2493 108),(R Z5598 u38 38),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3644,(R Z7135 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4766 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1763,Z1763⟩,⟨(R (R Z2713 u100 100) u120 120),Z5766,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨(R (R Z3974 u76 76) u78 78),Z7296,(R (R Z3974 u76 76) u78 78),(R (R Z3974 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),Z7347,(R u1 Z15 1)⟩,⟨Z932,(R (R Z4792 u76 76) u90 90),Z932,Z932⟩,⟨(R Z1839 u44 44),(R (R Z5229 u22 22) u50 50),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2864,Z6030,Z2864,Z2864⟩⟩,⟨⟨Z292,(R (R Z4176 u53 53) u84 84),(R Z7524 u28 28),Z292⟩,⟨(R u71 Z1161 71),(R (R Z4899 u53 53) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5350 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3306 126),Z6892,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z450,Z4352,(R Z7752 u28 28),Z450⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4991 u38 38) u78 78) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z5486,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,(R Z5100 u84 84),Z1646,Z1646⟩,⟨Z2589,(R Z5648 u53 53),Z2589,Z2589⟩,⟨Z3713,Z7180,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4055 u22 22) u78 78),Z7409,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z4815 u38 38) u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1922,(R (R (R Z5254 u22 22) u53 53) u100 100),Z1922,Z1922⟩,⟨(R u57 Z2940 57),Z6226,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4228 u22 22),(R Z7590 u28 28),(R u71 Z322 71)⟩,⟨Z1222,(R (R (R Z4925 u22 22) u78 78) u100 100),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z5375 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4408 u53 53),Z7801,Z499⟩,⟨Z1487,(R Z5016 u78 78),Z1487,Z1487⟩,⟨Z2429,(R (R Z5526 u50 50) u100 100),Z2429,Z2429⟩,⟨Z3569,Z7081,Z3569,Z3569⟩⟩,⟨⟨Z774,(R Z4716 u53 53),Z774,Z774⟩,⟨(R u1 Z1674 1),(R (R Z5128 u84 84) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,(R (R Z5683 u53 53) u100 100),Z2635,Z2635⟩,⟨Z3764,Z7222,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u78 78),(R Z7447 u28 28),(R u65 Z69 65)⟩,⟨Z1067,(R (R Z4839 u76 76) u100 100),Z1067,Z1067⟩,⟨(R Z1976 u118 118),(R (R Z5301 u22 22) u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3020 57),Z6442,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4271 u38 38) u90 90),Z7626,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z4946 u50 50) u78 78) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5406 u50 50) u90 90),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3413,Z6960,Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4474 u100 100),Z609,Z609⟩,⟨(R Z1575 u63 63),(R (R (R Z5057 u22 22) u84 84) u90 90),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5568 u53 53),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3614,Z7116,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R Z5153 u53 53) u84 84),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2666,(R (R Z5732 u38 38) u50 50),Z2666,Z2666⟩,⟨Z3863,Z7267,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z194,(R Z4130 u84 84),Z7486,Z194⟩,⟨(R Z1125 u118 118),(R Z4863 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z5329 u38 38) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),Z6622,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,Z7712,(R u1 Z398 1)⟩,⟨Z1369,(R (R Z4968 u38 38) u78 78),Z1369,Z1369⟩,⟨Z2308,(R Z5446 u100 100),Z2308,Z2308⟩,⟨Z3452,Z7037,Z3452,Z3452⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4539 u38 38) u53 53),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1614,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1614,Z1614⟩,⟨(R u108 Z2499 108),(R Z5606 u38 38),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4771 u22 22) u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1771,(R (R (R Z5202 u22 22) u50 50) u90 90),Z1771,Z1771⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5777 u50 50),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7302,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4019 u76 76),(R Z7359 u28 28),(R u65 Z19 65)⟩,⟨(R Z942 u3 3),(R (R Z4797 u76 76) u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1897 u53 53),(R (R Z5235 u22 22) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u127 Z2869 127),Z6094,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4195 u22 22),Z7541,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5356 u90 90) u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨Z458,Z4371,(R Z7761 u28 28),Z458⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z4996 u50 50) u78 78) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5497 u50 50),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z7068,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z5105 u84 84),Z1652,Z1652⟩,⟨(R Z2607 u118 118),(R (R Z5658 u38 38) u100 100),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3737,(R Z7192 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4060 u78 78) u90 90),Z7416,Z35⟩,⟨(R u4 Z986 4),(R (R Z4820 u50 50) u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R (R Z5266 u22 22) u38 38),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z6342,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4240 u22 22) u53 53),(R Z7595 u28 28),(R u71 Z327 71)⟩,⟨(R Z1232 u120 120),(R (R Z4930 u22 22) u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5380 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4427 u38 38),Z7824,(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1497 u125 125),(R (R Z5030 u50 50) u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),(R Z5535 u38 38),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3575,Z7088,Z3575,Z3575⟩⟩,⟨⟨Z780,(R (R Z4736 u76 76) u78 78),Z780,Z780⟩,⟨(R u65 Z1694 65),(R (R Z5133 u84 84) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R (R Z5689 u53 53) u100 100),Z2645,Z2645⟩,⟨Z3824,Z7241,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4094 u78 78),(R Z7452 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,(R (R Z4844 u76 76) u100 100),Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R Z5314 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6502,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4276 u90 90),(R Z7650 u28 28),(R u7 Z343 7)⟩,⟨Z1296,(R Z4952 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2226 107),(R Z5419 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,Z6969,Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R Z4490 u50 50) u100 100),Z625,Z625⟩,⟨(R u127 Z1586 127),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2482,(R (R Z5587 u38 38) u100 100),Z2482,Z2482⟩,⟨Z3619,Z7122,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4755 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R (R Z5172 u50 50) u84 84),Z1755,Z1755⟩,⟨Z2674,(R (R Z5738 u38 38) u50 50),Z2674,Z2674⟩,⟨Z3875,Z7275,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4140 u84 84),Z7496,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z4877 u50 50) u76 76),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R Z5334 u50 50) u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3246 127),Z6682,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4324 u100 100),Z7725,(R u65 Z418 65)⟩,⟨Z1375,(R (R Z4973 u50 50) u78 78),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5450 u53 53) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,(R Z7043 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4560,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5082 u50 50) u84 84) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z5612,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4776 u22 22) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5208 u22 22),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2761,Z5818,Z2761,Z2761⟩,⟨(R (R Z3988 u76 76) u90 90),Z7320,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u76 76),Z7377,(R u65 Z23 65)⟩,⟨Z958,(R Z4803 u76 76),Z958,Z958⟩,⟨Z1903,(R (R Z5241 u22 22) u50 50),Z1903,Z1903⟩,⟨(R u56 Z2884 56),(R Z6130 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4203 u22 22),(R Z7568 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z4914 u78 78) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5361 u90 90) u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3328,(R Z6907 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4379 u38 38),Z7771,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5005 u38 38) u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z5514,Z2401,Z2401⟩,⟨Z3546,(R Z7072 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4679 u50 50) u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,(R Z5110 u84 84),Z1656,Z1656⟩,⟨Z2613,(R Z5665 u100 100),Z2613,Z2613⟩,⟨Z3752,Z7200,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4067 u78 78),(R Z7434 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1044 u22 22),(R (R Z4826 u76 76) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1961,(R Z5275 u22 22),Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6382,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4256 u90 90),Z7605,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R (R Z4937 u78 78) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,(R (R Z5393 u53 53) u90 90),Z2167,Z2167⟩,⟨Z3378,(R Z6936 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z540 u76 76),Z4442,Z7835,(R Z540 u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z5036 u50 50) u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2440 107),Z5544,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3593,Z7096,Z3593,Z3593⟩⟩,⟨⟨Z804,(R (R (R Z4740 u38 38) u76 76) u78 78),Z804,Z804⟩,⟨(R u65 Z1701 65),(R (R Z5141 u38 38) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R (R Z5696 u50 50) u100 100),Z2652,Z2652⟩,⟨Z3835,(R Z7250 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4108 u53 53) u78 78),Z7463,(R u4 Z158 4)⟩,⟨Z1107,(R (R Z4852 u38 38) u76 76),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z5319 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3114 108),Z6526,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4291 u50 50) u90 90),(R Z7690 u28 28),(R u71 Z364 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4956 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5425 u50 50),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3437,(R Z6994 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4500 u53 53) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1591,(R (R (R Z5067 u22 22) u50 50) u84 84),Z1591,Z1591⟩,⟨(R u108 Z2487 108),(R (R Z5592 u50 50) u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3635,(R Z7130 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4760 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R (R Z5193 u22 22) u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u56 Z2684 56),(R Z5745 u38 38),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3915,Z7285,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4148 u38 38) u84 84),Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4883 u50 50) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),(R (R Z5340 u90 90) u100 100),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6884,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4339,(R Z7741 u28 28),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z4980 u38 38) u78 78),Z1384,Z1384⟩,⟨Z2332,(R (R Z5460 u38 38) u53 53),Z2332,Z2332⟩,⟨Z3488,Z7050,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),Z4571,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5089 u84 84),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z5628 u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7160,Z3690,Z3690⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4782 u22 22) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1814 u100 100),(R Z5214 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5826 u50 50),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z3995 u76 76),Z7327,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40757 ok40757)
