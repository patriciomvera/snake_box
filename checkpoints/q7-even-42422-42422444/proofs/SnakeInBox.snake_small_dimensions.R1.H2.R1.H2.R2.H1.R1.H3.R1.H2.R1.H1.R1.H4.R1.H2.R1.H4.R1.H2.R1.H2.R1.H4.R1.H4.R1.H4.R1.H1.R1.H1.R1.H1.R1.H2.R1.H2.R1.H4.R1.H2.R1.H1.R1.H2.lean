import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s26544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13691314248) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 1144008871808401452) (lf 3422904355) (lf 3422904355)) (node (lf 954875284410613892) (lf 7674512144379207122956) (lf 954875284410613892) (lf 954875284410613892)) (lf 2089207)) (node (node (lf 684626317392527492) (lf 1026904284635398168) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 8412580088802280210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7674728322658879438870) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 10805715081) (lf 13691486260) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 1117018059967332424) (lf 1466515) (lf 1466515)) (node (lf 1144036915530023070) (lf 127555698212902) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227975)) (node (node (lf 12416458905) (lf 105557411659816) (lf 12416458905) (lf 12416458905)) (node (lf 17114341567) (lf 5534653800828964536328) (lf 17114341567) (lf 17114341567)) (lf 136355080093924) (lf 116558434197528))) (node (node (node (lf 1597575) (lf 136353670029432) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 9371972904725949218860) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 127555697999884) (lf 44535120437257) (lf 44535120437257)) (lf 2105589)) (node (node (lf 1206973497100812292) (lf 1143997876691959832) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8707709976289488437388) (lf 116560447225910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 7305658338692754096160) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 14161191059) (lf 119859653607488) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 136354073247864) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 127555698294832) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 103914386186381) (lf 119859652853800) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 6493929528659879837704) (lf 106115691421873) (lf 106115691421873)) (lf 8523735143) (lf 9060286504))) (node (node (node (lf 2483200005) (lf 1117018060974129252) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 14227669044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 891813891221798932) (lf 114912724082829) (lf 114912724082829)) (lf 140203773386943)) (node (node (lf 385055) (lf 112160387448856) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1116998268757803072) (lf 12819226795) (lf 12819226795)) (node (lf 2023647) (lf 7674755349754201849888) (lf 2023647) (lf 2023647)) (lf 3195179)) (node (node (lf 7822122132367603810436) (lf 13691486314) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261814) (lf 1117018066141511780) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003056068993060733092) (lf 936859785516154954) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457393)) (node (node (lf 4228112407) (lf 139651667968040) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 1044923083607244808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 24696717360) (lf 119858311258156))) (node (node (node (lf 188423) (lf 85772107939864) (lf 188423) (lf 188423)) (node (lf 1333091880732491784) (lf 139652204838964) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 7305649325995941199894) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 10469851176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 9372062987713613070400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245001371) (lf 7674728330355460833316) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)) (node (node (lf 18143619768341) (lf 1144039660147687524) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548461) (lf 1117018059967381604) (lf 1548461) (lf 1548461)) (node (lf 128108608413863) (lf 1044949476047454278) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 4362346521) (lf 116559775694892) (lf 4362346521) (lf 4362346521)) (node (lf 14161600707) (lf 891813890416492552) (lf 14161600707) (lf 14161600707)) (lf 1108019663920054450) (lf 100060390408199)))) (node (node (node (node (lf 548875) (lf 125353386082376) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1117004869317623852) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 7305631306099873546252) (lf 56629748359235) (lf 56629748359235)) (lf 2023607)) (node (node (lf 83572548509830) (lf 774702702281457688) (lf 83572548509830) (lf 83572548509830)) (node (lf 95119232770189) (lf 1026920777310076982) (lf 95119232770189) (lf 95119232770189)) (node (lf 663625) (lf 1044949472826228758) (lf 663625) (lf 663625)) (lf 3326223)) (node (node (lf 14027071633) (lf 139648446742580) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 1144040757645852744) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 663585) (lf 7674728331454972461094) (lf 663585) (lf 663585)) (lf 3490121)) (node (node (lf 1270031589404983306) (lf 14630158376) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819292335) (lf 7231754255613330292744) (lf 12819292335) (lf 12819292335)) (lf 1630363545429098570) (lf 1116976278524854283))) (node (node (node (lf 1335443) (lf 125358956118027) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 119858981683252) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 1071984264059142156) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007229)) (node (node (lf 112711552868493) (lf 864774696171208728) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 119858982109238) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 7305703374689027883040) (lf 1728659) (lf 1728659)) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 1116998271174115392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1144039663368912996) (lf 100617327796375) (lf 100617327796375)) (node (lf 195719848542276) (lf 7674737344151785357360) (lf 195719848542276) (lf 195719848542276)) (lf 3408231)) (node (node (lf 846764701413228692) (lf 1116998268757737512) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691323553) (lf 7674521149379438624776) (lf 106115691323553) (lf 106115691323553)) (lf 140203773452495) (lf 14228185128))) (node (node (node (lf 10000343173) (lf 1117019160485757030) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 136347495497780) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 7674728321559367811092) (lf 130306155323589) (lf 130306155323589)) (lf 1153061708313116862)) (node (node (lf 1302673) (lf 1144034162321113112) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 112163071803456) (lf 16040583343) (lf 16040583343)) (node (lf 2023575) (lf 828753601907441700) (lf 2023575) (lf 2023575)) (lf 3457325)) (node (node (lf 30238247673875) (lf 125358553923684) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261784) (lf 136353669906538) (lf 136352328261784) (lf 136352328261784)) (node (lf 56631493189671) (lf 1071971072872398928) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 10805829783) (lf 139652204838952) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8191093033839028895752) (lf 1597507) (lf 1597507)) (lf 679987) (lf 1116987273641295883))) (node (node (node (lf 1237127) (lf 116558702772248) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 136354072559668) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 7305658333195195957270) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 3288473613) (lf 864785696924631084) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 13691076680) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410617757850) (lf 1071984265669754916) (lf 120410617757850) (lf 120410617757850)) (lf 3408193)) (node (node (lf 1261025489527668744) (lf 139648446742634) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12684992669) (lf 1144050653250650218) (lf 12684992669) (lf 12684992669)) (lf 135805726941351) (lf 3473791)) (node (node (lf 106113677893785) (lf 1144008871808237612) (lf 106113677893785) (lf 106113677893785)) (node (lf 8338874188302428700867) (lf 7674701293364533772296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023543) (lf 1116992771199516683)))) (node (node (node (node (lf 1106053) (lf 139647037456456) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1117009267364134956) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 1044925282898968588) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 25233924214)) (node (node (lf 352267) (lf 8412490000317058220056) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 116561924243510) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791199888) (lf 828753601236353050) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 1812111379) (lf 116560447635510) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 14631469260) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 1044949473899970598) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 120407060603027) (lf 139646432870440) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 828743704423596040) (lf 17114325151) (lf 17114325151)) (lf 15906676941) (lf 10469572619))) (node (node (node (lf 1089541) (lf 14630838378) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 112163071459380) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 1044917586854330388) (lf 120410282221763) (lf 120410282221763)) (lf 69826438225983)) (node (node (lf 112711552966797) (lf 9371810764144247308312) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 9371972910223507357750) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 891813892027105312) (lf 14295916693) (lf 14295916693)) (lf 3309861)) (node (node (lf 86321931657363) (lf 125354795368520) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 139651667968106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474425541) (lf 936853188446388286) (lf 128108474425541) (lf 128108474425541)) (lf 3391851)) (node (node (lf 1302559) (lf 7114129448) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 6051252706886319079432) (lf 106115557171361) (lf 106115557171361)) (lf 131407076245678) (lf 136347495235595))) (node (node (node (lf 11074117765) (lf 136348502524010) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 125358016593972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963875027697860) (lf 1044949472692011028) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17249018049)) (node (node (lf 1433739) (lf 10469408808) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 1117009268706312256) (lf 3288719401) (lf 3288719401)) (node (lf 16577716423) (lf 828755800930730020) (lf 16577716423) (lf 16577716423)) (lf 3375413)) (node (node (lf 10256632915856673923078) (lf 139652205084798) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819194011) (lf 125358956167268) (lf 12819194011) (lf 12819194011)) (node (lf 13208400242012121219110) (lf 7674737351848366751806) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 12819095707) (lf 139652607492136) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 7305658325498614562824) (lf 5033746499) (lf 5033746499)) (lf 2007251) (lf 125353386082356))) (node (node (node (lf 40133852209157) (lf 774702701744554008) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 1144039658134208564) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1044931880639922198) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 5435957257) (lf 119858311430188) (lf 5435957257) (lf 5435957257)) (node (lf 105564995944592) (lf 125358553464904) (lf 105564995944592) (lf 105564995944592)) (node (lf 8523603999) (lf 7674638259462424887334) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 10805780631) (lf 94562832187432) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672799) (lf 1103489670912180246) (lf 69823216672799) (lf 69823216672799)) (lf 8781695141208057757862) (lf 9060024331)) (node (node (lf 864779649745649816) (lf 9371765739143089799212) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1459221259681832964) (lf 7674737322161552801800) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 8523800679) (lf 105562176553024)))) (node (node (node (node (lf 1597573) (lf 139651667968011) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 119858311020588) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 1044928581433901068) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 141303956185273)) (node (node (lf 1400971) (lf 119856968400920) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1117004869988712502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 828752502127362080) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 5570224147) (lf 1116992773615976502) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 136353670594680) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 1044931881982099498) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 8043492070650799079562) (lf 1026920777309929512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 1044916486537379848) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 10469851147))) (node (node (node (lf 4630585349) (lf 136354072715384) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 1035933474257109044) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300426) (lf 7674584206371291693076) (lf 981897982156300426) (lf 981897982156300426)) (lf 1720444884026638398)) (node (node (lf 253969) (lf 83569997840408) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9372062982216054931510) (lf 11879702695) (lf 11879702695)) (node (lf 1827027) (lf 7305793446681575456800) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 117108525703317) (lf 14228750492) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 14631469162) (lf 106115288719513) (lf 106115288719513)) (node (lf 130307766132901) (lf 127556503666756) (lf 130307766132901) (lf 130307766132901)) (lf 3285391)) (node (node (lf 6375612447) (lf 14631403560) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 7231844327605877866504) (lf 141300197695649) (lf 141300197695649)) (lf 7449747505) (lf 819749693805658123))) (node (node (node (lf 13221798021) (lf 1144050653854679160) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 14631469108) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 828750302432985110) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227907)) (node (node (lf 1695879) (lf 13691486248) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 1117012567241195584) (lf 4362477613) (lf 4362477613)) (node (lf 2039961) (lf 7674638258362913259556) (lf 2039961) (lf 2039961)) (lf 3522869)) (node (node (lf 12282159251) (lf 139652607737982) (lf 12282159251) (lf 12282159251)) (node (lf 104466222497946) (lf 1144040763820064870) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726957799) (lf 7674737355146901635140) (lf 135805726957799) (lf 135805726957799)) (lf 3539321)) (node (node (lf 14966841503) (lf 1144050653250650152) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 7231916385199915925512) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 136347495333899))) (node (node (node (lf 79791760533807327459983364) (lf 83567715876888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 1144050653250650164) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 127555698081814) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 9731940489) (lf 1144008873822109740) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 14630600776) (lf 1499315) (lf 1499315)) (node (lf 140202699612367) (lf 891813892429758502) (lf 140202699612367) (lf 140202699612367)) (lf 3227973)) (node (node (lf 10805780629) (lf 1026915279751708712) (lf 10805780629) (lf 10805780629)) (node (lf 11732696719070564040734) (lf 16443572408) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 136904835916005) (lf 864774700667502616)) (node (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1044949471886704648) (lf 125908377247941) (lf 125908377247941)) (lf 16712130791) (lf 105560230330379))))) (node (node (node (node (node (lf 286725) (lf 13691347016) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 116561924161580) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 7305586270103599759372) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114783927)) (node (node (lf 684626317392527492) (lf 83569997578264) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 864791191127326774) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 7674737329858134196246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244303)) (node (node (lf 11879456905) (lf 14228357172) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 1144039658134208584) (lf 169328347856932) (lf 169328347856932)) (node (lf 778321) (lf 1071957877524906022) (lf 778321) (lf 778321)) (lf 3260743)) (node (node (lf 12416393353) (lf 4832264232) (lf 12416393353) (lf 12416393353)) (node (lf 140200686117047) (lf 5903588682303826657288) (lf 140200686117047) (lf 140200686117047)) (lf 16644907238) (lf 119856969080856))) (node (node (node (lf 1204363) (lf 136353670062200) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 9372062976718496792620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154248) (lf 7674728317161321299980) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2105581)) (node (node (lf 9887652990688889487364) (lf 7084369463003828371480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1117009268035223606) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7674593220167616217120) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 10403111059) (lf 1026926278626541632) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 139652608131198) (lf 101717107859607) (lf 101717107859607)) (node (lf 1035953273856082082) (lf 1071957878195994672) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 88521223348365) (lf 1026926274868150312) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 828744803935240200) (lf 106115691389105) (lf 106115691389105)) (lf 8523735087) (lf 13690535943))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 14630322228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 936849887495585812) (lf 130305886871749) (lf 130305886871749)) (lf 1153061708850118878)) (node (node (lf 81605370723245044590002182) (lf 119860995751960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1144019866924679232) (lf 16040452267) (lf 16040452267)) (node (lf 1826967) (lf 1044949473497317408) (lf 1826967) (lf 1826967)) (lf 3260715)) (node (node (lf 954848893111279762) (lf 136353133330552) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1116998273120780440) (lf 1144039663905783908) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9003074083391570215076) (lf 127556906319946) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 6375596055) (lf 14631469096) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 6493992579054663139336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 974947) (lf 119858310512651))) (node (node (node (lf 319495) (lf 819740904289386520) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 125358956118068) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 7674584207470803320854) (lf 5302214727) (lf 5302214727)) (lf 3449251)) (node (node (lf 1187857) (lf 136349911810088) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 14228750408) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060489244874) (lf 7674737337554715590692) (lf 122060489244874) (lf 122060489244874)) (lf 3277119)) (node (node (lf 13745439023113) (lf 126454307045478) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548445) (lf 9372063007504822370404) (lf 1548445) (lf 1548445)) (node (lf 131407143526599) (lf 1071984267951456326) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 10625612834976808763408) (lf 119858310578220) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235342531) (lf 936849886690279432) (lf 15235342531) (lf 15235342531)) (lf 2040053) (lf 100064618414134)))) (node (node (node (node (lf 286739) (lf 126452897726536) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1144026467081895980) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 7674566187574735667212) (lf 56630151028807) (lf 56630151028807)) (lf 2039929)) (node (node (lf 1138699) (lf 7084324427007554584600) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 100062672257078) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 8781587010278994346006) (lf 5436416017) (lf 5436416017)) (lf 3195157)) (node (node (lf 14027202705) (lf 864791194482769974) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 136347495776328) (lf 169328347742228) (lf 169328347742228)) (node (lf 193520355377184) (lf 7453376409769309945894) (lf 193520355377184) (lf 193520355377184)) (lf 3162443)) (node (node (lf 10671595675) (lf 125351036878888) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 7674476113383164837896) (lf 12819292319) (lf 12819292319)) (lf 1630363545429098538) (lf 10470121512))) (node (node (node (lf 1597587) (lf 125358956437604) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 1026920777309929524) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 6493929535256949604372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941693)) (node (node (lf 95118293049477) (lf 954868684319883288) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1117012566570106934) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7674638256163890004000) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 1220629) (lf 13691486280) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 126457528270950) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542244) (lf 1044943977012838448) (lf 195719848542244) (lf 195719848542244)) (lf 3424615)) (node (node (lf 846764701413228684) (lf 13690798120) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744817) (lf 1044917586049024008) (lf 141300197744817) (lf 141300197744817)) (lf 140203773452463) (lf 125351036780551))) (node (node (node (lf 11074084997) (lf 1117019159478976523) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 139646433034292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 7674737328758622568468) (lf 114912724033677) (lf 114912724033677)) (lf 1148553160883421374)) (node (node (lf 1433745) (lf 1116976278525526040) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 119860996079680) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 7305658340891777351716) (lf 14967005383) (lf 14967005383)) (lf 3522861)) (node (node (lf 30238650343447) (lf 126458065551462) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819341467) (lf 139652204839018) (lf 12819341467) (lf 12819341467)) (node (lf 61029808136231) (lf 127558248497246) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 12819112095) (lf 125358956118056) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1044925282630533128) (lf 4765294659) (lf 4765294659)) (lf 1666396739890462770) (lf 1144008872412823596))) (node (node (node (lf 1368199) (lf 1026906487148806168) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 139652607492148) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 7674593214670058078230) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 5435957261) (lf 94568469561388) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 136353133035592) (lf 97318457409680) (lf 97318457409680)) (node (lf 999919527894007962) (lf 828755801064947750) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440961)) (node (node (lf 88520954929301) (lf 1144050655263965304) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 1103464381204840456) (lf 1564735) (lf 1564735)) (lf 135805189808295) (lf 3539327)) (node (node (lf 106113677893777) (lf 954863188103839788) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1044939576281907208) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 1116992772475125814)))) (node (node (node (node (lf 1138821) (lf 125358016913508) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 1144030865128407084) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 828753600296828940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3080313)) (node (node (lf 614411) (lf 864774695634239512) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 119860459126838) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791199888) (lf 936849887898239002) (lf 114912791199888) (lf 114912791199888)) (lf 3211543)) (node (node (lf 5570207763) (lf 119858982518838) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 125358554316900) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778806339) (lf 8781587019075087368230) (lf 6778806339) (lf 6778806339)) (lf 3277139)) (node (node (lf 14698127515) (lf 864791188308672552) (lf 14698127515) (lf 14698127515)) (node (lf 9371810785588483047582) (lf 7231790284410349322248) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906676909) (lf 126454307283046))) (node (node (node (lf 872488965) (lf 14630600715) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 116561117970484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 828750302298767380) (lf 120410416439491) (lf 120410416439491)) (lf 1720444884563640414)) (node (node (lf 6346382602072256233604) (lf 112160387170328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 936849888300892192) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 117108257235091) (lf 10469851208) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 1144050658485190776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425509) (lf 127556101013566) (lf 128108474425509) (lf 128108474425509)) (lf 3441003)) (node (node (lf 2214846491) (lf 136347495497768) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 6125039683181291503624) (lf 106115557105825) (lf 106115557105825)) (lf 139654017433774) (lf 139646432772107))) (node (node (node (lf 13221601413) (lf 136347495776267) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 13691076660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 1044957169273520148) (lf 936861435992506508) (lf 936861435992506508)) (lf 141304291852480)) (node (node (lf 1695883) (lf 100066027552808) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 1144030866470584384) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568218308758) (lf 1044928583044513828) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 125358956576868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12013887643) (lf 1117018066544164964) (lf 12013887643) (lf 12013887643)) (node (lf 131407277777123) (lf 1044943977952362558) (lf 131407277777123) (lf 131407277777123)) (lf 3449251)) (node (node (lf 14966579355) (lf 125351439925288) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 7674593206973476683784) (lf 5570617411) (lf 5570617411)) (lf 2007219) (lf 9060565044))) (node (node (node (lf 40133852274697) (lf 83566373699608) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 126450951569460) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 882806692101259286) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 3288604689) (lf 1026915283510263852) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 14227947592) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 1044931881713664038) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 10268893321) (lf 112161729118248) (lf 10268893321) (lf 10268893321)) (node (lf 11732417495893667069982) (lf 1103490771094913056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9076843046387410583718) (lf 126452897726475)) (node (node (lf 864779649745649808) (lf 918839888643096620) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289283) (lf 1044943974328483848) (lf 117111747289283) (lf 117111747289283)) (lf 8523800631) (lf 105557948629003)))) (node (node (node (node (lf 1138823) (lf 126458065379430) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 1117012565899018284) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 828759097855049740) (lf 44535120453701) (lf 44535120453701)) (lf 17249018041)) (node (node (lf 1663115) (lf 1026904284635496472) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1144026467752984630) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 185823035670546) (lf 7674584212968361459744) (lf 185823035670546) (lf 185823035670546)) (lf 3326231)) (node (node (lf 10134659219) (lf 1144014371380248630) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 139652205478014) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789635) (lf 127555698245674) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 88521223397525) (lf 100062672109608) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 5903633718300100444168) (lf 175926223028256) (lf 175926223028256)) (lf 7449960551) (lf 136349911810059))) (node (node (node (lf 1409392645) (lf 139652607565950) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 105560230330420) (lf 56628540137507) (lf 56628540137507)) (node (lf 981896882577490058) (lf 828753600833699860) (lf 981896882577490058) (lf 981896882577490058)) (lf 141304358953183)) (node (node (lf 385041) (lf 1116976278525247512) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 112163071524928) (lf 12819243183) (lf 12819243183)) (node (lf 1728711) (lf 7674728328156437577760) (lf 1728711) (lf 1728711)) (lf 3309863)) (node (node (lf 117108257235077) (lf 14631403676) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184567) (lf 136354073313400) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474179749) (lf 1071964475802632260) (lf 128108474179749) (lf 128108474179749)) (lf 3375473)) (node (node (lf 2080595991) (lf 125358016593960) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 7305631303900850290696) (lf 141300197630113) (lf 141300197630113)) (lf 24696963152) (lf 94567060275244))) (node (node (node (lf 7231862348606289805445) (lf 1144050653250650123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 125358553464884) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7305631311597431685142) (lf 5436465227) (lf 5436465227)) (lf 3252619)) (node (node (lf 1433759) (lf 14228357160) (lf 1433759) (lf 1433759)) (node (lf 4362477609) (lf 1144034165005467712) (lf 4362477609) (lf 4362477609)) (node (lf 16711852185) (lf 1044931881579446308) (lf 16711852185) (lf 16711852185)) (lf 3359031)) (node (node (lf 12282224791) (lf 1035953269090599012) (lf 12282224791) (lf 12282224791)) (node (lf 103366039781530) (lf 136354072559722) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407277777095) (lf 1044943978355015748) (lf 131407277777095) (lf 131407277777095)) (lf 3187075)) (node (node (lf 1318945) (lf 864785690750517292) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 7674638242969750470664) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 136348770959412))) (node (node (node (lf 79791760605864921497911300) (lf 112160386908184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510458380) (lf 918839889314185270) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1071957876451164182) (lf 16040714443) (lf 16040714443)) (lf 3260685)) (node (node (lf 10805715085) (lf 100066027552820) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 136354072559688) (lf 12282388643) (lf 12282388643)) (node (lf 140202699612319) (lf 909828290939273254) (lf 140202699612319) (lf 140202699612319)) (lf 3342661)) (node (node (lf 10268876937) (lf 94565113888808) (lf 10268876937) (lf 10268876937)) (node (lf 12953575607) (lf 1103496271069052996) (lf 12953575607) (lf 12953575607)) (lf 136355080093924) (lf 83571943997464)) (node (node (lf 2617548835) (lf 9150449846254446313516) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8781587002582412951560) (lf 117111747289221) (lf 117111747289221)) (lf 2040055) (lf 1116998268757737483))))) (node (node (node (node (node (lf 548869) (lf 14228185160) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 119860459044908) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 7674521151578461880332) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023655)) (node (node (lf 79174032212100) (lf 1116976278524985368) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 116560446947382) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1044943975268007958) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 14026940553) (lf 10469851188) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 126450951569480) (lf 169328347856916) (lf 169328347856916)) (node (lf 778273) (lf 7305766428382346068006) (lf 778273) (lf 778273)) (lf 3342663)) (node (node (lf 6789122479188201341064) (lf 13690634280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117039) (lf 6124949611188743929864) (lf 140200686117039) (lf 140200686117039)) (lf 16644907236) (lf 1035911486239457304))) (node (node (node (lf 1335435) (lf 139652204838923) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 864791188308672564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477224663142137864) (lf 7674737324360576057356) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2105533)) (node (node (lf 95118293082253) (lf 819738699897421848) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1144030865799495734) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 1044926383752790048) (lf 1794259) (lf 1794259)) (lf 3277083)) (node (node (lf 12013756563) (lf 1035933477881299008) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 125358016643172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 7305766433879904206896) (lf 1876069) (lf 1876069)) (lf 3506533)) (node (node (lf 103914654638229) (lf 1035933474257109032) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 7231799291609604079624) (lf 106115691389089) (lf 106115691389089)) (lf 69826438324327) (lf 13691314216))) (node (node (node (lf 4630814725) (lf 1144039658134208523) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 125351037042740) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 127555698065428) (lf 112713566560397) (lf 112713566560397)) (lf 1153061708850118846)) (node (node (lf 1187979) (lf 1026940572009267224) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 116561924325440) (lf 12819226791) (lf 12819226791)) (node (lf 2023623) (lf 1071984265401319456) (lf 2023623) (lf 2023623)) (lf 3309867)) (node (node (lf 954846693886673028) (lf 139651668213886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 1117019165653139558) (lf 136351858475160) (lf 136351858475160)) (node (lf 9003074085041038983332) (lf 999913478834339920) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539313)) (node (node (lf 6375858207) (lf 14227947560) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 828752500516749320) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 974899) (lf 94565113888779))) (node (node (node (lf 581639) (lf 864776900563173400) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 126458467762228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 1044925283570057238) (lf 6375989323) (lf 6375989323)) (lf 3482023)) (node (node (lf 1140957193) (lf 139648446742568) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 14631403592) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060489244826) (lf 1044949473765752868) (lf 122060489244826) (lf 122060489244826)) (lf 3309887)) (node (node (lf 18143619768329) (lf 1117019161895043174) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 1117019159479009382) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 1071984268219891786) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 106113677910173) (lf 94565113954348) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 127555697967112) (lf 14161633475) (lf 14161633475)) (lf 2007269) (lf 100060390408203)))) (node (node (node (node (lf 548883) (lf 9060565064) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 119860995915820) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 828752500785184780) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 25233924214)) (node (node (lf 106507) (lf 774702703623634968) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 1116992771199664182) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027440332) (lf 1044957169407737878) (lf 14027440332) (lf 14027440332)) (lf 3227925)) (node (node (lf 1204243) (lf 100066027700278) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 139646433312840) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 7674737338654227218470) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 120407194837147) (lf 7113965608) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 5903624711100845686792) (lf 17114325175) (lf 17114325175)) (lf 1630363545428901930) (lf 105563585773579))) (node (node (node (lf 1597603) (lf 126458467762187) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 1116992771199516724) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 828744804740546580) (lf 113813212455107) (lf 113813212455107)) (lf 140753864851644)) (node (node (lf 112710479093893) (lf 8412580072309605793816) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 1144034164334379062) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1044931881311010848) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 10182836929063844724740) (lf 14228357192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1117019165116268646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603336999258325028) (lf 1044949474571059248) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 846763051944411276) (lf 14227669032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744801) (lf 5903651732698609958920) (lf 141300197744801) (lf 141300197744801)) (lf 139654017630414) (lf 7113867275))) (node (node (node (lf 13221568645) (lf 1117019160754192486) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 14228750388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1044943975133790228) (lf 130306155323533) (lf 130306155323533)) (lf 17249067257)) (node (node (lf 1695889) (lf 9372062965723380514840) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 1026937276158738496) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967005335) (lf 7674593222366639472676) (lf 14967005335) (lf 14967005335)) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 14228357226) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259563) (lf 1144050659022061688) (lf 12819259563) (lf 12819259563)) (node (lf 65427854647335) (lf 130857454469230) (lf 65427854647335) (lf 65427854647335)) (lf 3375481)) (node (node (lf 14966595743) (lf 14630600744) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 828753600028393480) (lf 5033730115) (lf 5033730115)) (lf 2023669) (lf 1144008871808172043))) (node (node (node (lf 1630343) (lf 85772108382232) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 125351439925300) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 7305703369191469744150) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 2214731785) (lf 112161730035756) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 139651667968072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 828759099599880230) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 101715094462613) (lf 94561490010152) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 1103496267042521096) (lf 69823350956087) (lf 69823350956087)) (lf 9076870068535266394310) (lf 83571943604235)) (node (node (lf 7084274890716363292816) (lf 981884785868062764) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1459205866317692932) (lf 7674728314962298044424) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121147495) (lf 1144014369366392843)))) (node (node (node (node (lf 1204357) (lf 13691076619) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1026940573351444524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 7305658327697637818380) (lf 15503777987) (lf 15503777987)) (lf 141303956300009)) (node (node (lf 1155211) (lf 83567715975192) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1026932877441138742) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027440272) (lf 7305793443383040573466) (lf 14027440272) (lf 14027440272)) (lf 3227927)) (node (node (lf 1812127763) (lf 1026920781068402742) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 126458065944678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806307) (lf 1044957170481479718) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 14698143899) (lf 112162400288808) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 7305577260705321746440) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 126454307012619))) (node (node (node (lf 1409359877) (lf 136354072682616) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 119859652853812) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 7305631310497920057364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1720444884563640382)) (node (node (lf 7526974222789667537028) (lf 119856968564760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9371981917422762115126) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 127555698163744) (lf 14295802005) (lf 14295802005)) (lf 3211559)) (node (node (lf 117108525670547) (lf 136349911810120) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 125358957035620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 891820490707484740) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 2214846487) (lf 139646433034280) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 6493974564656153624584) (lf 106115288670369) (lf 106115288670369)) (lf 1144045712428351662) (lf 94561490010119))) (node (node (node (lf 11074183301) (lf 136348770959466) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 136353133035572) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697804) (lf 7305604289999667413014) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3162371)) (node (node (lf 1302663) (lf 105563585773608) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1026940574693621824) (lf 35737416605737) (lf 35737416605737)) (node (lf 2040021) (lf 828759099465662500) (lf 2040021) (lf 2040021)) (lf 3424565)) (node (node (lf 10268893331) (lf 14631010410) (lf 10268893331) (lf 10268893331)) (node (lf 104466222563498) (lf 1144039664308437092) (lf 104466222563498) (lf 104466222563498)) (node (lf 128108608643271) (lf 1044949475510583358) (lf 128108608643271) (lf 128108608643271)) (lf 3473785)) (node (node (lf 12819095703) (lf 1117018059967332392) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 1044926382142177288) (lf 6644359235) (lf 6644359235)) (lf 2023651) (lf 9329000500))) (node (node (node (lf 40134926082057) (lf 819738698689347608) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 136347495776308) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 891813891356016662) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 5436088337) (lf 94568469839916) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 136353669906504) (lf 3691421747) (lf 3691421747)) (node (lf 17114587355) (lf 855785095410728998) (lf 17114587355) (lf 17114587355)) (lf 3178821)) (node (node (lf 88520954912905) (lf 116559775629352) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719620923834398) (lf 134702523793446) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 9076870068535266164902) (lf 85772108619800)) (node (node (lf 864779649745617040) (lf 954868685662060588) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311491) (lf 7674755336560062316552) (lf 125907840311491) (lf 125907840311491)) (lf 7986798647) (lf 119859652853771)))) (node (node (node (node (lf 1204359) (lf 126458065109003) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1144034163663290412) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1044931879968833548) (lf 40136939708425) (lf 40136939708425)) (lf 16712016057)) (node (node (lf 1155085) (lf 83569997676568) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 119860995997750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 1044925284241145888) (lf 1745107) (lf 1745107)) (lf 3424537)) (node (node (lf 10403094675) (lf 105563585839168) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 125358956970084) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789603) (lf 936849889374634032) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 88521223397517) (lf 112163071459368) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 6051207670890045292552) (lf 175926222913568) (lf 175926222913568)) (lf 8523735147) (lf 139648446742539))) (node (node (node (lf 2483134469) (lf 139652607598718) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1144019866924613684) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 7674593213570546450452) (lf 981897982089117834) (lf 981897982089117834)) (lf 141304358887615)) (node (node (lf 647185) (lf 1143997876692123672) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1026926274868215872) (lf 16040468655) (lf 16040468655)) (node (lf 1728663) (lf 7674737335355692335136) (lf 1728663) (lf 1728663)) (lf 3424553)) (node (node (lf 117108525670533) (lf 125358017052772) (lf 117108525670533) (lf 117108525670533)) (node (lf 136901614297241) (lf 139652608196734) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003074085041039229124) (lf 936857586492899398) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408241)) (node (node (lf 4228112411) (lf 13691076648) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 7674566185375712411656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 24696963120) (lf 116559775629323))) (node (node (node (lf 1105927) (lf 1144050654123114616) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 14227947572) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 7674566193072293806102) (lf 5436465223) (lf 5436465223)) (lf 3260675)) (node (node (lf 1695903) (lf 14631010344) (lf 1695903) (lf 1695903)) (node (lf 3288670225) (lf 1026926275271098432) (lf 3288670225) (lf 3288670225)) (node (lf 16644735128) (lf 936849888569327652) (lf 16644735128) (lf 16644735128)) (lf 3424567)) (node (node (lf 6715326495144419672198) (lf 125354795417700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465551409306) (lf 139652607492202) (lf 104465551409306) (lf 104465551409306)) (node (lf 131407277777063) (lf 1044949475913236548) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)) (node (node (lf 2214846489) (lf 94562832252972) (lf 2214846489) (lf 2214846489)) (node (lf 15235326147) (lf 1044931879700398088) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 139647037456436))) (node (node (node (lf 79791760605869319544422404) (lf 116558433419288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351104630041640972) (lf 954868686333149238) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 7305766419586253045782) (lf 14966972615) (lf 14966972615)) (lf 3293453)) (node (node (lf 11879456909) (lf 105563585773620) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 139652607492168) (lf 12282388627) (lf 12282388627)) (node (lf 17114587343) (lf 936849888703545382) (lf 17114587343) (lf 17114587343)) (lf 3162439)) (node (node (lf 12416393365) (lf 1116987273641295912) (lf 12416393365) (lf 12416393365)) (node (lf 12953575599) (lf 134705745281094) (lf 12953575599) (lf 12953575599)) (lf 136355080093924) (lf 83572212432920)) (node (node (lf 2885984291) (lf 119858310742060) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1044957168468213768) (lf 125907840311429) (lf 125907840311429)) (lf 16712130743) (lf 1144019866924613643))))) (node (node (node (node (node (lf 155659) (lf 14630322187) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1026932876770050092) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8781343810401557757964) (lf 1630279) (lf 1630279)) (lf 16577781943)) (node (node (lf 83572078723204) (lf 1143997876691861528) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915460059301) (lf 119858981830710) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 7674755344256643710998) (lf 5436465225) (lf 5436465225)) (lf 3293455)) (node (node (lf 11879587985) (lf 136349911810100) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 1117019159478976584) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376005665) (lf 7305793449980110340134) (lf 6376005665) (lf 6376005665)) (lf 3457353)) (node (node (lf 1270031589404983306) (lf 14227505192) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200686117023) (lf 6493884492663606050824) (lf 140200686117023) (lf 140200686117023)) (lf 61030076604459) (lf 1116976279532273688))) (node (node (node (lf 1597579) (lf 125358956404836) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 116560446799924) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1044949472155140108) (lf 1663051) (lf 1663051)) (lf 2007277)) (node (node (lf 112710479126669) (lf 819738702179123224) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 1026940574022533174) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 828759099197227040) (lf 1728707) (lf 1728707)) (lf 3178785)) (node (node (lf 14161240211) (lf 105563586117696) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1117018065604640868) (lf 105015642841239) (lf 105015642841239)) (node (lf 55531981545509) (lf 7674728336952530599984) (lf 55531981545509) (lf 55531981545509)) (lf 3539301)) (node (node (lf 720662262378037388) (lf 105560230330408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744825) (lf 7453160220494521352200) (lf 141300197744825) (lf 141300197744825)) (lf 61030076833839) (lf 13690535947))) (node (node (node (lf 9463472261) (lf 126450951569419) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 7114129460) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 7305793440084505690132) (lf 130305886871693) (lf 130305886871693)) (lf 1153061708849987774)) (node (node (lf 1187975) (lf 1117012564556840984) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 119860459208768) (lf 16040452263) (lf 16040452263)) (node (lf 1630359) (lf 6494001601647080685604) (lf 1630359) (lf 1630359)) (lf 3391789)) (node (node (lf 954848893111279748) (lf 14631469212) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1116998273120780440) (lf 1144040763417411686) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 127557308973136) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 10805829787) (lf 136353669906472) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 7674584199774221926408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 811059) (lf 1116987274648551468))) (node (node (node (lf 1122439) (lf 85772108103704) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 14630600756) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 828753600967917590) (lf 7449731147) (lf 7449731147)) (lf 3383707)) (node (node (lf 2214731789) (lf 819749700650844204) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 125358016593992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489179290) (lf 1044957170347261988) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 18143619751945) (lf 136349911810154) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 9372063008604333998182) (lf 12953559197) (lf 12953559197)) (node (lf 127008828350631) (lf 1071984268622544976) (lf 127008828350631) (lf 127008828350631)) (lf 3441023)) (node (node (lf 88521223381137) (lf 1116987273641361452) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 1071957875511640072) (lf 15235375299) (lf 15235375299)) (lf 2007253) (lf 100062672109579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 116559776137260) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 7674584201973245181964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 25233924214)) (node (node (lf 221195) (lf 981879286967664664) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1144014369366540342) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 1071984264730230806) (lf 114912791199888) (lf 114912791199888)) (lf 3293461)) (node (node (lf 1543675923) (lf 112162401124406) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1144050653250650184) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 1044943976341749798) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 10537361555) (lf 136347495333928) (lf 10537361555) (lf 10537361555)) (node (lf 17114325167) (lf 6493920521460625080328) (lf 17114325167) (lf 17114325167)) (lf 1630361895557480490) (lf 10470088776))) (node (node (node (lf 7158066364012550996100) (lf 126458468065382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 105557948629044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 7674521155976508391444) (lf 120410416455883) (lf 120410416455883)) (lf 2089087)) (node (node (lf 112711552835717) (lf 8486367048604578218008) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 882806692772347936) (lf 14295916741) (lf 14295916741)) (lf 3195173)) (node (node (lf 1243006692703223812) (lf 14631010376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 136353133035626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848296484) (lf 1071984266475061296) (lf 195719848296484) (lf 195719848296484)) (lf 3359083)) (node (node (lf 846764701413179532) (lf 14630322216) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171377) (lf 7674539163777948139528) (lf 106115557171377) (lf 106115557171377)) (lf 139654017630382) (lf 136348502523944))) (node (node (node (lf 10000375941) (lf 1144040757645852683) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 14631403572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 7674755343157132083220) (lf 130305886822541) (lf 130305886822541)) (lf 17249067201)) (node (node (lf 1302667) (lf 94568469332008) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 116561118314560) (lf 35737416622121) (lf 35737416622121)) (node (lf 14161600663) (lf 1044926384021225508) (lf 14161600663) (lf 14161600663)) (lf 3211569)) (node (node (lf 10256524826167014998022) (lf 136353670201464) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259547) (lf 1035953273251348580) (lf 12819259547) (lf 12819259547)) (node (lf 13208400242012121219142) (lf 7305793463174249873470) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 10671579287) (lf 136354072559656) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 7231871349203642138632) (lf 5570601027) (lf 5570601027)) (lf 2007267) (lf 9060286516))) (node (node (node (lf 1122313) (lf 1116978479696379928) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1117018059967332404) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7674638250666331865110) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 3288473609) (lf 116559776546860) (lf 3288473609) (lf 3288473609)) (node (lf 105564995960976) (lf 14631469128) (lf 105564995960976) (lf 105564995960976)) (node (lf 8523604047) (lf 7305703377987562766374) (lf 8523604047) (lf 8523604047)) (lf 3506497)) (node (node (lf 88520954929289) (lf 864785690750451752) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216672815) (lf 134705744773128) (lf 69823216672815) (lf 69823216672815)) (lf 9076870068535266394278) (lf 10470088715)) (node (node (lf 725166411895472272) (lf 819749697295401004) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11953940559313576148996) (lf 1044942874816839688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147447) (lf 105557948628999)))) (node (node (node (node (lf 1335429) (lf 136353133035531) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1035947772606201900) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 7674593209172499939340) (lf 15503843527) (lf 15503843527)) (lf 17249018089)) (node (node (lf 1269899) (lf 112160387006488) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 112162400714806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027423888) (lf 6493992592248802672672) (lf 14027423888) (lf 14027423888)) (lf 3277079)) (node (node (lf 3422740499) (lf 100066027978806) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 14228750442) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 1071984265803972646) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 14698111123) (lf 116560446799912) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 7674512142180183867400) (lf 35738356162593) (lf 35738356162593)) (lf 130307430383788) (lf 10470088810))) (node (node (node (lf 2483101701) (lf 136354072559627) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1026926274868150324) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1044923084412551188) (lf 927853687049044106) (lf 927853687049044106)) (lf 1720444884563509310)) (node (node (lf 7527046280383705464964) (lf 1035911484024619032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1144014369366818870) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1071957877122252832) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227943)) (node (node (lf 86321931657349) (lf 139648446742600) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 126458468663398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307766132933) (lf 936856486981271620) (lf 130307766132933) (lf 130307766132933)) (lf 3539307)) (node (node (lf 4228128799) (lf 14228750376) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 828750301493461000) (lf 141300197695665) (lf 141300197695665)) (lf 1144045712428351662) (lf 94561490010123))) (node (node (node (lf 13221666949) (lf 139646433312779) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 139651667968052) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 7674539171474529533974) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195139)) (node (node (lf 1433735) (lf 10469572648) (lf 1433735) (lf 1433735)) (node (lf 3288703017) (lf 119859653197888) (lf 3288703017) (lf 3288703017)) (node (lf 1745049) (lf 7305703376888051138596) (lf 1745049) (lf 1745049)) (lf 3473717)) (node (node (lf 12282175639) (lf 136354072854648) (lf 12282175639) (lf 12282175639)) (node (lf 104466222563482) (lf 1117019166055792742) (lf 104466222563482) (lf 104466222563482)) (node (lf 128108608643239) (lf 8781587032269226901566) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)) (node (node (lf 14966579351) (lf 1144039658134208552) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 828759097586614280) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 136348502523956))) (node (node (node (lf 79790579942186610048679940) (lf 864774695634141208) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 139646433312820) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 5436219409) (lf 1116987276057837612) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 125358956118088) (lf 3557187603) (lf 3557187603)) (node (lf 14967070879) (lf 882806693175001126) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 101715631349909) (lf 119858310512680) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251527134608588390430) (lf 134704134553680) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 9076870067985174806694) (lf 83571943735320)) (node (node (lf 864779649611399312) (lf 981890283426283564) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125908377182403) (lf 8191291192222633558024) (lf 125908377182403) (lf 125908377182403)) (lf 17114800375) (lf 1026926274868150279)))) (node (node (node (node (lf 1335431) (lf 14227947531) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 936849886958714892) (lf 44535120453641) (lf 44535120453641)) (lf 9445854497302812360888)) (node (node (lf 9887652990688889487364) (lf 1116976278525083672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1026937275487649846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 828753601639006240) (lf 14698586323) (lf 14698586323)) (lf 3162395)) (node (node (lf 12013707411) (lf 116561118724160) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 14631403626) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 999900284157935664) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 86322065875085) (lf 116561117970472) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 6124994647185017716744) (lf 106115691421881) (lf 106115691421881)) (lf 7449960527) (lf 94567328481320))) (node (node (node (lf 4630618117) (lf 125351439925259) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 13690798132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 7674638249566820237332) (lf 114912724082885) (lf 114912724082885)) (lf 141304358756543)) (node (node (lf 647179) (lf 119860458881048) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 105560230395968) (lf 11745452199) (lf 11745452199)) (node (lf 1827015) (lf 1044943975939096608) (lf 1827015) (lf 1827015)) (lf 3457321)) (node (node (lf 702645114753925252) (lf 126457528680550) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184537) (lf 125358553514084) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003074085041039229092) (lf 127556637884486) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3441009)) (node (node (lf 6375596059) (lf 136353133035560) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 8191075019440519381000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 202317522141232) (lf 119858310512647))) (node (node (node (lf 73735) (lf 85772107841560) (lf 73735) (lf 73735)) (node (lf 1333088032240467976) (lf 136353669906484) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6376005711) (lf 1044923084546768918) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 1695919) (lf 125354795368488) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 9371972915721065496640) (lf 4362477585) (lf 4362477585)) (node (lf 122610245066907) (lf 127555698196516) (lf 122610245066907) (lf 122610245066907)) (lf 3162431)) (node (node (lf 1253401) (lf 1117018062383415396) (lf 1253401) (lf 1253401)) (node (lf 1581245) (lf 1144050659424714872) (lf 1581245) (lf 1581245)) (node (lf 135805324288199) (lf 1071984267817238596) (lf 135805324288199) (lf 135805324288199)) (lf 3416479)) (node (node (lf 2214797329) (lf 112161729183788) (lf 2214797329) (lf 2214797329)) (node (lf 13624729795) (lf 882806691161735176) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 139646432870411))) (node (node (node (lf 84122371432581) (lf 119856968302616) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351106279510409228) (lf 981890284097372214) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 7305793441184017317910) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 14026940557) (lf 10469572660) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 125351439925320) (lf 1466531) (lf 1466531)) (node (lf 17114587295) (lf 999900283486847014) (lf 17114587295) (lf 17114587295)) (lf 3211591)) (node (node (lf 10805780617) (lf 1144008871808172072) (lf 10805780617) (lf 10805780617)) (node (lf 12953575583) (lf 134705745363024) (lf 12953575583) (lf 12953575583)) (lf 15638249700) (lf 112160387686424)) (node (node (lf 3422871587) (lf 94565114118188) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 1071984263790706696) (lf 125908377182341) (lf 125908377182341)) (lf 17114783975) (lf 13690798087))))))
set_option maxRecDepth 524288 in
private def p26544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a363a5868c8cff1d6c33f46558eb61952379c75b0e151bc637986f08db31bcc36c46cb8de61b2a38cc71b0e311c2638d87088e2b1d0c39a47138e861cb2383c7430e0d1bee3a187228b971d8c2e546f78ec61cba373c6e70df51ac638a86b089371ce424d46ad8e721ab232bc75d0cad1abe3ae86f68cbb1d7435745cb8e8e172a24dc7130935003e32e800e8cb3196400746578cae003a32ac655001d362e02a8d8a9ccf03e40238de09c2701ac7094dad813236b26d4c0991b51399602a8d989cc704246c240b7812a02da29fc5e50a7d092e035824a886f026c21b443b813610ea127c06b049d0936035824c84a301ac128426d813209b220cc06d08310576034815c8113019c04440b5812a02d2059c095016514f62f2853c8a8b17942a245418bca15022a1c5e50a8512de2f384b68c3f178c30f4d6f812e35ba0ccc0970331398602681f684a701ac1294e0b8592382a72fc5910c590206034804701013976137822a9bfb112c24846c98e861b22367c0ef1bf91b0636786c09cb716542284de7808e03e40338de69cb307340f74e578a02395625284e88dcb042424846b78e2a1b921e2c6b70e961b821dec3c50c4a0ef2001c1c100051c4637387108d3f1d6c34f4e53811a03a413b803d013d394608781610299393e14f80fd05dd39361108d788d0b11f42bb40c38d0a030a725c10b1c9311cc07040a39bea028a723c39703c5391637e86689c871d1437986f1073937fe18185eb1bfd390637f870d8eba1c3271fc099056e038221cc09b087138f608381ee887b026c21e4e3b80d60ae40704e35837a023c71a4e39858e16ca71bc311000538d608a831102a538ce01980a29c6303341774e2f88b6017c1e8841f081d1a0e34180c29c5b11ec2d94e2b859216ca70ec2c30b651a0e341866d00f51a2634480c2829f017c0b2814e9bdf032406d82ea9baf059470e467f8cfe030a11ac23504811d263af87490b951aee10282a08d33017c12b803700ed19c60b280ed04b20a9c001c05f0ce21c5435d823f0016000c6eb467180be19c434c8dee86ef18c41bb46e38e721b8a6edc00f0186376c32b46c58e2a1b1237cc74b0df138a6102829c8e0b1b9c382416b834605aa6facdf501853776102822a8d031a040614187818637740c34de584063792713c66d0cf1099604882649c4b370412e8e238d7e1d52369c75f0da5388616a839c9c3f0e7437886130de61d6270ec05f01da06d40f1814d1c37196c35543099b8e0c2270cc61d0691385e08382ee8cfb1b1438a867c9c2b1d443754e138572092a35fc7430d7d384616d83988ea31d4c3a846878d0e030a707cdff0609373e07d8dce8ec31d8c3b08636810304040b780809c1b12042d94e0b88ea0382704c4810a010c8603481d506420572025c04b010d381e3a586b68cdb1d2c3364dfd80c609646fe4e0580c2053a0a9c06102a5380e08481f49c030c0c6ffcdc70c1d020e02480829bfb00d403b46d38da60c0a33bc75d0ced37ee6b8871c9bf3166c5ae4df78366030c0508df58cfe1d6c33a4df3808e01240d646618e0a030c33086889be31a0c06147018e961c026f7c077000205326f6c04b010937ae04f82e10cee1b3e3ae86ce9bd3026c34ac46f01c1196e3a5869482a7030c341865b0d2a054a6e7c0950346373a348c75b0d21379e0af80809ba301dc0618dd10cd13796162806b063e092a352c7390d49378e16283328d671d6c3594de180ce0202350c75d0d411bf63ad86fc9bbf030c341865b0e0210326eec6a11bb71d743404dd981861a0c32d8695029d375e0a680770d221d6c334468b8eba1a2a6c6c09b1b19197e32f86ba9bab365c2694dd38eca1cc63af8730846b1aec061865f0d0d08b6116801704691b3617080c30d9a37463ad867e9b9f013c059474180d60b14101824a8ccb19943a04dcd803200b41154d7f809a35fa6b9c5eb1ae50836106820f0bc136ae1b38daa8ccf199c3b04dcb82ae0cca6e4c0a708b118de2f586369b8f1d3c6e2c75f0da5198e3a886630dd60e62333c6670e9a18426e1c12b060937062f586109b7f08240174dbd840a01441174dbb8be618da6dcc1e107351b6e3b186da9b6f1d843b186d09b6b0bd41824db38bee19126d8c35706b20bfc13646d58ea61b526d7c0290056148a6d6c213058609b26d5c1eb014e06aa6d4c2bf04d9369e2c883f908a1369631985bb0ec21d8c39d44978ea21d4c38b448d891a033424b4da38be60db418a4da1802a00ac2004d9f840e08141ad4d9d86ae0d6c04c8205058209b26cdc38106ad021e03380869b33047c09f443587be10d26cbc09b08ee0f7c21e416b82d6046c09f4d9586c20d6a36fc75b0dbd364e32783650c59364606680dd03dd05d603686050831020e033810102ea020a34bc7030abf1ce434b4555883215542af85e09b1f034c06c802e8413081c10485e09b1b11e421e4d8b82ee04fa6c4c61d030213726c3c48101c107de080806702fe020a0f8c1f7019207c26c2c4730929021603380849b07041c1da82ee886b026c23b84349b0301b41eb84189aff019c08280849afb0da43164d7b86ce18b26bcc60f0a5635de3a7871f8ebe1c7a6bac5eb0aee16646b9c60f0c6a1d346b8c7630ec135be09381989adb17bc30844a38942128c0174d6b85b21702129c20b057e094a6b4c2d904f1) (q (ReplayFast.packedGroup 6 0x3f262178ec49f8f03e40424fc587fe01542a14fc39dee184a7e0c5e11f7f11ec1f384369e5b0d7c7964fbd80d6093401280e09f770d7c3164fb98bda18327dbc49d1f6b18242f04fb38092021a7d8c5c7060d3ebe28885289f0b180c1c18f849f5b12942718f1f09a50c267d686fb0a56170c2e383090c1d3eb636b8755060e17143074fab83963cea7d4c62b035606a402780b69e2f14fc29e80591e2d3c762ce85111e3a16227d3c59b0a2e16227d2c3690b2a02c414e4fa3979a33dc20e8cf89f4333ac67d85871a053e7e385873e9f3b08e46804f9b8ca2187a68dcd1b184209cc6904f99843e14ba7cbc09b012e139a7cacd710c693e4e2f285930c593df604a8099053a0a5c2c98f7c9f231bec36b4f8f812a025c0d64f8d812a008c0098097028a06b27c5c09b012e127c2744f8983d20d127c3c03300ed3e1632786469f070bbc14b4f818cca16ea766c365012a004c04c80251b263b3414f4f7f8a3217827bec013004a08c27bdc5110a553de624a84549cab026c04b8e549eef07a41e04f75812a025c0d54f73857e082c1264f7185723d927b7c053016d3db610882130bc13dae312862105fe3da62f0821306b53d9e04882a50d0d39be2408e6e9ecb080c126465580c607ec32a4f639dfa10f27b0c09308ca19fa7afc5f10c693d760838f5b839603827acc1071eaf07340704d25876a0e946924f55984200ec6224f538ec21d327a8c52f09a335dc30743e3894e13441f185e09e9f14442964f4d9e76038404b835a9e9716f47a4c6650ea93b1e763840c9e8f11fc3214f458066028233ec2730cf93d0e02a81449e8319d404f467d813e19f41324f3f819607d279ec0f108b6376279dc0990582038279cc2c504953cde32b866a9bb301846ec4f358a3e181c2f046c18c8216ca170c2a505c21b041324f1f88ee3c7a799c58b1e630dac131835485e30a4c07e80b685d30bc406582e89e5f1b543754f2d86f60be41aa4f2b816206ba794c5a11e4f12246d24f258a1e14aa0a3c6510c59050e0a3801502853c8e2ce86349e43176c29e484b8e2a163240ec2c107251e563ca884b09aa207278fc3df08313c76294870b0e653c6e33285c09e33014c2228f1787b2100278ac49f096d3c4e0588f11832606b2787c49f1e1b0fe425b4f0b8c12134a427c60906610c5e17a836d062d211e2ed853f0a7a01641ed84008f2b1e5442785eb0c22211c3a74f0987f2150a423c7310f2a213c0498091108d3c1e30481570661211e423858d8b3a1632782c51d005d3c0e09e84b6905b147428d802e8f2b1e5427a882c8f2b1e544164f01893e138a3cac7951de6207277fc1931dfb12942724efb812602442c64ef986c218b277bce1507353bd616c827a9de7127c778c19309c93bbe1b5839a9ddb0d8c3164eeb89ea191a774c20504d93b9e04980911dc13b963a887329dc71d443084ee18a22163a76fc47b0b613b7604a80fb01c13b6e00a822a9db336ac1b380e1012a06aa76bc62b08a11aa60f186a9013d3b5602980b49da701541184ed18cee1bfa724c1cd02123922395c03b00c2039c04f872b1d9f1a4433a4ecd8bca08c2765c6870d6e0dca764c0e9007e028a207c039083a103c763ce4500f13b162798ec3894a138a760c59508ad3afe26f8d6e9d7b033406585b29d77040c75cc04d01093ade25e84e29b1704746c5414d83820c440a64eb581d600fc04f4eb383920ea40fa4eb19d56068c0f84eaf816206aa756c5230bc13aae6e781a3009e0a4c0a385e71d493aa61f183e10bc1061e04882ad030d3a9e3a984009d473a8c752c3bb076618b2751c2ef05e2037c05884929d4311c420c444d8526113274fc10b05dd3a7622f867e875f0ebc3164e9b9c4e02820b6c055023605b409f4e8987260d8c7444e998216124274bc3a90576385a74ac2af1be13a4e32786449d230a4c3164e8f875618b2746c1bd03113a2e1c98e8985f20d6a743c37f01c1361e0ec8d869d0b0f2c2064e0b83aa01a470546a98cee1aa2195c75308090c9e19583270bc1361e1648d869d071a3433c4e818d1604ba73fc75f00ed39f601682309cf70c0c6e286e9073139e6702855f001d39de07d84949ceb18742c24e1b9c36078a739c3a7069139c61d3862c9cdf19042da475f8ebe19a2119c2331cdb00b42014e1b9c363812735cd9f045539a613780b6889b113405b4e518c02190a71ac1d51c67046c0ae429b837604547024297853618ac14b4df78c820b241c94deb805208ca3b1c53b08091d7e348814e8ebb03fc22580b68eb719e432d8e048ea70f741ed85e0852b014414a844f016d1d2e164863d07251d1e0248de08e6b0a9c12a803d81d200f413b87348e8718742c147398c120cda19ac609065d0cb619685d906691b0e36186e306e51cd60468dea81470234051423580c608d2397c0e71bed155603685548e5b0ac471a472b836a39420a7c1b5029d19c60da86708e470234719472180aa08aa03dc05f00f501de02f807680fb017c03e407980be01e211fc063047d06260478188881f0194207409f811a027a215c09308551036032840c88270194209441180ca1042121c06304850906031824082a301840a8414d80c20532214c0930851028604680a08e371d4c39546dd8ea61b7235ec7530d791a763a9869c8e171d4c39046c78ebe1b1a32cc74b0cb1) (ReplayFast.packedGroup 6 0x172c3a640bf80ce122433880bf0a733fac5cb41698e061c042af8df1000e381205fc67109120364063806d00ce02fc24a8bf0817f02fc33884890d3a1b8c29c86610a9605a229ccc5301b2035c06380670022007c24a8b6d178e2fec5fc82310e420d2429c8d930b65198606c80c700d6019c24a8bd282d3166462984890ce202fc06c80c700da01ac0338011003e0acc0b4849517ee2f1c1188583098214cc2bb416988d616643718c53091219c40b4806d00d601a4033805d175615c40da90330f261dcc5f781df0796198238bc70108251a76244867101b2031c033817d0d391b8e06c80c700ce19c4244869d892a2f8a05fc6710912314c05f816980ce142c38b87510d3a05a435c817d02f22eda35cc6130f0d02fe33880d9018e125405f465f8a3214fa2a6cbdd17a9046630984250e121d5a05fc06709122fdc5f1821718a640cc0be8bed079601145fc8119017e2f6c0a485498b0a160c1bac5190a85052606b80c70b0a164c17540bf80d2019c5d481b500d62f4c0fd825501e602fc08b411980ce02340478b8b175e067c3b74117854e01743408687046a195c32f854d0a92045c08c823f0b9605243a6860d0f0d02fe035806717a60a9c0348ba9036a036406a805d017e11ac205846317f609045fa86b50d72195c3718115175e13841ba85008ce31224629806b00d231cc3d4903302fa19c43d2841d10363fac684877719011cbe047872e9037314c819817d01b2035c06a80c700d6125465d8d091b0632bc0f781a304ae349c1ca881b18451e960be80d901ae0354063806d00d61e9424a8d0d197a095c6c18caf03de068c6948395184a206e153803c8f4b0364063806d00d601a424a8d0d19061dde12b81650eed19c63d48c5318e605f426e85e71036122406c80c700da01ac034801f0f4a10746708ed30e420d141a48539061a0d9431683b7077212546868c83197a19c46944ce181b2031c036849519c51e963d48c5318e640cc24480d9018e33843d48c5318e605f426e85e72066206c24487a499c3125467047a598a60364063806b003a004400f8ed30e420d2409f853906ca18b41db84951a4e40d468482590f49206e244881b01b2031c03684951ac1206e24480d9018e107440d84951ab9206e3d48c7318a640ca3c9c785103604e43c947a98912036406387a91927125462845759b8a0c2a2b8c5750baa15c23d4c48901b2031c03687a9092a312a3d4c489083a3fac62487a91926314c2c24caf81aa031c8184c9380d630f41fc853b1872095c3d247a9883a3fac624806b187a1d8c61c82570f5131d60c0901698e7122406c80c718e612546214c73891231cc0bc8c5300da137425a8feb1fd931ce62980691926057c63a841d09ba12d46398165195d324e2448c5301b2031c0368c9309ba12d481ec4951fdb34f46a7c41d1a6d324e244806b00d2008400884d71a9e10747f58b771a8a33f463b8cb31a6e351c26084b901da06d420287630a6233742f086990cd21a440a78151022a0c44649834f1a611d8e01080110ec5353e06c80c700da125469e4c958a763fb2396cd4f0e5a325281dc5370c5930d6036806918b6058c61a5039893a3c3281bc5eb0c6540d62ca80b108b119863308412a06705f425a84dca06306040fa502f87a210a2816c6d30e9d40ae26b8348a0531c7c813c2230a5d3a0e0508e83025d40968118be0a01b019c5cc4ddb80d2019c5d54b9580ce2f025c9c3632019052e036814b083e1084623414b80da019c5ca841b172505260a581491bb5408e20f84211a69408633486fd08193b4676880a0a03f164c6c9501d8bfa0cec7cd4c5398a6122426a8804a03712243d0423d8d3219a411e867e9cf70bd473d501385b60e72207c3cb081d2f46036806b00ce2f44665825b19dd33c6035806717a6333412d8cf0a0073e441814c8d86d60cda62cc6af07d930ce0b08ba2985b30cc0b28167185930ce619816318b1314e8098c8d18a5400600e8011028932368018c8d0c3a3fac8008cc300d20594644500381aa1354260815f018e007400881f51fd6400c80d81451885406e034806717c640660b18c76a007187419d90030f51314e26a8c52a02f0354063901583ea0d9c0f74c5398a63fac6a24c8d81b2031c24a8ff298a7404c30e815f00ce0074008814517fa32340b18c52991b01a4646501389b213543c050118b4218ca807c3990de21daa5eec25517b93cae1b48f2aa01b064c0d4500b9b8a0c12804c77b03c21fc2803c10f1bb140160b28167185d400e0338011003e3fe41188fef17f201ac03a87e3101608e4688500180ce2fe27ffc0d7018e0bba656ccad17813ff61c0835f07853fee0358069071a0be419b4ff980d6019c5fc8d1104ae339263ac06d00d2019c63a8be102ca32c27fbc25904ae33527fac2590eed3fce034806718ee2f8c0b28cb29fe3095c5fc4fef80da01ac28c85729fdb004400f82309fd703640638494800b19bc381841f081a001403c4235854e08d27f4c5db0bbe08527f3c26d1fcb0be47f1c36106ad3f8602680869fbf116c21483ed0df21c3a7eecd8f08313f6e23f8418995b32b412c8ca49fb30374066817103e93f5e08881889fab180c3224fd3855603a46f84fd1841a092a7e7ceed016519f6152867c9f9b129c1f385e09f97005c09f43758c5e19045f4839706e9))) (q (q (ReplayFast.packedGroup 6 0x1acc32a8e050812030412046b190362dea347c2a70d1b03cc6ec4073800e01cc033803d00d21a345d1841f1fd64062346c06700e6001c0b1868c80e701cc033868d9fd612245f1434381b2031c6fe4073868603b407780e5007a107c3468d1d183601cc653468d81b2031c24a806d007a107c1a180e5183e03b43bb8b770d1904be06380210022100c05b812f0a4a09bc34786b104491a3606b80c705de0bac1dd83b31d210d0e01e841f00da01ac1a18feb1fda33f46a38699192a33721e9c43f091d0d0e7f58342874b0eb47dd4343800e00f420f806918ee043c61e423f836a08ee0878e0483bf070c702414d9d021a4a01ec03d03bd01ce06c8e76807b3024003878507a61a34036806903023fac5f6861d192a2eec0a6816300e631b463083a518fa00f4601823b182a06740888c54807b01a4036806b02c631a40c0803503f60a9c01e872d072a19e4703823f061a0d0a60ac06900da01ac63482a71fd6320c0c0805d0476067460a8c550d4a023c0de848701853056034806d033a3a3462a476d889e100a0a6c785000e0f4c346806d18123fac5f68c951776060401a8069186a03c403b86690d221db47fa8c6d021e05346928cae8edb01b47f58bed192a1a3401a806b19de01a4036806b18d203c40c0876d00ba2eec03b8669074a341415481c10cfe116c3bf8c15088a342a61ac78507a601b47f581810d1a01ac6868ff51a512fb63468c3502c62fb41d2c3a5195d2fb661a806d00d6343c6b08d2b1aa60a9c078825917d930d60368069190930263c2806d18123fac5b94c0987a6001c09580bf1b112dce6ad84211ac11a361da8ffe87a71e14003806d07a632c461f8ca90d1a1ea4149806d16e630e2346c06d006a3024072868d0cf20282346c06d00d2316c087812b186a00d4346812e987f001c1e9878500da01a462d810f025630d40358ca10d9e30f6335868b006a04ba1e9cfeb07a61e14003816700da01ac03484891a1a320c6948c2f821e2fc21e9c48907a5309630e8c9287a73fac3c2800700da01ac0348d3d1a1a320c0878fff072a0e8c1e98dd68ebf043c3af4bf18ebe1b3a0efcfeb00da122469e41a1818e00440d081de97c3389c3674bd1821e053a5ddcc2500da2f4412b8cd69093035c06383af05cd1e16033806d1fd612245f8477380760c3e07380a08477035406381ee83bf0d8405941538076039c741414b8bb612da003c0d9018e1254003411789ba02fe24e84b6800f08ec003806d00ce02fc5f08bdf08362f8a05fc0070476300405f806d00ce054c5dc81170a0e2fc208bc0070476052c600817d0c3a02fc276806d00d2137425884d30c0a18045dd81531772045c23486e30a0e01ac033805d17a62fec2a5878510921dcc0ef830e9777036406b85b4977301b40338bb9177a106c5dd4c0180da019c5f98bd997de106c5fc4153817e13b4034823b000e052c0be806d0c3a36242588152972f106c5e94b899716106c5c44b8d97b2106c5ed474380da01ac30285728dc701a40338ba508362ea20a5c06702962e5a205cf490b7508ee7f586e30842102c05f84ed00da34f4625823b1ac11cb613b809e8dc7102c00380bf00da34d46238feb00da356422f80f102fa1b8c283876e8dc701b40358d0700d231fc06a80c703ea07bc1d2819b0e591a7628c853c8ce31c1c3c385398eaa184a205c41f000e0364063806d207a001c20e841f01b2031c24a8c49000e107420f80d9018e02fc24a8d5d09da08ee3a1806d00d2181426984b10ce101c606c80c7091d001e06c80c7004200443718071080212d4003823b083e123c628423b8042004420084b52019001e010801100e2100426b8011004201c4003861d080212bc05f84ed00da01a40a9c4d30c120d12038c007003a004434e8070822f01a403381b903862e6a038cb8d017e1b8c2348007103601ac0348539188218747f58c2f187a070c2058c01088a113c62783d1187230fc04982a704b203bc02e8c731be2057c0388701022e104c005823b02a5102e40d8feb0c3a102c61f8c93829230e67ff83af876e0eba205c0e5006601ac61e805d0022007c12c82a70816028c61c826f0a7608ba620c0d9018e324a29cc0670a712e3605f86e3000e019c20f8b9918820fe42838d8917193106371841f000e019c73a8b988dc701b47f586e30912312a371c6e3000d1d8e03680690bb6175426947218b420db47af423d81aa00740a8c3630331001e7f5806d00ce001c25a8b911882107c621400780ce02fc035806900ba32ec2348cbd18862f8c63b8cfd0386351c3b1872119ba3fcc659803704ae03b403b86690dfa1a440a8814f000e003411e8412997b02fc65d8067083e2e443908507176d32ee05f806d188234f4390850719611c860bc87209973371c1824c7381de0964153867f1bb219a40008076982b3094077806d00d6332c60a803704ee1c8c7138076984b0b2c12c8bd097db070471b4bdd9ea63702205c2a703f609dc051809f081619e47038240975f095411a481b804200442f385e508091ea606b80c705d51e960c982f906ad1e4e3018ffa8eef32cc20f8cb08edf32e420f8cba8e4312d480046e3896a19c234ec4b502fa0512338c17d20010f563a78dc51b690f4e1888d5086271d7c34c430f8a960acc6f88701082600341ea83d302a60c4c18786618c1a) (ReplayFast.packedGroup 6 0x120416180e08eeb17641aa477182560c2a3b7c579097e15b23b6c20304951d7e17c832e8eb70884295475797ba13b477946e38bfe1b8a39ac3831fa91b8e1c086448dbb1cc439e85bc8d9f087c79246b98052005411846b18c023a4a354c5c11e92184a34cc47b058616c2347c48103b21904280468d89ea3bf2338c41f16e5197632e8b090b362c3232ec5a10b3a2c1232ac35b050236722d7cf9f0b7916b60b98e668ab308141174553893e139224bc5e10ea61026290802e868717ac0dd430f8ab63f6a145c20b1b510a1e29d8059045e1614143828b051f185c316423d88f2138428042258c0a15b20d0c5ad01be16ba0a6c5a10c6a1d9c36e871b062a171c2a8411983d20d9c32783c0818317542e785db041a0ae412640738796117475a86790e02103201ec04d1bc100760818088800f01a4033801d00e600f4035802100220684003814d16d62e7c5cd8feb018232bc08c8395076a376c5d08c95173a18b439a85370eda2e020a6c06901b2031c0108011083a107c0a68225091e046462e8c890806030481d422581b2031c24a841d083e08940a680690232317422780c10c59089606c80c7092a10740a6841f00d201ac08c8c6b18ba32246028c95195e18746498c63072a1cd4637400780d20074039803d000e01ac1478035083a107c0b3814d044a3fac6358c89180a1874649830f17c231ba112c22501b2031c24a841d029a059c20f806900d60464635844f088a30e46438c6f08c60f44367823d0cd1089620e814d02ce03b420f803500d20364063806b00420044247811918d63224201861d0a4a14ec6498c6318de095c0fd86990cd619dc32e872d044a39a4602428f80ce00740348feb09122ea20d0c01d007a036406381a107d6107424a86e2834301cc63a806900ce007401e800701b2031c0d08b9b174a12245d4848f068610fc5c08ba70076118c1e8830f0cea08f63798428834331d4314862b00d204ac0358035083e3fac08c8c8918d63254631825718ba401407686990cd219ac33b81a1187231ba0d0c6b300d201ac63581fb054e0904204872d180a068462b808f022219520a6c06910362dc208cc0690dc6107420f8c80803b01cc01e814d083a107c08c8feb1aba1874003801d0256045a0a6c119003a01cc01e8007047a053426e423d825602fa0a6c0670c3a3fac5ec4119803a01cc00383eb091208f430e828f02c21e1c08c8007051e05840da810f006a0534702428f80e608f430e801d000e12242a9828f07d6125c3388424892f001c01a800700e60074244823d0aa60a3c30e84968aa701cc11e861d091200740038559006a058c24bc553092e1ae22acc073047a32547f5861d09120fac06b806b00ce10945e98bc70e0e1d546c1861317b609543d74553821e142c0a681de851f019c0b18feb177908f62448007047a058c0338feb17f108f611e84d5003a1e0211ec01d047a122435c87570e32142c27687751dfe1e0a11ec48907d60074003810f025603640638011003e05840da823d09ba1ae43aa8e050e0e157c337828f2072109401a80ed00ee08c424a8ff8851f001c0b0801d0efd08f62828c528377199c319412f83f62eba060c3b9195d01761d78348803b00f40038073018204bc00e848900b901c6331861280bb3fac40d818100ce2ef402e8bdb184a2fe202ec06717ea118c049806b17a6057c2a9401d825e0084008801d09ae100200ec12f103601cc2218c39025e111403880c100ce0074046848917150076097844500e203040398181007a001c09580d500ce00741478bbd176a2e0c22e8b9501ee01740e181bb177e2eb4270823d035e066202ec03b00ce01ac5d982a700ba028c13b8c9517610a3e097844500e203040af8007021e00f403580670ab22e2c5c28b8708ba0a3a2acc1b502be001c087855880e310fc03845598eb61dca2a9c10f051f06d43474149836a1a32097cfeb007a03040338149171a01cc003812f03022ee407981811772057c0da810f1c3504be03380c1029200f45c68c0100e606045dc8395072e04bc22e828f17d104be03380c1029200f45c68073025e001a18dc2650d8a3d9a097c181177204bc15380f3036a057c80382db0ee10a3e0338b6d01ae0354235846917f62fdc7378df70ab2154c18d84b90bc1052606080730302057c01e800700ce3fac5dc8c01036a18740a487a91ffe15241378395051e2e2401d831381ce1aa2097c06b00ce2e5c5e740c19fd600f420f841d000e00d4039818102be01ac358812f01da03041898d111a1218743af807719263254678431381da107420f86b1185e0c4c3bb861d0ebe1a643b7477781da107c01a810f1ff239fa189cc2f083a107c35880c70626357414a8d2d051e2122189c41d083e1ac4087861d192a324c5f88d268183107420f80c10626308c64a8c26862703b401a8011003e2f4434986771cba027a060c41f006a043c03583130eee34440608ce4862703b420f806b182e0c4c60747778c3a03b420e841f0d6200d408787771cfe324c67847778c3a107420f86b1006a043c060875f0d9e1dbe6498cd8825f107420f86b1006a043c036806b0ede328c661812f181632540608c9a825f04bc64a8c9a825f01ac651803500ba095c0fd812f089e111461c8cc11956024c1e88f370d9d03060fd8257011a039434c86690d22)) (q (ReplayFast.packedGroup 6 0x16441fc8e3905ea150c700c2171c01349e104822a995f3cb465784391a4e10ea734cdff1c73176c7774caf87f216440108cbb1e5a063c5de80cb01be09ac21e83e5092a39d2605cc0b0ae611ec71c4c4785f20e341ab4b8b85f20e341aa479799962aa23bac21d1995190e16c844389121aa2216c42d129a3bfc59c842d885a1dd432184428c9300bc17f84968887127c77984e50c920fac2f388f512ba3b4c4b38797088639a2324c649096e04ac47a895d124e088c16c830912ce19345c58cab06d639ec48b4643885a1dd424f8caf0bce190c1fc83d907fe10dc6c782ff0a3a31ca321cef30c8625023cbc64d0bee2e2c66e834f1f81190e24f84b70c923bcc657809b08621644321859102561e5c47a8967124e0b646e3851d005e013c62384589cd323d44b3895d12661224813871f0e7a35ac49389638ca23eea3bac42d1de61dd426a89668eeb10b4779849f12c639a41f588f512d21dd44ae4e69896e04ac3058e6912d11b4e11185eb0da5258e2168ef31282127c1fc84b702560fe42c889691d66258c7dc85a112661d5476fc4891f013ace28c8dc6885b10b426a8b5a8c871a743214cdd8c9a3372321c64d0bee2e2c321838f1dbd1dd67598dc0885b10b477b464986be19243278774956f17ac2f78ab69def3bdc1f58a191da62d4277bc49d096e04ac50c8b5104460c22777c3f9096e164401085dd0a3a0f9c737843d023a03742378e75033110b62168b1e9b8f371c2a1442d8b220fe4216843d07ca0f9c25b85430256371e10b8bec885b0fe42c8846f08b210b406680210bce026c24e84b70256013c6e38fcf016604d40cf8f6b005d1b4e6e08d790e9e171c3694ed384463d4481385c5200537fe17a85911e12085c6ff4bed97da184a75fc36b0cc53ace814874e9cd3257447a8e6912cd3a461a283c09d1b2aac56c836d16bd3a2e3038e838a421782740c223044225f273fc28b06a939de1fd84589ceb026c637802f07b211640cf84b69cdf0d6c1ab82c104d939a62f582231901397611189769c6f04ac6404e1b8c2212dc3a78e078256402a6fec36b06b137de17c8b809bb71b54385830718ba14b24f8c9f10bde39344bf4dd780ae100a6e3c5d50bd23c24308821717d936ee2e28c1698bb0fac09584b6825f03cc097450586da35b462e874d0a0a35c46dd4db38c0e125a6d4c49f1b37016402a84b69b17178c17c85fd0bc1362636a8cca977b2ef41364d5b843a09e2331c6630c1d356617c835c9aa30db473d44d189a23eba670c2cb19c134d616a8e7a92df088c110896e977b14745de4d2b80b21012330c2f50cc134a610f8d789a4f037c016826c9a4b03ec0594d1f8b9a173c2b64c9b8332326c1ac477587021dd268ec2f91e5a0dec2fe833b05160cba687c22112fd34362fe833b065d0d2e346834b0c8d342e0ed8eee9a13151429f83fd1e09341e8078c4a9a0b17746ce4cf18c123dfa677c2231927324c6b64ce384460bd47004c49814e06ac62481ac99c3076c1ce4cdd8bee190a66cc22319970bd4181478186c61e02660c223061532f628b85a50b1132ee1af82f906f60d5a65cc051016932c61f38522995f12b40cb84e4909317644244cab871a180c3234ca985f23cd2651c3df08ee10da650c5a51ebd326e0cc8e8a8eeb1dd43234c95953a0db459e4c9385ea40b2643c519190b18142f04c8388de1252640cbed0c2131fe09a802e98fb0b6c5fa4c75887a11bc22c4c738c021782637c3fb1e0531b61b2814698d7047409f4c698c9a2e2a631c00710213186003880e8fe3001c3f84c5d86da2eca62dc5490a89315e06e815c98ab00ac00c8144988f121435440218042311a627c2cb0739312e2f9836d0c6931260f38144988f036421e4c4187ce10f261cc38d187130fe3278642987b18142bb4c398c06192a61ac5ff0a3215da617c213040a14fa5d4cc0117521d9a612c3311847073c09181989837042424a4c17a05a184a324c3810c9130563a88612981f1d3c3094c0b8af214645fb469d8af21a72604c731180b1cf42dd4c03891216ea600c5f120212fee288875a97ef17e42b64bf59a3a329c2838d1e97e305742694bed8aea1d3a5f4c02f06022f8625485e097b712a40ac8f0a97b30564254812897a73cbc1ce4bd1803208c25e7c2e5054119263278648828f178c0a34bc781b607d25dfc59d06852ef61028542977716746b943d587aa35b25dcccb91ad92ed62c6859d0e2a1da431a4bb39dee35b25d7c3fd175b08a42a14ba98ea237025d3c5a11ebd2e960e380e097470ff422c47cf800e1f3a425c84b16852e7e2f58d78973b17ec2f04b9b856e0bba5cbc6050b051e3e003878e972b3b942c64805800e20125c6c1e110c1192632486470bfe1a625c5c5f70c8d2e261028230830f06f40c3472d81e61cb2002c0f100092e1e1e68fde8cfb03a433e4b85811a3f4a338c4850ce12e0e0838eb29703179c7db4b7b81d602825bbc2bb1eb92dce01d809e96e30d8c7894b6d855a099211ec1d304792dae1b68dba961b07646fb4b098336362a226c0ff08992c16072872290930d7c6cd47358c9e1cd2060c5570181206e0238fc68f5f074c75f47a98c9a36ca3bfc77f0f0a02da3c3c439086e127c1ec84b68f0b005c00c826d01be10da3c1c19309cd1e060c984e50bbe0d6a3bfc0cb019a09b401684368eef) (ReplayFast.packedGroup 6 0xe627e7c39b0dd237146658aaa9ef3137425e81849ea72eec552442d819e10b2793c095013603140698f788ef7001c3bd4f1b871a180c782875e8037025c00d8fd4985f30bc73d4f0580d60a2c759cf3d06a909ae00f821504d60382324c5e5106219246c7806b00da035c2d985769cf73f3c7c04e398c1a3c6c3aa4dc9812e00947374ab582123722001c2b10622058c07780028043031c01047618bd617bc2f68ab480430364010849508a11b763b086dd093e3bcc0c984e908f239ea36ec6dd0ec20fe45274b97891228fa3b0c7611d661b745cb8a4e97e3145c2cd858a972f1d847a9836317e238e45cb4bf1a07204d426b8601093a16446d38457014e125406e84fd08e22fc25cbc5911e1212743b08601106231bc11547618dba0d8c5cb849f1f163bcc0c984b709da13a409a813d09aa13044188e6f05f21d847828a4914962efc5234f058912294c7828a79145a16742f98da49e0b2efc52b47619cde10c479e87dd0ec21f5a5cbc4d50dba2e5c5274c7f8b3a17cc7934b97893a12dc2c88c7f0a7a3c2409e8b9705fe08aa63fc49d096e04f4782801b18fd2e5e24e85e5172e178263fc49d096e04f409a851d0a3631fc6c780d50ec714043b14fcf81ae09b27e3c3631ebe0d5c45fc1cb03511b767e388bf07fe0fdc36e836309ae127430088311f9e3e0404b8fb707023f527e7c6010bca03643f8864f07021ac431685371f9d3f561ab835901323cf27e9c09701320d627e7c0d71fde16c27e3c395117e0ffc1fb83f906c61b7426b8fb7093a18044188f81018e03547b781f5096a06ba7dbc0c5019e07d47ba4f8186c63cf40178f7f831e39ba79ec2ff060200ba777c0931e793a4628e8214917f1b7475988be9b8718041b1864f07023a440cd83590132370a45fc49d096e04ac36e84d5117e3d4c7e382f5152537561ac8357013217646e148bf917e1b746e3863b0c9e193424e84b718de04ac6ea87f11dde3c162c8851b18fe025463a4eef8b2217942f08f0905e6085c7c04dd5896e04ac418859106c63bbc0cf8e6f05e617746ea8f089ddf12dc09585910bca115c63a8eef1f9a3c241798dd5842e3dfa45fc6dd0bca127425b812b026a04e409e8dd51f6e17dc6348cdd10b220c41b5838f1e0a17841798ac7060a3714374839b03c222fa7dbc3630dba375424e84b702563d4c7db8601106239bc1798fc698af365c21c8c5709a5212642488589f8f0c1436c8759164235b45494fb7893a12dc09e8139026a04ac36e8f530bca025c0c5815d0c02134c42c883100da00bc63f8ea905e60d3c32386231f6e150a7e0c3810781375624e84b7027204d409586dd1ea60d8c2c88dc70c9e193430088311baa39bc17985dd1e123ede10b8f7f1f030c1c36c87590c262b627bfcc17060e1b5c3328a1b15f63d9e2448d6a9bab062c0cf815d1baa115a7afc1a9035a03ec0fa4c7598ea115a7aec46f08793d4e1b182f9071a0d547a9826d0a3a37da7a9c38d05f20d5459182c3098630e279bc2d907313cce15b826c9e0b146c28c8d8f0b613b8e13183589d6713d47794dc38c9e0e046d8835918c70b0c3224b3387d200ba591c2f9071a180c73f833695370be461c838d0c062a661aa8dad0bc1216632783810c8d1b761b186dd093e3e2c779819309d211e473d84d5096e13040958135027a20c473782f305f22a6454d8859005e10c45994a9b9f16318c017843117722a6a54cc6dd093e064c2748ef308f239ec25b813d06c63e2c26088311cde0be41798135025613542768b2318c200bc2188b2f0b3a370c54c4b239cde0bcc5914761886200bc06b8dc11b621d341b587609cf70fe4700c3d9086d370e2f986331b6e0c12591c5eb1c1d20ee2ce90369063179417f851d0bc11b764188f051646370c36e859108ae02b404a8dc70b220d8c5af883b1cf5370e7828b230b221b7422b860b1b8e194c05680950b2220ec63f8eb31e12380455648319062370c1fc8ee29e43135c4634dc390620fe46e14f138a2e16947998f5e906320c477184d50dba164422b80ad012a0d8c41a8c7f1e2640e273dcc7f1cf63c4e784819f1cd520c64188dc38bd62c7c0ddc59d037617ac2818dc29ceb07ac1e14e698c121d7a418c6dd0c1616446e38da708ae194c24288311bff17ac7344dc39cea16ea418c0ad012a16444188eb318fe37fc55445c9893217246e14f0587f22c8a700c2f50bde380263fc5db0a3a146c63f84b69e0708741814ef78a3a14647ee4ee389aa2c82682c53d1a0a1512769c47509293ace04a8cbb1e5a067c5de84b704d6128a73dc4b70c2e3c8273acee30e7d39a630887550cca341e2ce85ba995f3d2c6e04b378b4216ea36ec363013632bc23c823d0a0210b606d81d91b61102e6578eff141a10b4657840b167a167436e8b37159632563288c0b9b8e2c4259bca9d05b2325468346dd9b2e34742fe8acb18161b7459b440b995e2cf42168caf167616745778489081637026e3c5e50b223bb2605c5190af2302a36ec2d90b3a109c36e8fa6995f13542168caf1de60d8c6e38b2316be39d45564dfd84c637f26e3cdc708762c8454983e507b217ac17a8e1a9b8f16741b1859107f238e42a18217017e04ac6e382f51cd20c1c57d8edf0dad371e6e38aaa995f3bcc26a8caf06c61794329862d0b2210ec1f38df69b87370c25b4e758bde)))) (q (q (ReplayFast.packedGroup 6 0x199438c85bf152e142a797c7251e5313545064f1b99962f4e7c88f7a8e4b088c16c8725091235ac3cbc73d0e3e37147bd87968e4b22d439281e117a5371e32685e31dda17dc1b181930582177c179834d09d20d64223836b035606b40ed812b1b8e0e6a78bced90bc636b400d802115aa2b5c53f89f705ea3c1611190031ef53b660108a35148622644f1848903c20b64721ce430b8139a616c8d6b16572cac1cc4c95820206ba1a6c2ff069a3252716cdb91b8f3cbc1824d8b8a2e17d42cd82390aa10b0668283631b9239bc1ad8357002e007c01482c11eda0e44070849f1891341627c842f09cd27f61b18e691cdd1c965438cd913f91c263928709084933462f1864d00360d8c2cb862c992b1ea4161826c98ff06a40d58c0b809e0512598c2c71fa12cae33286ec8edf14643b74a978b3213b466e49a185b61aa2461c59906d61ea23bfc2d905ae268221cc47908711b7616b85bc8a83129c2f0440b85ae1aa21d3c59d195d0cfe21383eb08a1006e36e836300360e9c3bf86511b8e102c0c98eff0a82064c1b185df0bb20c042748f9b08f20cfc21b8019108f05145d1440b8036102c1d3477f80360e9c3288dc71a3a1b741b185790816064c6cf8eff09da1dfc5718b1b18fe2a423bfcb3115d22cac54b85f31e51102e36e8c94874f0e9c010840a8ec313b4629467d918619f4617474b85b625da33ec2d9141918f65d1861f80a606b2205c3a700361b743268c0a874f006c36e83630c7a19f40c98eff1ff213b42168c53074e102c40e85df0bb20c04274847919a210dc311877f00320f6430f81811c5a2e8a205c19306c6006c36e8eff09da314c1d38ff905f217f46c58e6f081612b400b86230efe3fb45d181770c3d19f631e86dd0e961d8433e8b108a833fe47378d9d002e00b420085408e971d2c31e86dd167a068436e8a0d0b3a2b2c16c82e91a5d1d2e36e8b388cfb006c2fc8fef0a320d8c2c88dc70c920e9c29f853d1e4e062c1fa8f810cfa080c3a5856e8ec3006c2fc87610a32362c17c85f90dba0d8c42386230c3e12ec2b9828b0ec70c7c1aa476186c60be46e48fef0a321644324853f0a7a0fd47c0867d04060e243b0463d80361b741b18d050c7a064c77f8763085a20742ef830109d211e421b801917463a2626c81448c7b18f4682cd05003520761ad881d06ad2ef616c85bc8ec70d8c0c98ff90dba3bfc00d82f91b161d8c73784ad0efe005c5de8179028939a600b80291fd938b67a185409b5b19341b182f9071a2c8c5c58cab0f5236b42668c7299a33fe46684d058c2e371a1d3c59106c634141fe8f27074d0f1e31183c68eff0d8c21681ab1f52025406580cd1b623a243bf8e569bab16742f986328ea31d9c3a88d6c9b3f0e046ea466789da2efa00dc66700361b7458c4393872636c26bac4a50bc133c623c84368ec70d6c1ab82c10ec5199e33381930d1a199c00d86dd1dfe13b458b8bbf1635334678b884709d130f61028f32977b0d8c5de4c2f83c20e725fac60110b12ef67378017174706a40d680fb016d1ce60ab8738968f0dec7344763977a09b43a0c017005a1002333c01b0c7b1b74588440b9ff2367429f422b8bca33c2010c4f51dfd006e00d80210d1a0d8c623822a874f0d8c7fc85910a7a14fc1fa8d9f1f01029e1fa854280430d8c00d8dc70c9e164479381930c9200841fa80a70457371c00d864f0dba2cec7168a33130e2904513848905b617bc71c40a796463c6c0ab83488043064c2c8801b0042064c3248591014e14f42a2851d0455029e0c9864903160d8c6e385910b061524115867d005a0bfc101838f0c7a31d461a80a7082e3d3200dcffb081636ac1b18ff90b22371c36e83a7094a3f2427484950862132c735801b0a860eb478c81aa899716440568ba2874f1b7459d859106c6102c7fc86491cd6150c6e38ffb07ea006c1d681ab089614fc2c18dc70c92006c1d583ad074e0dfc1be836b0c0a164479383631ff21b744028f811db23cf4418841706b60a2c6ba84cb1392284c16b8bf48817064c36e8b3b0b223fec0c986490ec6102c04b853d07ea30bc796853f06c619f43a0837d1b8e0e9c1b581930dba199c3b0c6050ae615bc20b85b28ccf1d845a3866718792d1e55289c91f3a2d1a61ecf23167119262c88019015a0ff463a440b88161d8c61e81930dba160c52c81930dba2cec3b18363012e0fd47828605031e192436e8cd09ea70b5c6574cd183263344716c6130e9e37147164d5b9392284c16b8d5a9c5b2a7417a8ff5060509e616b827899a3177c25e83368997181428084cb090215da61ec59106c6150c33ecddd04560bfc1aa414d8be60532205c36b0dba102c52e8a5f17762982205cc3d1b8e3fec1d583ad074e0dec1a8836b08160fd404b85830c0a1d8c0c786490a76064c36e88051f0207e47f482370b2238b42258d7f0cfa2ce466889c7043a2842668c6130e9a1b6c7a98c0d85ea17bc18a467d99aa33446068bc5006619f2716c455033e206c7bc440b847a102a61ecc3d0ec7063c0c58193012e147428d8d8f0ec63e0261ecffb06f60df40c58193012e16442a1822b0e82007c0168c75014e03847168583082e30f2716c5911da638b42284ffb8ca6371a7fcc5dd0a3a39ba7faca0d043a270a00dc36306ae0d6400d82ff1cf53fb60a28fc69fbf171431a4fdd85aa) (q (ReplayFast.packedGroup 6 0x281425b835518de0fcc1098f809047135c384872599de1c9453f47678d9610b438489e30e3b28d45148d6d0eaa19947b38a428e130d8c4fe45e985b235ac284839c8a5b1c2c36a830b060604ac2e3852d096d10b631c85e7060a006c1b1842d09ae12741358a6914362d6c79082230dee17a40c58f1b15563cb4304822d139e3db413680df0a021c7425b83eb1fc22bec03a87090a062f2238eca1b0446179c1b18dc9025604f41858e7b0dae3cd437d8d1c8bd3179c24e86f716be2d6c2888a1b044632ec1ab8a9715560dac2f4860505ea2d5c3b38ca08def0e043008a990d6110b631c85e7060a16fc1b18dc9104610b424e8609152e064c5348a1b16b620d41118a11025612dc1f58f4f0e3a35c437b8f1316422d5c6378db294232f4c18547678eca1d9c7948748885b208c3178639060a10b40c98a6914362b647908e8d044607847e7442d8c72127426b862f0bce0c141b1835706b620747e38a9706d6098c216812b0c0a3bcc5ab8a6916b616946d649c9871a180c4254823904618e418289c909ae0d2450849c9803608b431c83050682135c24e8fc7096e064c7f08afb139e231c4e480751789208e31c830502720d244118a118c72179c1828363093a182454b884b03260e345af48238c720c141b18823139227f6779819309ea276627b881c939339745344823860a18e409c8349003608b42f3836310460d5c737835b06d6084c24e8c7314462b8455c8a791a6a2762411c19b0326326456c81e1118d1f6e1b18b23093a130c54d47d7953a1414565426b86c6372413546cb8e322cf438c8b4b0a22284c3658639032632ec55285ef1a522722365c719167a1c641b1819306b6098c5698a131696298411186ca8c730c1400d863916810dfe5578b611de213b46ea426b83260d6c6ce8e6f05160d8c0c9835b042600b41ab837f1dfe129427984e904d636ac21b47978fae1f6c1b18dab01c20df47718796904316742c5434d83261c641b185df05f20c0477884e91caa13cc27b839301ae032c1a68447086e00645d180b702f206aa31cc3050e3218e44108aa31976064c59d482196922d3459d851106c6064c410835706b2177c1318ef109da1e5a410c1931042208c1bf837d163236ac7e480e08f2f16746ea8dd30b1518e61828b3b060a1c645a68a5f15a22d2428888211422208c1b181931632336455182f90b7e27f41ab835b1cde1e5c1b5838b04c60a2c1098c491e7610bc27487830bae13b46c3847d0c7215dc2d28b4499b3088c66c82f50be63a2436885cb09da126477847198e32006c0108b348d971b2c6b44d5b8b320e5450c89ed0a2217bc72686110e9e1d5457787310cca086c6e385bb0b7a03dc17042258bba0892607c6f30ce914e637d85388e3300846ad8a0d14b21c646074a2b9456184a18dc2a50635356e0108305167519862f786609a3b1b3c5ab4aef8c1a28ae6bb8f7a918739d407042c18326127c16084e918de1ea239dcf950e75212e17c8e7f0ebd16be16d85af1ef5211e393871f0de21cf41cc88c30b7916fe1b180291efd02b605681ae888f064c1b184310f2e3cf21a6c1f518fd0c1600d8aef060a135459f430595de006c18284d516690c1600d85e30b7e194457784d90bf634741a683630326395477f84a5152e3eec27684f309ee13a4179830118a6109c4238dab088e135407081ad06fa04ac1ac826314560c1442586d6945728ac5384aef8b7e34746ad8dfb1e2e2bbc26a8b3895df13546c4873f0b3a300c5774d89941a362454e4f179ab6135452c4dfb869a356c78b467d844619f26adc5bf09b217ec68e8651069a178c1b181931caa3bfc2528fbb09da13cc27b84e9152e314c21382f30602211c6d5844701c213540d6837d02560d641318d5b1bf60c1436b86c90e2a3b8450789c5044609e26fdca5d13c2289c6fd89869ab7298418286d70d92356a794c4991bb539761108e5c9b13088c6c4470980ea1c247cc4dfb8be6087c6684d0f9f221d6a515ca6d145616346e98dd4908f10dc00c84d5108d33462ce86331bf63dea33ecd0f13d118e66e38dd30c7116fe33e801b19a216fc26b8b348b7f19f400d834d19a22b545aa8a15118a2d442ce82d903c20e7437686650b7e122457b467d99a23ca426c8f2f19a2135452c867d0e321ba2797ccd109aa2b2a78bc4d516793b6638f852d87d614b2744cb6b1b6f36dc6654db186c606a47af80db039636c26d6cdad1b8f14442c54dad8e661c5436a87691fbe0c12682c2211e351b2e3658f7a99a3178c1b1819319a217ec77f84a509e613a454b8437060200645d184d51d1133460c9834d0bc60d8c2fd8e551dfe129427b84ed09d2314c2188a9705f23cf405683930f2e3cfc0d54a979ed239ba365c6cb0e4d1ea62188f3c8f2f04dc05681ac869b006c1b1834d1b3e0e040c987a90b32135452c8b3515de12242dd873d141a1c6638f82231ef62ce2377c21f10e5142e63783f31e790d3600d85e31b5a3344285834d0dde1c6426d8b348e331c643cb89ed14323c6c11089768f2f088c16c8a9709121e5c2e04a9789b62bba38cc4d715951bbe26d8a58869b19342f18eed0bee0d8c0c98d050582177c1a684e91de20d6404d844709da13ec1c781ab18a6079c070450b99a2178c6d6801b1db23c5c6e38f2f142a0b6457b88c5091207841ce86ed0dde) (ReplayFast.packedGroup 6 0x15e42fc85728e1307340d44179835605e40d646f7894e0fa2333cdb71895190e11c8da28c7302940d54637895a1392308c48915c916fe1be8e868a173bc43c184ab086d0e462ef8c6f03260e42277c0070f750e4e1318392885b064c2744393884e163a1c8c5df1f161ea4274438f8a2216221bfc223069b305c2e38538860b1c7c60242ff843e16ba160c3630722062c1ab426b871e318c1aa401b85fe006c1608b51167e006c18282ff05822d84536879704d620d2160c34d05f20bcc2ef82c105fe006c1c9842d163a298c553882b104e31bc2f7837e885b0be417985df06c6064c77f8f8b004213a42798a17025604f421685eb1c1e1f443d48a50885b29c45dc8ab087270b0417f801b0e322cd45a186671dfd0dfe1c98f3c869b0d3417f830500360dfc1358b1d142a298c24e84d718de231411689cb0b0a021c57b821d00ea2f2a1bfc34d05fe006c1358b34869b0b0417f801b06fe10b417c834d154e2b542828b54885b0dfc16082ff00360d8c6e4842d0bce20d424e8b1d15aa2d544138c6f0bd614143088aa70e9e1d343988d711e261c245a7442d85fe006c2df8b3486ff0b0417f801b00420dfa1c9c3f31c350dfe56a8a150c862bda160c01b05fe0c1453782c10726177c17982f916a60bfc00d830516c618e41b181931de20dfc27484f30eca381c50b439387260bfc182801b04d62d4a1c9c2ff060a006c1c9834d16a50e4e17f8305003618e441a8b528583006c17f83050c72179c420884306c60b04327862d093a135c37b87c70b2e142c25b42c180360bfc1828b5300360bfc18286390bce210442188350bb20b0459342ff89de0e4c21682f90c6e0bfc3cb8aa919de28623cbc2f905e6177c1b181931de213a423c8a170256383c0108ab68e3b10c401742ff87260c145ad8393060a214442a84ef085a0c0417f85df06c6064c77884e909e6285c09e802f08622cba31bc39314ce10b41c987d30faa13bc18082ff0bbe0d8c0c98ef109d213cc50b813d005e10c452944ef885a0be431c83930e322adc2778aa119c6283a277ca5d072710b417c85d905e6177c3cb83930c6e1c7427787be8f8f0be46e144ef8f8e1f2c3eb89ed0a2217ac726839509dd1f5e28889f08f97208c2f587da8f8f144432783810c8a16646ad82231bb6324c39f8c03150d1efe38e86370f2e10b417c87c7141913be2f586110e9e1cc477387550cca16745df8bbb195e16ec27784f10f7e0dbc44747c78446324c54e471d885a0be43cb86370e3a29ac5148d6d14861d54392c59d1dbd1c7631b83930f2e10b417c83810d6216645218c0314523d246b644398872315a31bc797085a0c0417f82f30bbe0d8c0c98eff09d213cc38e8a17025604f4392819309d2109c77f84ed00420d8c51186371caa1f2c017843114151c961b185df1dfe13cc0c984e9142e04f4276802106020bfc5df8e550fba00bc2188a568e3b10b477f84ed00421e5c38e81930bbe13a421382f906c61f1c509872513d51f1e1118c93154a18de2f586370c211c9631b8d6c8e3b1e5c0108eff09da1c7231bc74f0e9a1cc46b886371dc11c765df8a608c6f37f431b43938f2e10b41a683930e3a0be417985df0e4a27b42f78a048e4b135c392471d93c60be438e43938e3210b41a6879705f21f5c59e434d87260d323cbc7c70f2e10b417c83051436088c78d8aaa8f8f0c145348797942218e421682f906020bfc17985df060a0d8c779819309d2008427684f709e6285c095813d0f2e3e2c51187c7005e10c45044a2384462f4c18347978a2228b453c879714a9284631c842d05e6177c1828393144628441118a1a94230c0c36b86fb1e9e0fac25b812b1421288e216863907260c14534439386c6135c7db82f906020bfc2ef8ef3032613a401084f71b620e4c09e80d7019600bc0fa8431016e06aa50bc4b7035a11143c34a0589a2317470749fd8c0a1784204c51f081120d677984f50bce0d8c24f8193152e18243b347c183260d5a2dfc5bf0ecd1b2e1f984b684670164119462f8a2234a2216c7c106c61b2c2f3862f093a1bdc135842d106a28643698b5c906b1f04317826b085a144472e85398a7214aa411ca1d155a17bc3ed47c18c5e09ac21689e3106a299a365c62f04d62ce4216862f0d96208c2f5826b0f812766154888f81ee1b3241ac989043e28aa411c26b14ce14444f185eb1a5226223edc22315dd18be21683631b9218bc30488230bce135c24e8a97032627643ed85eb13fa28644fb888f0c221d3c3a68759140a1cc46b886f118de3c4c6dc8835142d27f62f58b810a1a088c24e8c810c2204ac3a78ed9096d1f6e1b18823093a18bc30485e7152e064c3ed842d13b22e042868a1d044636ec6bc49d986c6127430485e7152e064c26b8dc9146a299c44c81e10fb629ac2f58a4f0c2231bc3a7874d0eb21cc46b886f11e260e6c532883586d63cd47458e7b06a91f6e2f387da904718bc21686cb0b7e29642f58b390f83144472689c28b7f16fc1b18193094a3bfc1ab8e6f09d213dc2798389002e007c016843718923d32384cf351d163e02317c42d0e1218bc3e087670da627dc28289ec8f831c24317842d0ece28d42828a288ecf0d8c0c989d91dfd1c2621683631b921b2c2f3876709ae1274384882313ee27b450e87c1111e17bc17a8c7303c2383c5d9812b06d6))) (q (q (ReplayFast.packedGroup 6 0x116c1e6842a9e2f06dc154867e9e2702441568df09e1303c403d4d1d887e34726cbc4e11b2d3b8e1b480a5035d3b7e6b68ab09db720ac4274ed98cf2196c11f4ecb8692213a763cdd902d200342064ec599be340412b8be49d87217c0f088d49d47140427380e09d4304143a34e8d930225bc4d14bef883e106c5f74c85893a32125a7c591169d3a2e04a80971ab52d3e1fc8b4e89cf034c067809b012e139a744c0950132188c312829e9afb16546be4e878e02318a741c5911e4d295617c8a549cff026404b82f91b29356604c8097071a356273ec4b5080939ee04c80971ce539de04c809706c20d62739c35f06b134262c88d089cdf16747a94e6d8b2214f20a5c3f902962f1a731c5ff1d05395e05483610b2a0a7c1508269021639dc01748c391fa1d6c46a46bb86d2230a217c45908aa0fac2138f1c831b0da4058859503220634017842f0d763e9272ac3611caa09a47594e55805e065c7ea4e5187e610c4760442f8b2a0b8c5dc842f09c6392c22a4e458bce064c1c88d5b074a0d5a5d6c59307fe2eb2620c29f01fa02d25bfc51d044e2f1a591c5e50b263be41b083f9016240d45e4846f16fe31d462084a11646185c2c184950212042c30281ab053a38ae1a985e096ff0fe481a80b106c23bcc0c98e6303552df627a8e5096df2dbc5bf841f16f907fe0fd81ff0605386e2c28b789c0f016473e84049c03171c1814dfd832632ea461cbb9118537ee7228c62854f110407f846f0921090615382409bb703ac6e9ced118c5372e0e0823a9b93041c1504bbb81e22eea6e1c607066d36ee0e38e3c909307340e388488df70b2c37d4db78bce35f26d9c21f1ef536c61348d949b5b166439a4cf3802e39b266ec2210699333e2c9853e8edf1dbc66e4841908200ba5c8c48117212f2e30084ff0c8d28b60e98a2c8a9b333c2a68bca999f333c12c825719b5333e667825b19e5368e30d8e729b3b0b6c4ba4bd584aa2f52012c02d004a007c00b83631d6502de2f3862c808f011c05b4d8f890238aa6c4c5910a8917c62d085f11b4935de072807a9a6b06842d884810c8d263e4ea898f044625f2537c21d043e29ba192c0371a690946128824d064a08326b5c029027d357608a81889ab70d9c0d54c4d98a2107c6264d498c16161269ac25b00ed34c601980789a53032406e84909a3b11bc7004cf1884e138a615c01519e12e3e71f8f2d06892b866158ae1171d0b860fe827105c133c601584028d9b024415282710d9933be0828088857f14642bc853e8417082c15f824a974f3d7c0e481a886332e9c16d900e80c7018403183188b7f0d7c27284e908f20f642df8fd4995f147c20a85728c6717b42d2863287cf176c27284e907ce33c2604c59d060a3dea5ebc5bb1f3e14a24ecc1c508be3b2a388c45f038a2762361c33903d20ef216ec59d0bd6145c6e08d73068632bc3a78755038a0b4416e87310e263bec7d3854f08ca0194132c3d10d121c44214420184021b0c132471581ee117c36646fb8a221bec38a8bd70a551626604858899c701645074cd989ea3b0a650c54b1a7d3266133801a8d2b071c04b81090d2932360cf81988d07017c341479f8132025414b879e9903070c11d4c6388c60f442064c5d822206cc0c44c2b82ce05946154c578326177c1ab4c49832630ce1b18356985b10746ae4c0582c605845e04be18bba17541994bd79b8e085c131829897a7088429c47198a3201b40358718979f164c0a585428e5b00ec396400588ba001211fc161047d2d8e3278b62979302c47604baf8b2a2eba5e3c5911e112dce0738b729553164c5544bc581fe3a8a0b4c06102d11dbe2fc876e9777108401c807880030594002841f0abe053c00680011d8d2ee617282e301c12ece2ff85ab0c892e8e02b8400974310bc2714b91857a3d621c3c387070a03825b1c35f1f812d860528bce969f025404d8456969b025c04d84e896973c7c7508450965f0564199484190562102593c5df109d02de07c80b69647146c1fb853c83ef07dc0d74ae182ce05845d04ad58bba17541984ab98d4219aa2b4c5690bc12abe27184e91d8a074c07048c59e7a2312555cf8f02723eda462c4a3118a00ba554c51d044e14fa090c12103592a9e0658bc6954b064409881ac953700bc0c78fd4952f323433145418c12150253fcebf0e7129e60e5881c94cb30b45db8c331721298e1fb84a1096d29863028be094ab025c04c835a946b18940d7405b826e016a507c09b141d28b60ec8356945320ac5114637832218da511c4a51f69139e72b84e6942f016429e4a15807e2dea509c1cf02460572508c0291db5283e1ec802e8f97055c3e5884f14130b141264a0588fa106218bc5f3062d27b6256819113da27c667884e893db138c27284370322363a4e5c18d09c9231609a8363031e04a40d481711f8d223e00387a90f412146303882b0bc1210e01a80788f531ea45e28ff7199118c63188d44898312e42608208908318245f0482b85f620aa3aec0530eb920d626487dd897a17823d4c7dd0f5120ae17e802e904f001c3d04823858e0932384c7091ebd18c66a486311a611f7612d825517991f6e5f28d210faf096468047d18c1212a417e85e08f9718246e547c7816211523dfc6090bbe0cba3d4cced1fee2f5a0a2c05702891e5e0ad8f0a8ecb033406e81f48e33) (ReplayFast.packedGroup 6 0x17b475f401f911e00443e7833d18c2001c3d0801f062a202c7dc85ed0e9e1d546e287130606171c1798793102218742a785f50aa118762d2880c8beb001c3c9880b00d6152c7e5836b0e710c5600386071fde3374404401f8fe2223c00887cf067a318400387a10b060b6c3038c1700d601a417985c5152d00460038bef101e187406b80c700d6019c3d0801105de1532008c0070fc61f3c17a87a10fe2004400f82170462332c38c86d110161b6c2fa82390c860c54408836b0ec231a230ec61d111d314e2cd8f4a985b0da40588595054102e605c807897df3874447c8050fe21f3c5f78c61000e135c8048c2d111e1f8a616c06b00d20cb41b58fc2911f35b43ac86f119260e7410b82cb00d6019c4474bf389aa40025f7c0d7018e0bbc3f880d509b21dec7f58c5303ea13b47f98c7d20352cc62f78f4a8c7307ac31c461f80ae187a338c35f07023f4c7e7459f8b3e2fe46168d60844b17742ec85df0ae62cc4112459f8ce22fbc5f944878b3e121c2dd4ba58bca20c45f442038a3a080c29f4169812e2e92004cec7001205a2803c4e102a30be40a8458786c20d5222dc58708b53f1625184b69083150442049a98bc212ae25684ab005d25f64be82d913513bde74f80df1ded09c6307874f0e623d2c138858a9f0f01441184f7182fa3d5e25a81429573317455c807682a305441ae4f47832e12b4094477781321dda772c38106be0d524f4cfb91dca2fc233ec67d1322087c11089e8994335346508d0080ef00d4076816700ed3c9e04882a51be13bde085849496d331ec5b44e419a7a39046314ee98c9e0e0468c4edb8162165463a4ed388f610da5e5c1cb17953a3e0808dec9c2b0e6c70a8dc09ceb09347b982b9052d387630583409bc7034441586091bc63b6a62fc0e51f0d30de61b8c0518bd36fe2ee82c49b7b0ac41568cea9b5714642c14da589fa3d1a6cfc133027600ba1bbc1c506ed334e17e8cd2990b179c6424d8d86ce39d25eac25b17a935de0e681f493db00a44f64b6186ce2d8269ec463205d34c60858ed29a1b1174793456d8c0a15b2144c2891b7932be0bd8746975303946984aaf806635da54dc605195d29de23d8e1c94eb068c6864287840a0a1a039c41b00e529ce1b18a9a94db129455744478136111a4f6c01513d91d9e010876694cf0d7c6cf4a5d8a363bda1f0c3d707c212da529c35f1fa9291e02a8dbe9477399c26b8f188e4709cc39149e580a60f64222840286ef0ad41bb43a187423a3a4c6c4e11b190b0e1618ee8924f409469e4905827a04d4204486d90da0784493489d99463c023eac2cb090a17022f8cd7d003506360c68a67004224120c6c5f114ea06344828eff14cd1f4e1268f710a3a14fa159c2b3048506362768a770bd6063238ec3671ead063653b87d30faa063453685e50be229d45d48a730a32294c52e8a67120a164481c849d20063f1409a84bf09821c7459945f189aa29720c6c5f114e6149453b898d14ba127452384891b4a16645298a67120a135c637889d010e13545238075091218143e987d514ea161420589a10ada2fe44f28a3b1b0a06346d540a383ba028a10ac247042917c653b85f10912291a802c5951b6d3d2e7a5860ea00714645e34fff8bca18b265bc5951df131ee2ce85a116c92da65b3859b16d12f9e65b8c7b02ca2f9a7fcc59108620fd422b4ff78d6a19dc7294ff5866a05727f8c4f713950c162ce83051f5d1cee39d85ba876306941d881f09eef12d47bb4e7d80ae39f27f6c10703e93fa62f189629eff12d40a242c586620ccc1628f7e9fbf327c633816517993f7610688229e0f0dec17c8f069f9f0e041e0c3c110b114ae111871f1b8a38042954b33827a12d45994fcb800e31846b98810800311740004d8f8c82363a7d8cc190a4636bc7e543c18c9e0f041df8b910c893dde02b8c5508093b4607580331da238ba6e3c59d1b8d3d5e19c8f769c4717fc3234d178dfe19ac20680bd00f110a623284289a2b3e4422e90209a1f015402881ac9a1b03ec05ac04f0169339e0bd8ea0994b1c7c6e28fb10a55327668b8ce904ae2ffa5fecbfd193a339c2838ce497fb34345fe8257194a141c68a4bfd9782141c5fe4d0d9fe23442669ccbb1e5a0dec0918f73066d31de3078e2304bd310e1fd84b6983b343c181456d8a3e10542b64b2b965616f2145c28b1b8505460a883548f2f13fc3cb4c198056006409f4c11813611e47ab4bd799a630746088271183118ae311862b077d1f7663b8c4302c62f8a060c5e30bfa194480e8d0d06620efc06087dc8a1f143c5eb4fc78b3616ea16fc5930a8508d616f82349f830fac2138bc89f6b0db47ee4fa982623caa7cec02f09461b2a7cdc0ff01651f1e2ca87c6865f17742ea832e9ef3117c0e2867e9eb70b247ad4c8d823a323274ec0f31ef134661b383c299a7334c68c827519b5334e13b827319a503d607a8e9c87a711bc1e94f9588e212527c8c41f1e113e066fd807a9eff08341264f79855637c27b4c10302e602227b0c55b0b613d7e0848ed29e9f0f5c187412783723d82092c125024e15aa7a6cfe304d915ae2b3856b0bc115a62b285689e933f8c145835c9e870af407082ef09023e1279fc461056a37c2797c54708213ca615e85b082d305a42064f2788363a12790c0dd01921252192c0ef06493c76078868288b7)) (q (ReplayFast.packedGroup 6 0x13be2d585a901c10c5e1c18b62846b0aa47bc412f894e27f2008c011046a04bc00d88ff0da623aa008c4ef052604bc634874d1ae21d54332874f0e621c7c137823500220d7c1ca83170e42165463e89328e432ba42f5859d177e3dec6e38f230b7a16ec22f81fd06e203dc3ff831a89df0a4c0978c690eaa19943a787310e3e08d4008835f09de1c845748595016229cc57c47218bd616742688f7b0b760e3c0228b8689df2b8c2778af2868702ac20143178fc21f9454585bd1ae60d0c2dd82a901ee276211ac12f052631a4544874d1ae21d543328aff0b3a37540e8c5030b7504be1498cad16050046543801103a224746e087590de21d3436d8d710bde0db46258b6b0e423c8c70a839908da06340dc8c93181a1e4409741d1852624da008c75714962a1c2f7829303a208d43f987ef145e1e041b8836f157e1b4c6e087550cca1d3c38f859d177e2fec0088b30846b37043a68d7116d6312c236836d0db617bc3908f23031a324c18b8663181a337410d8807038608d20e8c19306c617bc6e0874f0e6207443c0836b07ca0d6421382631dc22afa3c0cdc10e9a35c47918abe83a31d346b8874f0e6237140c9836316d613b477887810f06177c13184270f82207477081d1025636d40c6475794962a1c55e836d15e21d5c57b4a4b950e0a4c5818ac318d21d3c3ac8dc50de2292c1bf8c931b6a280410b812b18222bb2543c90d05262a3c5428a871de613b41a18a8b8b3a2a2a670c3691d5d32b65258cdd136931f62ce855098d3183c6e085ef151d315e17c81d703a63d2419b4c1798460cda2aacea90aa92fbe2f38d7a96c7180c19c83c095cf34d43224931893a27f230ec5ff08121782149c61d09aa0a4c498893511fe337446b43918252310c01742938c3a13541c8861d0bce193c2f8839106ce18742f3864f0c5a0a4c2cb4abb89fa0382149c39106ce18742f3864f0c5a0a4c5738b631dd206bc142813915752b9e1c88367070207ac0f481e50c022fd435886710eee2aee5c5834485270e04149828d1dd206747394a45982e260a1c8c61d09aa006c1c88abd1582184c3a7871f157613bc55f4391948a2b9c1c8838d067a2fbc1c6833d15c90e465228ae70c3a0d8c2f38c571afa2fbc1c88ef30c7e1f025f7cafb069a184c5f782170eaa0fac61686650fab1f5481a4c61999636d410b812b1821315e0108a4515ce18745908a930c261d3c6e28b1f17de14441f58c538b921982573c36316022b9c54482f9071a1f0457b4ae785ea35b464985ef1c1e1d6410b812b0de230445734a45948a2924309874f0e3e28fc277818c982f088c4b84c119e5633846164bf3859630b2515ca2b03192fbe309874f0e3e3ebc57c45f586d217d25f4ce4f05312e9e5098ba6917f09dc4b841d183a222fa5eac1d309ea2f4e3d7819906022a62003c0071f891dde003877682d3001c0b449a9800e26a2255c007095519c600386709083001c4204ba5800e2e92523c007148d2ef60038d9e94a7001c5294bb9800e378a482c00712090f0600383c09667001c5994b9b800e3042204c007081127f600389fc9723001c6f44b8f800e338a5bbc0071e852bd60038f5a95c3001c7ce46bb800e1aea54bc0071ca92146003885094e7001c722482d800e20b2536c0071d4529060038e569453001c5f44a0f800e2e3a462c0071d65223e0038bb8870f001c1c345bf800e16fa415c0071721209e0038a729023001c536480f800e2312406c007141d202e0038a289013001c4154391800e0e42223c007088d20160038f3c9003001c7ea47f1800e342224bc007092d1f8e0038faa8f9f001c71f47bb800e3d623d2c0071e751e860038b768f27001c76e478f800e39223bdc0071b0d1d860038e4a81c3001c070402f800e00ba251c00709451ca639887288c3b24b43b0861c89df3ebc7bd83eb042e13ba3b0c5e30c9a17c457144eb994613aa3a1cb870b751c662b184d28df714ac39e46d18b2a364a34ac00701623cac81a8bc90d2a06b232fc4f51f09190e2ca8c6c8c3b2bc457a8a4119ba26b22fac59501620a7a2a8c6650df616f2277d035179230b40858c8282ab0c040aa8f4687cb0d8c62b842c8243177c21641198b0614fa06cc3631e21035e1c18118818f09a405880c707b60f9476040c7800e0d8c539802f06a20482035c0070f023bc413484aa80d3041c5cd4007800e1354402406787960fb2008c7150b75001e4138c6101ae001c0af84dc800f001c03487e31ada1d3c6e2801109de1dd43e74011800e03640638011092a20041fc90350f1d004600388090aa200441b280690fc635b43a7871f0bde161403382171af23c9428687431015019e008806b00ce3b142a683b7016d15460038595100101a6304806881af201426b877a80d30044035806905f20dec19b40d58a222f4a008c88f002238640358067104e035c06382ef0aa2004444787f100d20b6c1a480d5195a2fcc57040d58022035406381f48aa300443bd454f8b362ef219ec3630f490c562c98db680db17b4629401f8e3e3714700875a8023004400387f100da01ac03487a10f9e007c1108809062a181c28c857705b6166419e836b05f2370a19ecb2b0fe10c564478011067a318400387a10f9e007c2c180070442202410e87bb0b26085c3f8806b00d2019c5ea8ccf0cbe17742ea880b066e) (ReplayFast.packedGroup 6 0x37140318c61162e17bc306874f1b8a332c10b83cf1b6a04ac20343cf822617bc306874f1b8a1d643788c610c160d1c03184231b6a04ac1b483ce88472cfc06a89c48227018c2f7860d0e9e3714089818d1b6a332c567812b042e052c5644113934e17bc306874f1b8a2b740c680d58442332a031c06301aa228c43a89a10912229206ac11300c6035424388d311ce108c47d41138226121e06a801a8847184c3ac86f10eaa1afc16a8e21043a09840b38bec81ab108c06a80630c261d6437888632026234a211c0d50227018c48540d581aa018c08981dd132d044e08980d500c6184c3ac86f10faa2c8c4ca411381aa018c08981dd8c261d6437887d48227184c3aa86650e9e1c7c4cc85110a723ebc10b83eb0cc2265206ac06301aa2a0453e8b2314f503564c980d51449018e031811310ca17bc30687590de221f442f40638226149c03181dd0c160d1c17481f108460b6c0f08ca6884717bc306896f0e9d077603181130a4e182c1a38a870bde18343ac86f10faa07c42f2860b1d8632d42c1849d0c0a14642f08bad093a1e2c5d28d9914c5018e08988e90226149c48f81f10bde18343a686db0eaa199438987070c160d1c46a8d8b124a14645d6808711fa0bd4031878d123a121c03a8c0309122edc2e084250846077474e83cb0e2d1de628c8c848227044c3bc801b0bde18343ac86f10e9e371443b89a10912225463088b290ef17bc30687590de21d3c6e2887b18c221ca3bcc1130bde18343a78dc510ee1de44458775112522ae29d90348ef3044c45581130a4e17bc30687550e2621dc6c588af0a321de433288a9180616744588c85093a17fc28c8bad164600845d28831060210e453184151665044e0898a86915b3cac435cc2d00d217d23c3c0210ca63bb2089c1130bde18343ac86f10f0e1f5616d8c2e8f0f149c3c389851646006a3c3c5ef0c1a149c3a78dc5199636d410b812b0036101e531860b06d22f3c7db83ff095e0c5432986011062203a089c60b0a4e17bc30687550cca1c4c383874f1b8a1e1c6c58113147228c48018a2f042e300c244807518ee16642ce8423046e28f42038c3482271dd46da8ccb0256085c0a581130ca60c544f947878bde18343a78dc5130236d4665812b042e052c4ce45278c160d1c29381f10f0e22b443587d4915b182c1a388ad03e233745c687d4915b07c476187d58b0a32d23c3c5ef0c1a1d3c38f89230a22230a293c60b068e1e1c29380110b0a006c1b487d500ea2f940448e671f6632523eac60b0b0a1f5424684891a8d149e2f7860d0eb21bc4293887d9342142480945278bde18343a78dc50e3e22044398faf0a4e21f23eac5ef0c1a1d64378874f0e6237146308aef13151e1e2f7860d0e9e371438f860b068e1e1c3ea88ad0022161403a8be501123ecc0808ee2915b22b45fd88928fab17bc306874f0e3e37143c3873113462bbc3ea496f8c1613744688dc5199636d410b812b02962362474c5ef0c1a1d3c6e288d511fa1dd447448c1827a04d4416411382262b1a406d035101a1f1a007c5ef0c1a1d3c38f8f7b1f5e1cc43a686db1b8a003a3eac5ef0a2226747268a308f0f1e1c4d189f90eea28da3c3cf7b0e2325bc746821f13b519863ea8c2c89371c442dd43cf893a230458f87650f0e10b210dc4891f8d044e30089ed0ffe336427a815d17a5003e0228ee70a2217bc17a8db50436198403183cf0226126c00744ff89fe2aea513cea1083b10745f249eb944e2a7c1bf89ea95df2bbc28884d10727085c1f5839290c7218c485452799260fac2938c5287170e2c62b45678baa159a035cf9700d518e61b286388e470394391400181da00023f8c6cb0fe10ec63008da482ef05dc1d84b03821235da4f6c02b13d92afe1498b028d97146c55f44a189421b2a599c4b11665030619d80c09483017c6e847d3818a29022dfcb4d0b7d0ae615c87d2855b107c68a40f381e63c5a07ac1b901e908061568200952f39dc54b48c59fa623121c9c5f507262f22460c1af0352399c5098a65118121ae49181e110d5218e0f08862982334e469f841b1a8d303600c80af00ae31d25e9cca3100d2e1e6e08c7d0ea912ce2f0875309662e8a5b5c4150aed0e1e35884fd070d1f3e3e7835496c717fc4d44b318f5e178257cc64f0702388a57bc12b1e2908962e9822494e7176c539882c95e7243c649890095db0c047a347e386d2063c41381ad1b2a06a409480a5075a3f643f149d993b20a62574c3450ce102de2ca80b695c7074c5e949318bce24c231ac5eb0c692b0e1b48f92957f0fd47364a899ee62a222a0c02f105a150255ec4f51f592a3e65e84ed19e12a2e29a88409513093415c8298950f182c26e439f873e39c2539c135096d292e0ac833693b332e414e493790122e02101c5dd040524ce1ff882c8663012c7f085448407175419982030661207615c82508407080c50441f3819a03740f947d19b5e1f423c1c783067908be0168019045d201e24e84d28fff12947f847f39cba2622145c2f906f6006c14547ef85f20dec145ccbb1e5a308c14547e58bce127c2f047e18bce128c428438987120e2c07047c186c20a7a3c8c2991f0e0a722b3c5db0ace134a3c1cd0b17251e067c284810e691d5e17c837b184a32ea06bc33901ad1c8610b8e368d770e3419e45ab89021aea2d4c36b0679))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c65442158232055e2f2820b0a32055a101c2fb0429055e17c8a230fdd04660ab81190fc6006c08cc20b0c1604642c98365054216fc2ea8583199d0466305820b0232082c0ab860906be0be41bd8a551e5a32ec3b18c17032e0be46fb8609105a0cdc3c284c31e01055e305820b1272212c2c18a8706ce055c0f483c70405212e105860b0c570ce426e411986be0dec425862b0baa0462101c2030a7d16fe79682690b26334c1af8a5506f60be42f28a8912261efc0298c5a830b055c0c243c18706180c1e0420b841616fc00788b10fc7164c1b385e50fc523163278bee8fc736dc744874107ee0ffc3f1826905320e8446247e3900a128c01784b50fc51d0616f88c1179d16fe588820b1162003c305859316c20da47c98e890326316c3a0861f095616fa458c01b04151c1e5cb840a884b13d45fa420b841624e212cc1030541082e30987550e0e23b42c9800f06ca182c62d83ff1162082c1f5848d11b224ac24484250d52096c12c8ccc91db236448086130e9e37144768775121d21263278381078636444248792924b0e043008bf517aa1ac2491c6051451247610e8c92848b3dcc1228be89227305c7f147639ee61d8a485c59f0525239e473897c8f3f033c04c80c501a2034c7de8de10f3d23d63a988f491fb083c41680d104991efe41689a88f3f02543cf44cd8c061efc266833691f7026404a80c501a23e0a3cfcbd70a9a1e7a323c603066e130c32341a78c0212e40c08a35034e0d443234719946a069c1a886448c97176c30087190c95239e16d88e691eb082475648e98c9e0e145d948e785ae27ea394cfa70e52362a003cf0f000d238616b8f4a91ab34fc69c8a271821234e67987530a45133625484cd0642191a27dc4fb1395232e24488b2806f00dc7c842058b76121410248c383c224a2432cc4d17310f8e78f8f0107c628120a0c4b502811e1e465859d1199120e2418865173105060a087868aa7284c261855288af320c22b41f7894e2e72023c04703ed107e5f58d55083e354a458cc41053113ae25f84ea9023122457543e988720fa23ffc567025d10ce3ff8433102122be1dd8d5a915b2f9465a816518f1229e4a08943074e251239dcd630e762ffa451c57b0c1922760d0865d1a99222e20a82248aef1814204857690fb12fc44e4439887200ac21d48779986107c65f4483986e059c0b28c30825f2984097802e882f105c241445188a23c7c2cf487580561012001c48917f235546968c511912000c688486d8cba2f9a432cc05175510ce21980e08fab1f545e6486380b2100a418c6430b091f5667c841f19f91e2e246859e8f0f015c20242759992304c13a8cea828300ac00c81408ecf032c06d81ee85030a0461e473b883e359a389cd4717ca108469c46618b3a1cea282c9270a0a353c5f1460d97ca351c20f8d3e8a0b408c20d8bde866728241994447905a24da1c9c3ff027a3c5219fcb4f07f229ca003c14b169e0fe42c88a6318ea01440038b7f0166033407f843d1b4d081638f87311f5e0cfc1c74113893e044c1ec84e883bb3cd4204885082ab30b47d290350f8e081404c805907b2209a031c0b1032606aa007c00f02aa018c26b8aa082ab0e4c0ee800f00c60554488801b153a24441b480b11d063fe42238229044e2a940174447922230b416586a909122a120aac00f0c26018c1fc8155003604cc10b88fb122604ee57b8bec82672d3c0a58bc7026604ec4164155969e0fe43a78dc516fe111c0aa8bbd0256146c5e38217061623ea1c9c393001e018c26b89ea87270774007806309ae184c3a787310e3e244454f85110a720e4c7d7415582aa2f3a223c3f902722f2481a8a631e2a3d720eec00f00c6135c548400f801e07740c685ef0c1e1d3c6e28ccb042e0bd4707812b088e006c4a0814b1299111e00781dd031a006c4ae843186fe23d21bac0d511c107760ee800f00c6135c4a641dd801e17bc0ee860f0e9e1d646e286f106ea31840c64375801e018c26b8b1683bb003c03184d7159d05561148006801f111c031860d001e077426b85ef0c1e1d3c3988dc51206251c7418c931b6a085c09581550a0a251c25285910c023364418842708623e9c017894b07fa0dd2007c063001e111e00d80630cc2183422384d70bca17bc307874f0e6237143058903128e3a0c65b8db5094a194c095860119b20554418842708623e9c01787131295111e0ee860d00c6135c22385ef0c1e1d64378874f1b8a318452c46618cc2003c03146618c1a077403185ef0c1e1d64378874f1b8a318433084d714b5141628289508e2f026404a829e8db7206c5e6400f89ae240c00789488cc3183c3a787310e3e19820eec06309ae1b6c2f7860f0e9e37144fa81dd14651b6e03184d70db6247a389c519175d1b6e031860d09ae17bc307874f1b8a28cc17a8e0f199604ac10b88ac8cc3144426883931ef5111e252842d088e1d9a306c0630c1a135c49c460d8036183449c84d700c51836031866109ae182c3068b108cc3018c26b8a4d001e2c4a306c5930bca1e1a2a4c51916c5149e0658f4c890f182c2c1442390363aec150440784c627a21e7c5910a9236220eec775133d044e24f89f10aa5018e03181131506229c0ee899a82270f3c03181130bde18343ac86f111c221b480943cf8036018c0c681130bde18343ac86f10e9e) (q (ReplayFast.packedGroup 6 0x2c46ad8e8b0e62062c4478fa5185a098c10b8ee10aea0632160c471183502b609e80ac84d7193c1b38381058209ac42c85ab0c89051608e814482fb0a7c0be81e9150d0e8e1ba8a4682fb0a7c18d83c70162356c2ca860b0a4a05f41a88fa50746386c1d0417d853e0c6c1e380b11ab6182c2928193016216547958d5b023a05f41edcc55028a31d20becf2b016209bc1ca858502be05f465a8d33184205ec0db831300662f9209bc13701590f1e00d829e8637000c10b834d06350dd60168bd08637000c10b8a2a8603284c0ae830118650b861168002853f003c170829f078e179c18d85951b260dd42f7891a86eb0a7c18d8595078e179c6c982e106ea0f6c28884d107d6183c3a78dc50b921d2417a891a87b70a7c18d8595078e179c6c982e112110c6e1e385e705c2108c1af83db0635108e1e385e705c224241af83db924a299a1e3c3751206144448885ef1c9a236a1bac2e1053e0f1c2ca83750bce364c4b44375831a33744e2431b86fe23e2170cdc106360b841b28755053e165463e431b922e06346e0874f1b8a0dd2170cdc10e9a35c43aa86650e9e1cc438f85eb072a09c41ed85111ef616745df83a71e4620842dd80f7038a07f422f82e106362fec3da43db84e237043a78dc5031a27bc06a897a84e337043a7871f0da606342888f7b0bd6167413843c7886206321c8c4b700aa37ac09f4385804e10ca0fbc5e303ed09e61b486948407148410140d789420e42063c6011579011604c80c68007011417d82790006006c172860b01ad004e40e83368007011432782790706046417d871d0f023e1439a83671a3236340f28777000623a43c980e1052e165c4628f8c8007011408c82fb04f20e0c3278d8d1f0a1cd468c81e50eee1e04249871d0c1615f400980e1058e0e1414b81a31cce153414984c300050e162cb88c5078d004e009879e84f301141c080450c160bec13c864f034e0b941718e7b070a13fc7114385808a182c17d82790c9e069c17183850c0234d21c2c6b1008909e608c804505f60f6c13c8119008a0bec327860b0b2e35ec2e885cd0b9e108c1c2864109c6328c23d84370b6200b479c85850ae5108e32785971af6173477542798232011417d827907b7165c4628b10877f180461f4279808a193c5be420b8f023e1439a860307060d943278e7f1e5a0be465d838b062e099c3d7888f109234d415086270ad2197c4894045808a04641058b2919ba27020e8c59d03a220ea105c2fb1b821d3c38f8045041609bc1ca8119077e0f6c13c82211ef614bc65283eb02563c5458f43db9b821d346b88b25107613b47798b1c877f082c6e0874f0e3e01141378395077e046458943bf84f208847bd8b1685f70a7c08c893c84f337043a68d710eaa19942f589bd0f4e1e8c79183a7177e167424d404594ae09e46e0874f0eaa1c7c3988665031a3ebc7bd80450b3a300c3a1838e84f30464528420b84f2082c17d837f19ba25fa17dca57041709e410585eb05f60efc36989731c9a14346fb429f853e23621dfc20b1b821d5435f874f0e3e17ac13c830d13be261410f8f990d9e35e4289851505ae3d4c2d18e2504c238e412184210072316435a42fb84f2293436989730da60efa13cc11904f22ca2164c5c50e7a37147814279841604646e0874f0d8e281c52889bb043a3cb413182788417046410583db05f60b221edc11904160f6c505837f14ad0f6e08c820b07b61b4c38343db8232082c66e89de841726ec1ed8dc10e9e37141058a0687b729c4558891d14410efe66e89e085f725cc3698984859325fc4eb837f13210a7e66e8900841729443ba8a94834f0d9c68c8f89077d061616483c28233082c08c821b05f6061428c8bad05be0fdc47d88090ef1061610d851905f60b7c2c98ccf0416181c08c85e505f20d8475384b30846014c14f82a104ce0b2c03482ef01920f6c6238a23071a0be411586071ade28d438c81850aba13320c2c1a703090f6e30382f91d4e014c0d783da85f7086c17d820b0a3237da3f0c36313911d8e1b18b8a85f7086c10585190bca184c3a78dc5162229344db8a2305e63c0c501421b84360464105860b0ec61f841b487e315561d041ff86030bca160c667882d09ae0bea3f1c7e10b26182c62d821b0fc2164c3b18119041617941b4860305f20e345c587531d4e32645d180ab15ce0a840348a348fc3006c10d478582b20b123b1c60b0232086c3298ac30035016e055805a848b0914544421b8c261d54332892b1282086c49f42fb82b20d2417d467182be3f822dfc5db118212da1e3c65f16210bee2ed8dbe842b3cb465d8f7305f5055e1ff83f7088d04661058119042a055c30583c705ca035e3c080d70c0632ec0c58a0f0ce108560ab82150fc60f1e00d815682a30d9c1d183b5035e04d40a8421582320b2c58b83a71635055e08c820b042a14640ab859306ca0b9416f8ed5053e02641e385bf0e6a3e145bb82f914590f1e2c98365053e026428c82df175a0f1a0abc157042916fe08c82cb07b725341d38950842b0464105821502320b2c30588a6865b0ce478342fb98460cb210ac64f0706180c39a82bd1a69046610585e50232146410a836707b6164c15082df01561f8c17d43db8036085610581190a32179410a859306ca0a6415082df1efa014c17d83c787ee09a43f042fb8802) (ReplayFast.packedGroup 6 0x65c35888ee851f16442fe85e30d3a14642cb8d7483d3178c0f389390b220a3a0f3c90303ce07a217bc2db11b5079e0f3894b04a6236c0a9c21d05aa0b9439e873f0e8a1b1c6e286bd0de209fc781830b04c2388417b816702a50b962a7894c83cf079c129c35f123d079e0f381e986c223ba0f3c8db1206087417c82d504de240c1ca8629128e288c28c8949045a33744a784d903e221a4496807503c22ec400e8c96839b32743da854c828b17942c98ef88263202419a40638bca35f40988f2b06d23abc08e813700c617d47d28229044e3bdc4064063828a04c479583691d5e047404b85e500c609541fa819197920d4c7e6406382623cac1b48eaf023a025c0318649105a0f6c16f406386d204c4031414582623cac1b48eaf023a025c2f285d70bb217545d781450fe218544fe8582828b04c479583691d5e047404b82550d9618542ea8baf0bb2175c09b85e50ca618742c14131826e02c41b48593032240d43d183f5026206b4435818f04a904c60a28593032240d41fa87a3026207a20c8c191039a051474180b106d21ac4098818f0359073609b81451d06064443580b106d214ec12a8aa51db506460a281e70162164c1fa8456828b04dc05883690bca3a0c3b282e5028a397c129843d039a132c1888aa90d6212ac0c8863709f606b431f8fed03ea047c2938fa4862340d409b853b10d5073609b8e83160618dc0e642538162164c016802b00320fd44068ab508ad051609b85e5028a194c2f84145826e1d9417282530d960512172c7c702120c420a2ce8303d204dc3b281450879094e09b8c1b115621aa0f4c137039b09544354145826e02c41b485e5032212b431b81ad1606073408f85fb206a3fb42f08535185904de0a281370a762f2481a846f1836164c63681370c7608a411381450a7614cc2f28bc906d23abc81a846f0b0607a47d28353025d07a61728494826f18ec1b485930bea30b42f781e91e563abc08e8253026e20b42a183db87ea09a401742539e560da4757811d0162164c0c983da83d3164c2f28ea4828b18ec1b4859315521b2c35881e904a600542f785451ffe209c1d681448c77026c06280d30621094e36583690d62094c795811d1d5d094e36582291552164c1294311892a1f1a129c5e5074a209a0f4c1e90d8505e64b2801b04a621340bc8b2d168a2d5c8028ef3093e0fcc1fd880f0326194c31d8f6a82f32cb45a2903501620d8c1298b5703263bcc7578179160502963118369014a3724771425392ca075e445887503ae099c1b2887706b1075e4458875160e229c06e818b1fc6176479084890b623a4c43a888b031639cc43882531fc6177c5598b691a26355c1888c8b03ae3bc45ab48a7911621d44268b571892064c2ef86391de213cc070488b90e22acc1b5838116ce17cc5b28c7b1e461da43328c03160d21de0c98b5690eb006c4b2487192ca37f45ab44298066039421444af879a10a62148c0f014104a62ed85dd0251101625784049097005c6b5484981223a522a5ce85082234ec2a58cf6904320844c740a78c92029a410c82114de3a044f3482193aa29bc50f481d800626fa3f9c027111604ba2a0c5e50a81029e2c8882d014e209a3f7c217079d1f8e179858685eb0bd41b68e2c8f6b1d2479445a18b422c1a3b7c21700051bbe17c85868593238416486dc8abb0b6c6a8431d8ede0a4a163c6ef13460b5c4fc42558452089c017425190ee2f02009c5d50bba004c56a4225858e09442b4855d063a0892120c0650126118c6f841fb83f63fdc12a82408847108c7468a37043a27e22bcc579199d1e9e1a68a2a88632954218452f8a5e29123d1c095013611523cfcf9f1b651e1624e83f707fe2e92074c0e91e4d1d2606f8e308c4f06bc31381ac8e873fb406d8e168e3b29e47f14719802a21d2388c76518351c1e2bd8cb48657005417e832a8437086c37bc3f91b111a16240868488d333e42348cfe8ddf0b6c16c89788d9f09a41014479894e1bdc26984790a011b0e3658fa90d611ad67b98a0906a91ac6554802f04521fc234ac60910121e14017465f8b2608a41ff8c5a8947176c5d684a28c4f071c7f644d18c1213422e8c5e30ba117be1fc87408ba319346be45cf85fa2f62281cb370a063002099c1330231172624f85e71b52349a2d5c059005d168e49985be8a6314c42df459787ea0ff440445898b020214762457d8afa336a2bac361188d15ce174858519b508561bd82150c0e1d5a297c221043e2772289c3051f82162227cc513043e13e2289c9750442278227fc7f31cba087c4f1445788ae123227cc223130d10ce21984f8864f12f419344f990e2088444444d185fa2cba259c15b039a2c9c78540c185f20dec1af80c089373064250443b9f9a10ea238c13d0c3e12da21bcc6f101d04de1b381e9026d10ce11186ee88630be40ee44238a4a1c4214ec099012a0a721e3c26900490a0614086c2840b1674102414581620da4795814503550c6e056800e82fb127c27c8ba0815b184c3a780ad08460fac38f8faf053e0c6c0be85e7078e1b442ca8ab71d4a30b410b8f5088470a7c056831b078e2f2481a846f183502b618d829f02fa0f1c309874f0e3e0d9c7458f2b015a04ac09a842307d60fcc7d7802f031a15d410b82690be9108e14f831b078e184c3a79035179211bc2138f2b0256))) (q (q (ReplayFast.packedGroup 6 0x33e2117c66b0cee19a40858ced020a2f3402f80ff182600cc0468109193e038c11780f319ea027c139826b86a233aa117c46b08ce33e46cb8cfa82eb00cc3eb853b02ea08bc129c26f013d08e60468bcd00be1a0433b8ced043f394c664414d8212327c0a681f78372079e0da8cff0986319a0a6c14d19f211ac0858ced055616640828bcd00be03fc6098033011a042464f80e301922e14340866d0cee079c520807702be3f7c0368c3b02b23dfa0f3c105179a03fc6098109193e042c67680c50fae1ea429d805902ea00ac2bb857e82eb39f43b98c3a829b042c67682ab020a2f3407f8c13006602340848c9f01c603340628b7507ae05d425f84c7097633fc6338fdf08da06e452081490f52043410485aa81b32f3467e87d50842360467b406d993e2f347ef81671c6630ea02dc511016210bc2428512808b01b4022826f003501160a681e71676011403680d900b604dc11c8b3483cf036402d8595008a01b40f386d11d9a174c2e6826a83cf01b40c984e700da036402d804506ce3abc31c8efd03ce0b8c1338fa483cf2e6c3c787c6829b036402286510bc617c403640d9808a280c0f38a9100da0d9c0a686511f262c4c58b80d9136d079e060814d96322c440368dfd015a2a445898119042e324c526404580da01140a68b191622079c0fb874d1ae21aec19e8b1b06d62c5c2f58f2283ef184c58c41e7829a01140078b18829b011402d806d06d207dc0f38b3b15a205345518a5f03262dc41298b4883cf011402d81f7043e07dc0f38a3319ba267a0f3c06d185a0b2c0f34147869a051c0f342539d5e04ac78d81db1b6a085c6e28c2d0dd2313a0a6c04500b607dc1298ad1029a297a129c04500b607dc2ca806d06d239fc3d38217185a094c1478193067a3abc7e487a0851f01b41b48b3d170e2ce2129c06d0d7608e652c8cdd1385087e10b87a683ef01b40318acd168207dc0368063166a0da40c986bb067a3abc5a1836b03b638520fbc06d00c6003c5a041e78d52054e2848e1e829b2c6459d806d06d2064c5b8833d1d5e04ac1b581db07361ba46e2830b0442271a022c04500b7006c036404582a6178c036836900b6018c2e884e703262dc40a68eaf0bfa0be4435835b06ea1ae46878045148d0536031836903263abc435871d06ea343c402405b80da0da44db805b0c9a3e4c58b8b130a222b1416d88470eb6293206ccd051499016e4db806d1636016c589859303ce2a4406c869d162a08e40a6836b07ca2c5c213872881b301b410f80d907ba07da10fc06d043e03662008ba30156036210fc5df07b210b20f3c05b162601b427385e30bfa0da40c982f906b627b41f382690f7e08a430f82de80b726dc0368369043e13b40c9806b1a1e187c6f9805b00da18dc1b4819303ce31fa10fcb1b149a088410f8cd1162d087e11085c30b8a30720f4c0ab0541079e3b2850a82a701b45888a0d1596018c2e88369166a2cf40a9836b06da2a7417c83551672098c6e387330e1629645fd89c282a72cf40368b1100c62cd41b480b10b2a2ce42178c7d090a1bb46048399028f085c5f9406d80da054c0f4895080db01b40a38949053e253c49c894d03ce247c32188ef11b61e7c36e41e782a6254403689111896079c47783611272054c4a8806d1222312c0f388ef0b2a051c4a4894d0aa21da20f3c76b0de2054c4a8806d12223ed446d414783ce24e42c885e5028e258c4a7414782a625440a381e98b3a25320a3c9390b22054c4a8806d122207a44a3894d043e240c6498dc1042e1d3c2a187310bb614640a3894a843f251c49c815312a201b4488821f06d617cc1fa83fd152e23bc47088da843f01b4488815312a217cc0f48f23129907a603687511221079e03681e7123e236c03689111206054c4a8836d127216442ae8319051d054e48188db00da24440a989491a0a25320a9c9390bca16440f4862d04a617944a389390b2201b40f4862d043e253c2fb8152851f085c15f894a843f0e5400741e980da193c32681e7801e253a0a9c62509ea0d2a0a3ca8f0c6501b60a3894f02a601b410f88da80db051c4a78153129617b430787550cca1d3c0f481e71272240c03688ef0a56252474182e50782247a036c1471206253c036894919ba236a036c147129e054c4a589390bca1b4448f82f700d9054e0a3894f11b60a3c0a98948851f251c2f2851905f2288a0f4c1470c5607a210fc95112960b744a641e9923e0bdc0a3894f03ce251c49c88db03d225242f285911d060a3c3168653043e0b241fa82fe8593051c481860312723a0c2c885e5129e079c4a38543062223bc164859905f2311c5988c38862317941138baf05f2152210fc21f129d01b6036894c85ff0ff4405428f8a32087e4a6806d129507a60a3894f02a73374481414783ce24e42f181471292236c0f4901d123e0b6c0a9864d0c5a165427c821e82a707a480e814712a2236c48f81531291087e11682e919b507a60a3894911b6178c0f3893903d2186419d862d1206247c2ca894d17f60b6c47782ff108e16744a841e983d2030446d88ef05ae051c4a4821f05d208b466a41e9828e252446d85e303ce24e42ca86430c5a247c326895102a725342ce85af0442240a0a3c8db0bc6251c0f389390b2218b43268951028e247c74181e90d960a3c4a5831906d6240c17c835702a6) (ReplayFast.packedGroup 6 0x7540e78c91098e11a467c808f19ea036c02780950016084401783c901b210343808df1055233b4141826c81b31f547d1844b1a51002e67c808f19d636f40c38f130d0e003400587010d8a2db4206826f0faa1d747d140d782be0be403640c98a0e33f2062cc91037e3f5a004c0e919fa002467f845f01b2038c0648c13011a03cc64f8101020e2f34676805f0066094c67c80fb098e319c07f8d5d1922031406b809f19ea08d433a40ff8066017c04686a30d4a19b433d80c3155e0b3404f40d7869e035a07dc00904a633e467f81c301eb131c63340f381d233f40048108819303a467e800919fe03ec0f340c581ae17742ec85df16ea09cc062400981d233f40048cf7019203cc5e68bbb0cd21bf468680f481930324079c0f5001233dc07c80f318250326261800919ee03a467e8bcd097e33e468686ff0cee00e41e582ad019a03240658fdf0f260b74609400981d233f4004845d01eb12fc67c40c59c5633aa004c0d701d233f406284bf098633e463380f500122f34002855f05360d3c648400981ea33e406c80e3019a032c081810119da327c0da800905561b0468140f582be3f840af80d7179a058c61d811f1efd031667a80c5019a032c07a8c9f0f7633b415480ff182604045e6803300be023406b80d901c612fc2618cf918ce070400486890d06058c38287a91876318c103811f171e33ea07accf501b2038c0db80f5179a040c67682a9097e130c67c8c670ce2002207ac0e901ea33f207fc0e919fa03e407d8bcd193e03d625f82bf19f1035e143829f19f20b0c60980d701fe33dc079c0e919fa040c67680f500ca03a467e845d01e633d4164868e81e7040464f810319da0234079867502190b260748cfd08ba019406c82c91922138416f42c9807e040464f810319da1cbc1548d8f19e903fe06b810319da03a467e829f19f216e468180ff1a01035e1618c1301d233f414f8cf9050e036406680cb018a2dd45e682c9193e1eec680803705a633dc06b82df9c8233ea169cc9f01d233f406c80e305a62abc16e82d585aa19e216ec0c5019a032c3dd8ced05ae2c1216ac7011a190b4e0198e9a847b19dc050403799da332401b8e271ca5035e1ec80590a7634ac73e8293080a100c11e84c30982035a164cbcd01d20afc67e42c381d233f4143829f19f203e45e680fb193e0afe261800118cd0a7e25f8287819a2dd41298cf91a02131425d855484a733fc06480cb019a03a467e8507193e1e4c609810719da094c137827704e6332467582c301e9094e06480cb019a03a467e8507193e1e4c6098101179a041c676845f01b22c1433c87010cda07dc01b8d0d082233dc2a3853b0afd087e7bf8cf6806f2f343d48037199107de3eb8aae82eb3d3c093cced01eb16e468140d99a0203d40748cfd019a049c2ad84bf01b233fc08081e6824f03a467e812719fe05d4676810703cf141c64f41759a0603a42dc8cfc829b16e46764127897e03d60748cfd01c61f5467c810301f20404032845d083633b46098c9f19ee3404046810d0cea19dc07f8d0305561a0407a81e6821b394c3b98cc9187605ec02540ff81d233f422e806501f2304c0748cfd011a040464f810319da03fc6648e530cea03cc67a8d8f0213141c67f40ff809614ec2c284db1c0d03a60718b75021603fc084810519da304c64f8bcd011a00cc02f814d01d20c9403c8c5f199207dc3eb810d19f23e8c0ba82870cee33ac68e82a519f6118c340410d821a340c0858ced020a2f3407f8c13029a03a462f87d7019a032c7b040e9821a340c0828109193e03fc609810b19da038c06680cb0cd619b433b812703ee0a7c61d82bf01d23d8468040e9979a017c0198fa308d2015c0748d0119d6087c29d82530ab10afe5e68033097e3e8c02b8d011ca6027c664826f04e614ec2ac8cea84270b0c67541278212327c0fb8213057e33ec0938238857f042c0848c9f020a0434681814d03ee084c1ef830f0fb621e426b89ac824f042464f81f701c604145e6814d0cde1ab4334805f024e078c08582d319d90a7e335828f8cee1dca109ccf90cde1ab43348691029a04346818109193e042c67680e30426118c2348cfb0986319c14d8c91047a19047238cf4842719a437e840d1d0a318c1e48cf719f610fc769414d820a2f3402f80ff182600cc0468109193e042c67680c9018a2dd40af8fdf02ce01b461d811b098e130c25e84c919f211a467f81b9051e0534334866d0dfa03cc0748e85081a33d46758cf707920c9c1098057005d0a3e0828bcd0212327c7ef815f02ce30ec263811b03673dfc7d1414d80be041408580e3018a01ec3d48a4707920b446ef410d820a2f3407f8c1300660424071814d021a33fc1478fa3036601e4117c4c31fbd06ce1478cf908d6043467f810b19da0aac0828bcd00be03fc609808d0212327c0718669045e19fc0d98c90851f043411cc4bf19fd04360a6810b19da0aac2cc8105179a017c07f8c13006602340848c9f01c611b40dc8b850d0219fc380866d0cee1a9c1478fa3053e29040868c3b16e60b540f1410d8212327c0dc80ff182602340828bcd08da038c0858ced0556053467b805f170a19b42cc8701051e3e8c14f8239018a2dd402a84c718ce12ec2628149041204340178ec904de373214fc1050212131c7ef428f979a2ea47ef84c70a96)) (q (ReplayFast.packedGroup 6 0x33dc02c800b00121d1c5e68039177619a433586910d5e019c1f683f119f200342928293097e22f42638cff09e238146334059801210846578bcc8067002c67384b5179a33dc01c84d700660b0467c8fa300ce1b9c3398ba900f2304c0778eb119d900ce67b8ce7179a00240198c9e807f0f442319021175100ce019803d9f2a3e8a019c0ed0072002c03c86690cd61a44357806707da33e400684c7029e319a005c00b193e00240af803319fa00f479081ee807b002c64f803319fa057c388848d1a02006c09b8830806700cc0af8e67007a33e40058c9f0012057c01f81ef0392319c0e38c91011e072c67a81b11b2207c43b3845d00ca00cc2428b75179a1f540788163187629d46e78eab0da233b42dc82a91a0637c42da87011e5d00fe01e8cf908ba019401984850016327c0af80090346067461d8c91022200fc5e687d502c600d463381c903ea01cc02c8cf70796103437f86a1031101ce0df84c319fd01661ca8bcd01e2023c5ba8059074a3a9467a8ced030e0aa46758f1d0fb61ea429d828880b3014c0048295089e33247b782f1051a33b43d486cd19d500fe6f38032807b00cc0af8e67006612140058c9f02be00245e6803d007e30ec0d18e5900b20f7c23b81ef038e3d8a034c04f02d501666e78e5b14e900fe01f8bcc807b00cc0058c9f007a30ec01fc16301e900f60af81a31ead00ce609800b193e01ec0e38c91007a0164633803f19ee2f340b18c3b096a04540e58cf50066033c039806101d6057c0a181e5030e01a4675403d807e33dc0af8009007901ee019800b193e057c7f680330016327c1dd805918ce2dd4004815f007e33dc7f08bcd02c630ec74b8cf50382018460980eb03de066c6bd8c91022a01ec67f845f030e33ac142801a80f703ac0468009097e33e422e818719d61ddc68182b51bea3d1202cc0590066002c64f81c902be284c0ae802b002a00245c1830114a607b202ccc13007e33dc019807b012a30ec01d80eb011a12140058c9f02be002401e8bcd00be131c2618cf90faa33fc2348ddb19f6026c1ec809f1d2e33d409881c51b7a016433f82751e81027e304809f06a21d7a04fc363035902560058c9f0392057c0048b4703d901ee01f8cf702be0252019c00902be00fc67b803d090a02d46338033006f131c3ea4033982600240af803f19ee00f45e6803319da00dc66487a91ca6389c7844037806e304c004815f007e33dc01e8bcd006633b4075805900f633ec1ec80d903ee19ac33b872301ae027a06cc0590a7608b42018b891f4901ee609800902be00fc67b803d179a33b40758f4500f619e42dc87db0e02340c29d8f4f0afe33e42a38e2e816b00dc004815f007e33dc01e8bcd0016327c0b18c3b034a02d468040d799d609bc6ee40b582ea2f34609848519f21f5405a8e7d0afe0f642a38ed119f502d66768c130a7614dc66487a9054222fa01bc00902be00fc67b803d179a33b460985b91a0634047a78cf9016a319c0b18c3b028214ec01b40b58016327c0af8009039207ba04ac11b1efd01ee0198f090cd619dc5bd403f82be002401f842101122f3201fcc130016327c03d803f012a034474b8e7b1c2d02560058c9f00e62f3402f80eb011a057c5ba8e9719ea02541378eb50cee1d0c1dd83b3016a38f40d880d70d0102d60058c9f07660eec1378eb50cea33d40398b7503ca02d406bcdbd050a18b205accf501d602340af867f038206f46338c910246284c17c8ff4812b057c0058c9f1d2e33d40398bcd00be03ac0468009142a19d437982eb1bde0a8c15b82bd0cfe3de46758d03038206f467f845b18ce324467d8123200e284a01fc07b179a304c67680950df201ec5e68ced182602541f58485007e026c2298802812b19e45828e530b7209bc1398cc90426340a01fcced179a00fc380866d155e07dc3d48095187602d46868cf916ea16e4681830f0792129c26283ef0a4a0e8a05ac02b0b72340c1878d0d19f102560b18c671a1a131c67c407b82be0024044407388c2117c681882b19fd002e0af800900162f340398c6702c21d1c61d407380162f340af807b19fa002401e8cf7098e012c00e8cf91cce33246768c1304ee01ca03dc00b179a057c677406d9cce304a005c1db00de3f7c26380d700de076c117816718763f7c0af80b500da075406d8cff0372046c0768f7f00de3e8c67b8cf5192211a467c805f16ea12f426480d91826002c7b68f4c80db02d403781db045e11a467c80d702ce30ec7ef811b01da057c0048b7500da182425e883501d2304c04a804f13fa20b46058f7f09aa33dc7d180391d0a1c14339807b07461622074cc9108d233e467f81b901da00cc08d808f00be00247bf80e919ee3a1425786ff0e0203cc67d40b580de076c117846901ae33fc0dc816718763f7c08d80ed02be00240e78a131fea02d407d8c12816b025c0cf8c8d07123f2405a40fb99f200cc07d8cfb01d2374a07dc08d039e046c02f80091efe03a467b8e850dfe1c04079c6771be228541518b9119f9035e17c80d681d3046c7bf806f098e3e8a06bc0d7182601bc0ed822f19fe06e40b38c3b1fbe046c076815f00da38d426380db19f211a40d9821f01b333d4019808d00be002474286ff0e0219dc6f8809f055209bc1758cec81af01bc0ed822f19fe06e40b38c3b1fbe046c076805f01ae) (ReplayFast.packedGroup 6 0x3e5401a403b801a025464f4035801a327c01e803b006a05bc6774035807601040068c9f007a07240198c3b00122dd45e68035007e3e8c0b88e031ebe40541ca8d0300a2010c60980590892028426181ad074a19d467f8a1319ea1b7c186837680b3123401d405181ca304c021c44b091900fe0198c3b006a00ec020800519f633e41e88065001a327c049800b16ea00fc6318d1718261c14345819d0ce6324403e8843022203bc32b812d19da08645e28cc900a2113201dc0b5001a327c01d8c1319fa00f402c80f1008501660028cfb19f2318c3828673001a327c01d8c13007a00cc61d800b1086010e0408bcc8083003464f803d039200240b881ee807b001467d8cf9007a0364349403d800a33ec67c8c6707a2118c01e80331876043c0328093001600240ef829b1b9633fc6488cf51bda3324020804308561c3c32c81fd04d5010e00480970ef600141a88fa0807b319c67c800519f600cc61d800b179a00d4021803d18c5010e0198c3b179a00d4633810f000a33ec67c83d108c601940068c9f0126002c3ea8f5f1a0601ec67f81c303be39e4349869b03f21c34382842b08263e842d38dd901de03946768c1305063cca01ec7030e0a157c33980b90475003600680c9001a00cc61d803d18261dcc33c86770cb601bc01b8cf8807b00f403b800d0372001467d80331876010c67c806d048201cc32d80591f45010e01e800519f6003423281b90126131c01b8c670abe018402180c280e700f400681b9000a33ec0368e87048101be01e800519f6003423281b901260194036868080b316b4074404381da1b6a01ec0bb006630ec03b8cf70086001467d800b007a319c0378bcd098e33e47d1805880df00f4633806f1ed233b2037c00905520a941558cf519d6340c04c8e0a807b00cc61d823f007a2f3407a8072807b157c33780bb006630ec03b8cf70086002c004806f007a01e203bc00d037200cc61d800b018a319c11f865b0abe1aac33780d7054602ec0f183951afe2f3404f807681af00340628c67006630ec087800519f611940dc8093001637640a480ed19da3aec5e640c5898e33e46bf80c51922035c0028cfb1afe2f34076805f001a11940dc809304c903663868d3c81af073c04b80090546038423a8d03056a0abc1358cf4818b2f3407680331876017c0028cfb001a11940dc809300162ae462e86a50d3e030c35382a303c60e5404fc2cf1d3e33b2006ccff097e003404f80b5807601cc3ea409f99fe01ee0048d8480e7206c609400d801a33fa036c0e701da1b6c609400d897e33e40028cfb006630ec2618c6300f6319a002c005013e08e2002c06d1826003464f8033187600ec0028cf70086002c06c80db00e62f3204fc00d193e01b4609803b08de002401b86930cee035c247406d801a327c03684410a1233f2036c0d919fa003464f800519ee00cc61d806d097e130c67c8c6708ba106c742807b8d2e08fa036c00d193e03640848cfc801b00240068c1300da11bc220849280db33f40028cf7001601ec3348bbb179a05fc036407b800a33dc37e86911a1a01ec67c406d80da003600680958012027a006cbcd01ca00cc61d800519ee010c005800d00e73e8c04a400d806630ec0028cf7008601ca002c00d000a304a02ccdfb00f100ee67e80eb006630ec01d800b00b22f347a280950cf21f5432d807b897e00dc67f405980f633f40198c3b1cc23f8464f817318ce03ac01d805880f733f467b809b00f633e204dc2d51429016602c823e80f703ac0198c3b007601ce25f8cff006e016611e8692806f00cc61d800b098e02d2006c44500163c6426b82a700b100160198c3b0016001401b84bf098e33fc63381c304761a4c2af86770cde2ea45e68e6101f500160028cfd087e0362002c005179a01ec26b8fe0800b03ac0398cf908ba00cc61d803b0016001403c86a50cd21bf4206800d01fe319c2618cff0a0e327c0628cf900e603ac0058033187600ec03c845d0cd21bf4206800d01fe319c0e784c319fe0194046809b0012041c23d80e115ea0a8c7bc8cf4820f33e40058033187600ec07580790cd201940468d03020e33d415a8f78820f3a5c0a640ff801600142af809b006630ec00480011b96077c64f8cf519fe2e6c3bd82bb024d01ee78c8c1300e633e422e8009009a37840198c3b001639840b98c9f18ce1dcc0da807b0ce901ce242803318761f5451d8e611fc2304c64f81730ee63b646334037897e002467f80371d7201ca01bc477001200dc07f83d319f903fe004845f098e319c245850701fe327c609819d1da900de23b8009087e111467e8c1301d6117c07f8c671d7200da07fc08d006630ec0058009021e070c6ec823b05461a4c0b4867701f71dcc64f4073979a12fc0198c3b006a002c64880fb087e111467e8037182603ac6338073014103ee77e843481eb00cc61d80f3847e0a3c34940db806630ec22080d7182619e433b808d01ce196c0798c9101b6131c07440f380160a6c633817319dd036e0198c3b01b6130c074c23f18cd036e67c8065006630ec005800919fe11a40dc868104760a8c63381cf1721036623780090921035e0198c3b08821dcc60940b59902319a04fc17f011102565d480e51d3501ee37e8691081a003470240739d9e0a6a019c033008901664658cfc8067135c0198cfd096a)))) (q (q (ReplayFast.packedGroup 6 0xe5480e837b0eae3cb41968cd309ba09b46c88de10ef2347c35c8c2b196e120c1db8041020e003420f825110ca0ad40db83730dc2196c6e5806e800313f4239847d0902033406f84ed09520bf400a8023005207cc00084d709b2368438c80f100f2021426b82fd0052093439c836b0236153416580708237238c5ee88e480e33274038817912d616944b3407197ba01c45694001821a12a40ac82fd002a008c01486091bc200042f184d51d4e0cac07880790236051430d8a650c1a010208dc2ed014209342a64001802a37840ac8349000102660ac82fd0052182404c8eca822b230c43740019a8e2f9463c8cb5000234fa088c4a905fa15ac268410d9ee20432054c59505421e4405487a4821b0bf40148023005612a400a8e7d0bca01e434a40f18bca165c54540e9878e006a070c593094e12a412a81e9005d0356224848c81a733740c640c1893e3c544f284e8817b034c204868480df01bc5d540a183e20394761825081373dec0c6406789ba02fc0338fb317fd019e26e8d5f00ce359c04d8d63098e323c25f80bf008205946628d4d0142116461484530b2a0f7c23b8f63033636ec5848d2f19d209dc47540a182ee373c0d180b7077207c204dc3cb0136343461486ff1cce1abc5ff803907d9019e6af84dd0082123405f8ea117fe02840338d628143137405f8ea117fe131c647816505823312033c03900ce1bd437c86fd0cf23a1463180bd1aca11040508c288103180c27a84a519b232ac17c838d18721a6431086250b0e2a62020c8b9021a020402085931fd20382020c04101c2041c0688bfb0e4e1b6406080d51149020608388a901020a4c06888bd0b3a0442040c3610102038430b8f928103041c45482db01c2178c04088b70a2e166c2de873d0e7e1c7c6e287310e36162c6c58263114a17f40208bfb165603441b58593066203a410b87e3060503a62c98ccf039a176c15c80328103041c45480810b3204543be80e8810303842fc810705b6178c3be831d117a167408d856f17ee047c0688593155203c434e8081042e01041eb802f0cce049445282f91fca0d8432a8de51a45047e2ce8111020d046e070831d117a16740838519022b0344088c5af04420102086c01b10cd038602088671176038414980d1117a14445cf837f074e085c44682cb185a22ca070c867117622d4022839311660cfc1fc80e10129041e02284d5007b221408688871b821d54332874f0082041c440834d007a220c43d859504090436022887f09ea3bcc42f4107808a13544428045021a085c43d8885008a0104309874f1b8a041a087c2170256052c08c410d8232042637b90030b05041e3b883f9022d03fe0e584b281f7146447e40f58bce0f8a078c5190af103be2ef84cc81d712ec27540e98a3217942c98aa90102248c09782f90fe5039e26b804481cb010c06dc9ab01b6039403188d681cb25c44c189b306fe034402283f9135e0f3c070c2170275036e0688525052626d44d98dc10e9e1d5433289830da625c42ca820513610366031811881af1ae40cc40d195e22afc26a8b010bd6183c3a68d710eaa19940e88afe819f127c0be85e706c215d45c58ca9032e065413387d301c103262e48094818b179480f40c395f213d414540bb86f601f205cc3890f9d027e3a48e9881330d241994095978e0462028c5eb03750106020889700a2226c2c885e5013e193c7dd40418086227c44b80411136184c3ac86f11126026404a8872816b193c7fe409f912e010c44f8041113601141fc859118b6026404f8899093e139478a8da918d5027e021889f114217ac307874d1ae213b441d818c8133026443940518082227c021c4d500890106305804100862282020c89f031a144418d80511b821d3c3a687311ae216740204051913e17ac02888888133018c44482d70d52122444a4095971a404a040ca170a7d01f617c891280f7034406985b680f31794643403d886600f203bc4c31d6d01ce0c9859d1b8e0e3c131842702420d6a02dc59d0b2a016a037cc6504b631c2036c35f04ce0df41ac406185f232ec796819704d2150400c8baf1b561ac202fc06300350166027811d033e04fa028c18d0c5e21ca021c897008a218444c85e700861b442e8889f0d76003a021c01b10c1010631a858b06d6098c377403f8bb614d425b403b845a00dc01d8041007e0dfc2b982d905ae260201fc041007600dc11682e9008601640af805119aa15f466d8341061a14e435485c30a2a060c7a88f4b007e2f0a02cc03700760104021822d05d20d2466a805185b60d344ed4043869a25b2020c42300820b6401d85850a5e12246ce84d7069210cc6a381e10e2232d2020c0370d52054c211403f8a8e1184078840f1776335c33485610d660acc663403d9122226c10e888080770b1c01b86130eb21bc401d8423073a1424354403b858e08b42b9403791ce08b44108572806b21447e840338a9a3f74006cd2f17fe096c674400b870e0efa004c0cf03a604a40174005801a33fc0028cf700762f3401a800b001200dc2af866f17763e5467e400d897e00d2002c033187600ec5e6805f006a003464f800519f6024c00580091a023d3c6818467007a33f407884bf098e33fc6338037021e070c349865b1dde3cfc424867705460aac67a8ceb19da0ea4173826f05062c14609403d8012) (q (ReplayFast.packedGroup 6 0x359c0b18786803b004c004824700ce00041b082f9001a12742f38595188612843688717005e0564011801d016201c43ff402385f20dec42740098026019c0008547007e13541b082f9001a182424e85e7153600242ca8c430e2e008c268849680470d842ca87170c120e7c5258496803b0ebc15040098006100c029848d102200746888ce51a5a07ec613400180ce004c01f84d505f2003424e85e7000216545c08f35096e0354286840307d601341a48c451a8e2f9440888cb02c6184c63c874f098e1c7c306852901a1000626a800d022e0d8438b801305f200fc304849d0bce000415080531e6a125c2018c2d004500061b087170bce00a431680130506080c01f89e500a603f4733806705f2003426a8609093a179c5c08f35092e100c0ac844b016200d40008039001212fc71d857080730be45c08567007100060008416806b158c2b280348053127400683610e2e019c00982f9007e13542f387c117023cd431680290ca615d41c6898d0c9630e40ac815b1f7e1f4c2774029856e00a401c856b06923f84177810b0ca6183414940398c1215c426380fb17c100a62b185650052194c3cb84ef0aea33640528198805b0d0c25b40298c1205642e78351066d004e01f84d50b02003401f84d505f218241b0849d0bce00a42ca80bf1886128404c8b810fa202dc2918f6d041e1f0414c85f5089600b41498013006a0ebc1d5832e806b0d2476280a080272e0424e85e701ea106426380df01ba004c64d402d805216541b0849d0bce182400684a1007e0be45c085231eda0a6410784d5005a131c02e8be0805b00a42ca800d017e12841b0849d1886026417c803f09aa18242f38b810a463db43e08299089601743064029801a00fc17c8609093a179c5c088d3096d003601f84d505f2182424e85e7005a16545c080290072083401a857b0a4600643a9848d0b2a3ecc73a88231216167c178865d001a039201ac03900520be40168b810b2a00fc26a849d0bce3cd42ab8dd71f6612342cf80d101ca00d40018811149208846724035805a165417c848d09aa00e45c0855711f624141a482fb006900e6014802d0b2a00fc17c849d0bce00e479a8dd7091a013c03385711d7a1d1c2cf80e51d8a153415e8e0d1b062ff2027c02d0b2a00fc24e82f90bce3cd42468dd7005213547d98585121500e6014802d0b2a00fc26a857b007212347d984b5121500e601f802d09aa1654014857b00723ecc2a680e51eee1e2a01cc03f005a13542ca80290af63ecc01c80030692027c30680fe807306840bc8b691942327440e83488053179c24e860905f200fc0168b81007200a414680591b2900e6754820d0ad6148a014c49d0c120be401685951702179c75484c710fa00e41b08be1066e00a42908f6d1096106414b80df019a03740a882ee80530dec0148135127500e609e893a805b00fc26a82f90c1212742f38039005a005c00c8df70a46013c2b58be1066e0dec1a4404f805a0d8402782a10f82099c09e805700721c5c26a8609100e0e2c3b0845900d500b601c83610e2e00fc26a82f90c1212742f38099096a2e040168069041a00bc291811d0492155c2b585670c5a01bc4278fe700ba0a62037c31f0c7e23543298041075a22b2035c2fb128501a601c860905f20cdc5c08be106c2179c6d1862c805b0be45c0803906c2179c016851f0c5a01a45f0860905f20d8408d406986c20be45c0851f005a2a2201cc4b50072019c0ac83610e2e01a460c813f09aa01ac17d848d006901ae1b0804f0542056c0ac871705f230347e487d3017101a617c8b8102b200fc304849d0bce0c8c190807d0b0e01dc7b684c71f9a32c42b88ed3019e29da01cc06702b20d8438b803f09aa0be4304849d0bce04f426384c300d601ec5c081dd1b6e00e43e082a11eda1ad402e80a906a20cba01cc36101322f24034806f1a7e235469c8be51a8632d4068803901da2bac7c08cdd148501be04c848d1216167c0d086530cba0ebc037407b85f218242f3807b016210ea03dc159007e0d8424e85e70f8237dc2188269196101ae09e806a80cf00fc26a8584807f135c033859306c21c5c01f815902ae01ea01fc3610b260be45c084d700ce00fc28e849d00f218247c9811b951203ee6d1833680f7135462d406785f22e0429a803f093a13541b0807b00ce12da03dc5350b26179c2df805d0539019e01f804b09aa0d2417c8b810a6a14cc24e80790b2618241b085e702da01741cf80c5066e06847b28f730196037c24a89d908a21974033403f8bce182417c849d00f20b140ac8b810b260d8403d84b7007e1c5c0ab407b8bce182417c849d00f20b140ac8b810a3a1f2c28d859309aa0d842c1865f0d2a03ec52e80291f163b34417807b1941044666c88c6821b00747f641078b0a1c4a07fc57b113903c61de865281530d8414181ab115e03fc7f640999cce09646f040359022351a00ec003003a20442468ce517f234446288d4704ae0ed40838167198500a60178fb7027d004e1d080128047135400a80230056135c0f886b902b20bf424e85e70c1202641a48111177213444278bdb006a155c01482fb022a32d2014c1d90d7200a41b080a9016e13f43294071821a173c0e98001032e1402037c00d0e760392000c10d02b20bf400a80290c120c3406f80cd09e6120423e84730002) (ReplayFast.packedGroup 6 0x20ca01cc74f0d8e0234048827b05ae1eb201ac7311b8a00340458093012227a4016858f1df61e542e385990e6a1f7c3d98f030f9a0be479682690456128c412402f8e6220fc0168efb1b5a2112013c0270f1900b6006809301222e546e0402781260244014874f0e62009c3fe858d0ff1009e01386bb0fe900a6309800c804f003c006402380060112006c0430f36010c41b8043001a1fa404980910d76214c42d80230dd21cc42c64023808600343f4833d06d6008c3fd87831b721e2409c8044801b010c3ec80430116009c3e48045102e20dc0588b711ca2064c09e81350019009e02180230ff60234048802700521b5a015c08d01223bd43fc40298d923bd2013c7750f61008e0118043106d008e02188530f360d9c212885b003637f43f485f30326216c0478093011a02442ce8bb5102e0dac05883e506b229dc60340218022011200ac271002a09bc33e87a6802b149400a826f003b182c01d40158c2602b439a85990eaa199429285bb09120a4a008c00906c2127426b8011002a12dc0d680b1004218140118ba70e12134c00e83d70059008e010860506c2005424e84b71f1e008c28c8784804700441b08015035207940108605035a02c426b849d096e13540018009005a30ac06083e102ba201c70485850ad9008626b84d500120d14011801106c200540d680b109ae127423884b7004206a426a80090bce009c2c9848d0b062aa4752824f0fb6039401e84890c1a131c3ee4027802a12740088361035a02c401683e109ae11c425b802109aa000c24688a301fd008e24e8015096e00441b081ad0162044c26a8009001e2c8200ac4b5002200542ca8ce1156a00a200ac13509aa12741b0801108e2000c004802b10220054400800d06d6215442e802f0fd5005626a802b1022123425a836109ae004424e8471002a04d409580030012008c01381a10b062da46b34027804e1814204841507d1008e0758035068e141401140358c7201b41c2402b80220024007863900da00d41c28a4f006a004401c8c3306d600aa01cc009001e184c3a78dc502560bcc3b78306806b04d424e8361002211c400485e7006900ae01580030012184c3a78dc5096a009c02685930071013600780ad165100e609a812b09aa12741b0801108e21d042df853d042e160c18382f3126100ae004800f002201b424684b5026a135424e836108e2179c6b98599006a009c01585930e8216fc29e85830eda18145b5402b8012135c26a8361002212742388015096a003c056802b01a100d600780ad06c220040068f75074a164c409402f8be61982015c345020d00a605884572069008e0208ac1161e2a3417a8a48802b020c6f080f90355004626a8015012e004409e81350812000c0048c85012e04f409a84090c0a135c50981930316201420a84b508f1005600884d71f66005401180130022066c26b80091426000c01580288047004c008819b033e000c1b0848d00463e9405b835101e100ae00a858300261c4a014c1a110da0102011c10b091a165422b4015896a0042009c4d700120d12008c49d096e004c1eb80190056135c0048a130006179c0088605100e074c0c9850101be3f4405e40118026128424684d7093a12dc1fb801507d6135400480030022122401140219cc2378407c81ae802303440088b0f0b42204428781d68027005404b8361093a179c0c780210b2a31bc0588f2b15c23a940094021831e005404b8361093a179c01080ab005a00bc2c9825504d203a41d082988043062c00a84d509ae00241b085e7035e00841dd8ea51d2e3e4c14880e90b0a384c0864021831e025c1b0849d00420a840098d9b04aa08c2010c4d5002a127425b80090c46164c2018d9b052e0d440d34015893a12dc26a84d70012025c0018361068e003c00a8193031600740108403005a366c31381af052e1d9455386e506a2140440885b3007218c4466402189ae0d8424e8595016210dc3138012803b135400186530629005626a800f0942064c590400b89ae154c063400389aa18040048015001e000c27a8858800700540048003001e0d8432780b71275000e1b08009002a003c32780b70006002400a800f0c9e0d8418a80b7118a0a4405a831b001e07ac40986130eaa1994008800f001616646014015802a008400a84d70c0200241b0849d00520d1c00e87650e2200d4408843902223504575804d096e34dc53a8083079a307c5f18505085212fc6a2404d896a00e65d38e610fb900d62ca80b108aa40d41f9843c803b007400a80350072180424e85e7091a3cac6708fa5185a04d452383f3032100e600a8035091a042c2ca80b11e5612d422b4035802a2c8479584b5206900a626b80090bce0314368848d1022008e2c283451a8d00767c58838802b135c00a860100122ba200ac009068e07c408a801d00120d1c0f881150046005424d809703e204544028029032e255a014c5e7093a31cc498882d0e0d005624e8015003200742ca83fb015e11646cd87d308ad008e3468956803b12344088cb2802738a4150400d805e20146d8400189ae000401f82f90c1212742f38b8111ea3ec405f40098bce1824000849d041200fc6cd82308003135c24e800d096e00040338013001a135417c849d0bce3f84004801d000615a439a8811004612341918d46804712346288bf91912))) (q (q (ReplayFast.packedGroup 6 0x29a013c93506c6009c5608029161e00cc068803515f6064c5b88ce1161604ac0ed80730e661cdc36a86f11b6a0e6c2d48a8c806b00cc0138036806724d401480271ff500a602f8292804f24d400d8afb1dfe13cc27a84f7126a064c036863914d900660078005800a031400d80050c02193c1c0864510b217941af842515c6299a002c005003601140088005884a001439a8066800b00d46a48027000a0bec00c8e8f06ea3f6c431890a803311d43724005804e00646a482930c9e165401483b51a621e8c0028bcb0762223a014c0271ebe00641b28595053a182c0148317009900a600c8035005211fc78f8d811cb500a60138d490526182c00281810689009e327842500320d9401380350b621e040334027857a061200cc019084a019a00cc0351a9210943018f850e6a16646ac80690032009c314802919de08b425c803311b900a61c18781067200f2013cf850706193c18b8029078500661c18781006a3524305864f05c2012400c806b07be3604013845280d70a4c002833909361372024c2931a9200d43c0860b0832001419c806b010e3f84024811680d70a4c6a48781006a1064305800506720b846ac87351f0a0e0c3278b6f121612e426e822507f620243234005800a1832034c735057a0e0c30180350c9e2b9a01ac425006a019e0568952806b10947c285ff01860e2c01a820a80cb086c298809480c3019428c82f91cfe17940308840809f03dc22f804e80cb089c367406184522ebc08c405d81a2005450040599b52111a02bc5c9008900c6305860304de00c424484430c26102c16c87550cca16ec2cc8735134e166c4d280450a320324016403184de00c408c8109008900c630180450b9200c2006c00d0e29013e0068686809b002426e40419a72107469f403d98360ef201cc03100722b94031892e80730a4c015403581ae32ea018c01b125d00b63bf874b13ed00ae57e89d100862d7c0158b5519ba29aa015c04316be184c3a78dc5005600b410b8ccb14d500b601589d100862d7c309874f1b8a04645358775143a018c4ac402b92b2010c5af802d023200ac5ac89d10c261d543328063143a37e436e402d80562d64556804316be00b4796840716b900b64e8804316be184c3aa86bf042e00b4464807504c20b6c56d402d93a2085c0158b59155a00c456d82db005900c619c8f2d06f60a0410a402d93a2010c5af86130eaa1afc12e8237155a0be42f68a7e80572ab401589d1119201d4303804316be184c3aa86bf005a085c130825f046e0be411582cb107a0b6c16b8adb143a0d7c11380e1017500b628c804316be025459e402b955a181c2a3804316be00b40158030805b2b6c53589d105b6010c5af86130eb21bc43aa86bf0e9e37148098e11036e00b410b803182662cf2016c25d03fe0ac41bc83c5048500ae19c87571e5a0dec14040178232192419f8094800b00140bd802d000a01fc0808cb50206206c6108c45006a2dcc33c865b02e608fc63c4005805600b40808cb50206348406680cb103630845bc808700963ecc00b801919be311420c872d0a8e19e40fd865b000a08fc1258c790652133c2b5402b805a040465a81031a4204146a380e31036308469f806508ba00ac043804b1fc200c466f8c1104ee010407282d1014500ae006802d00fe04146a3845d00ca040465a81031a42038c40d8c2102e605ec63c8c45036a141c6a5803500561cac5b98395072e0c3433a8d330cfe2c341558d4c806b3484610826f04ee346c6ee8cde805b02140248c450112206c610817302fe31e40798cb48057057c40d817b18423d5418940298ece1e3a013cd251f3602cc76b80fd078500360138815005200ac006402780520034013802b806a3b9a013c00d005206341bf87c50f3200340148147004d00a60068027072a003c014802d10ae37043a786c700561f14004881e805b00340168035982a1cca016c029001a009c049808d012200b4422858f0b86171c307874f0d8e371477a87cd0fbe0c0c10b80d90f3900a601c80350f2a00a43a786c7001a009c04680911dea27a401e87c4807300d43ca800d012227a441f403580521d3c0068027072a003c073803905f2011401a8828807300340138395001e00e417c822b009a0be46238f490c4a03ba026c00d004e0e5400782f90456013404586c7011a024402784df1dea1f0c022805384d2128a027c00d004e0e5400782f90456022c3988c390b32013c00d80e909460112027cefb0f31013617c8b8b0ec60d7431287af1c4500e60068027072a0e34007403580521d3c398800d004e0e5400786030126024424f87e5045614342c7883e805f00240224027801a184c013802f0e9e00d401c800d015a20fc01a874f007200f63cc8063102900e600680ad0e62024c048858d17e23bec3ca8599009a211440c80630f3900d600680ad0e9e1cc40498091007216345f88efb0f2a166401a804d108900d63988efb0b3202445f887950126163c286800d0b1a371401a8217012a1ef402687df0f661dd43f640359b8a1b1c01e80350f71013632786e2807b0234048827c80730034056874f1b8a1b1c04680910fce20fc3e2818d1b6a09f409582170232052c40f403599961eda017c0270e9e00bc3988ee7001a063466e87ac805f1d3c01780350e9e00bc01c87c5001a182c045881500c2) (ReplayFast.packedGroup 6 0x1c073800d07d63c54095800b001e16540268361000631f436b8db4801b1224182400b800e004c00082231ef61c9c36c8cc0800b00140228037001a0204005400d8012011401b80230022003400040118bfe015c801400d8046003c01b80070026011424f82230a5a1bac39f8f0505e6010401c85e90019001e02280170022001a00bc01b000d00060008052802b000447140138002241a007c00111ed00360008928801300044a140078002259a002c00112d5000e48c8001800600040028009001900060228001001a182c00d8013000d00060068045000600fc0228001000600bc0228f8b001a000c5088dcd00b10006006804500020122006c0350089002617c851900c200f41454007800a0d9c001801b05f2013c35a8b46800b003c0018005007e0112002c007008a001400d893a800f011400780030c163a0c1fc83cf017e182424e8dcd1422012a002c003000a00d430485c9002e00ba002c03f0069000e0028015000e23cc006800312c239bc4ae40078006002400380151685002600a8051167e001e004802c800b00140168dfd003d0016305803b000a000c006801f001e0064309874d1ae21d5433280150bd6001c0128adc8033184c3ac86f1002a2b7c2d48e10800b000c00a8b29001a001400f80078bd6003c16d85a90cc500162f5800f0c261d346b887550cca0c3400a800d15ba1fdc1d38d071e4620ec16881c50055000e02280070c160014001803a800f01140018007008a007401780190c06172449d4007808a007401780190c06001c02a8003093a00a2017c60b02120bea00ec019008a0014305801c802f005c08c90031f16019200ec2f9071a3564619818f0b4600cc81587e0801b00bc00d801d11ca00bc00d800d003200c4467402f805e011200ec01d004e12246ff89c5005f002401a401d808a007400f801b001a16442f5860b07f2316c78a872111a10076006811911b226e40c9801c801b00544dd801f002a237c01789d7008e0e543d5801b1bfa274c137800d1331011e00a802f0c16194c02388de805f182c002802d005e00ea012cf231a0e00941d3401d86c6343c7354015808a0054004831a802b007405686130e9a35c43a787310e3e0c340028395002a01742888f7b0cfa17ac2ce8bbf1b8e3c8c1c784ed038a080421385cb0932016a02ec01501a625ea02dc4e3003d014e4af80218042006a027c59306c20be411382691d223cb412240298052349a025c029148d011e01485f0808300a4731403d8052288a01ccee511d209b201ac039006a135c0254035807a00d401c821715e500f626b8035007200b430580270b220fe424d80071cca12c41a280790b062d2c02040358022135c01e8019006a063452b86130eaa19945cb8d06806b00b401a803d004e00b401c800f06ce085c3058bed0256123405f8a9307fe14ec43e8047068a183201ec05f005900e60168119008a400c24386f6805b003c022801f015a00e4016803d07aa006c48a403d81ce00e40958f15009e00f41b381930c79013e073849f0256154c00280ad009e1d346b887550cca3e2c01c84a11886006c576880512c224c4281895a809f370476f403d893e0bec1198390807300e400280ad004e25840568dc10eaa19942448d0712b900e6073860b00221372016c005015a29c401384891bfe063200fc043003d00ae1b986b7009d007e00f802100a5007e015803b005600f402d8039005a110c00f405b803e017402d83a680bb007c015800f0c261d64378874f0d8e014c56b8a191e6e35a41b182f91e61016e015802c807b007c0298217002e0112015c01f00ba0014015803d00b625dc369898880b7007c02e80050056014c02d89cc807b007c02e80ad000a00ac2f58053007a016c0c6822106123cb47a8812b04ce0fac13c8b1e80b7184c3a7871f1ef6016c3b7403d800a00ac309874f0e3e149427f8f7b007a026a02ec05d00c6006c0294063803e00140158dc10eaa19940298063163e1844683405d80a6006c00f8005005617ac30787550e9a19946b8801f0bd6014c5a883a71e46341c58e802585960dac2428154801b37043a68d710eaa19942f58f23074e341c6ea837106de003200fcb2100a6007c02f8b52803f007c39e8053004a02c400d402580ba019c3118025085e2d6a02ec025090a341c5ad4025805600e4033864f15b21224012873d00ba1702012c053004a286c0318b53003f29a400f89ce804b00e4015805300ce12243278ad90c460114534883905b201a45a983f90b7e3d9c7348e430a861cf41b581db042e1b1c6e28771004901a637d85c080cf00a42f88052803b149400e405d85b6273a029c043006f00dc029800f12ad014e029804312ad014e0228009009323c430987590de21d5433280370bd2248201eca190da62d4200fc221003d00de0218957000a00ac01384891bfe2552019c02906c20be43018b8b00a61782014c5e70089009e021803301a200a401388ff00c628fa013c029008a0044013803301a2011401a802900122432014c03301a2011401386130e9e371401b801b125623ac003812b00520c2a01bc01b11fd00d6649810f07a900ce01380330c261d346b887550cca1494149801513fe074402e4033805e0c6a013ca49004e2baa014c21d01b500961b181af03522e4c04e818f1dea09fc1318217004a)) (q (ReplayFast.packedGroup 1 0x401b8009008a001c002859d093e009c786812b0026002c001803f001e1b5c33286dd0029002e6da87250dad00060028009008a009c01b80010026) (ReplayFast.packedGroup 0 0x218021000201140048037093e3c3409583f90026000c3f7830a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26544 : (runProg 6 (evenMask 217) (s26544,get4 s26544 0) p26544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h56 h64 h84 h90 h93 h100 h107 h108 h112 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4470 u38 38) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R Z5257 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u100 100),Z6896,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z188 u84 84),(R Z4762 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1103,Z5437,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z7267,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5696 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2451 u112 112),(R (R Z7595 u28 28) u52 52),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3645⟩,⟨⟨(R u108 Z591 108),(R (R Z5075 u84 84) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u93 Z1583 93),Z6714,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2716 u84 84) u100 100),(R Z4010 u42 42)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4582 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z5302,Z879,Z879⟩,⟨Z1831,(R (R Z6999 u28 28) u52 52),Z1831,Z1831⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4798 u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1128,(R (R Z5469 u42 42) u117 117),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z7416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨(R u65 Z422 65),(R (R Z4983 u14 14) u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5730 u38 38) u45 45),Z1373,Z1373⟩,⟨(R u121 Z2548 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨Z686,(R (R Z5119 u45 45) u84 84),Z686,Z686⟩,⟨Z1634,Z6753,Z1634,Z1634⟩,(R u56 Z2830 56),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R (R (R Z5353 u42 42) u90 90) u100 100),Z940,Z940⟩,⟨Z1954,(R Z7130 u28 28),Z1954,Z1954⟩,Z3257⟩,⟨⟨(R u7 Z314 7),(R (R Z4855 u38 38) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5596 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7474,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3519⟩,⟨⟨Z488,(R (R (R Z5008 u14 14) u38 38) u117 117),Z488,Z488⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5777 u42 42),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2610,(R Z7754 u28 28),Z2610,Z2610⟩,Z3829⟩,⟨⟨(R u7 Z722 7),(R (R Z5147 u38 38) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,(R Z6791 u52 52),Z1655,Z1655⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4222 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4735 u14 14) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5381 u42 42) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z7208,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,Z5652,Z1203,Z1203⟩,⟨Z2336,Z7541,Z2336,Z2336⟩,Z3609⟩,⟨⟨Z547,(R Z5046 u14 14),Z547,Z547⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5858 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2649,(R Z7825 u52 52),Z2649,Z2649⟩,Z3880⟩,⟨⟨(R u48 Z777 48),(R (R Z5198 u42 42) u90 90),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u65 Z1700 65),(R Z6841 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u121 Z2964 121) u125 125),(R Z4321 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4490 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5266 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z6939,Z1768,Z1768⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4768 u90 90),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1108,(R Z5448 u100 100),Z1108,Z1108⟩,⟨(R u56 (R u48 Z2047 48) 56),(R Z7285 u52 52),(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,Z3390⟩,⟨⟨(R u71 Z369 71),(R (R Z4951 u14 14) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5701 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z7607,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3658⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5080 u45 45) u84 84) u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u93 Z1590 93),Z6723,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2740 u54 54) u61 61),Z4043⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4627 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5319 u45 45) u90 90),Z909,Z909⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7036 u52 52),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u126 Z3206 126)⟩,⟨⟨Z289,(R Z4826 u100 100),Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z5484 u45 45) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7437,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3470⟩,⟨⟨Z436,(R Z4989 u14 14),Z436,Z436⟩,⟨Z1381,(R Z5742 u38 38),Z1381,Z1381⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7713,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R Z701 u110 110),(R Z5125 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1640,Z6759,Z1640,Z1640⟩,Z2868,(R (R Z4150 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4702,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R Z5361 u90 90) u100 100),Z961,Z961⟩,⟨Z1962,Z7147,Z1962,Z1962⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4882 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5604 u38 38) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7491 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3531⟩,⟨⟨Z496,(R (R Z5015 u14 14) u42 42),Z496,Z496⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5784 u42 42) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2629,(R Z7762 u28 28),Z2629,Z2629⟩,Z3835⟩,⟨⟨(R u71 Z736 71),(R (R Z5156 u42 42) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6803,Z1659,Z1659⟩,(R u57 Z2947 57),Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4741 u14 14) u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z5395 u45 45) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),Z7220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u7 Z337 7),(R Z4924 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5659 u38 38) u100 100) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7566 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5053 u14 14) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R Z5871 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2657,Z3884⟩,⟨⟨Z796,(R Z5207 u90 90),Z796,Z796⟩,⟨Z1706,Z6851,Z1706,Z1706⟩,Z3018,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4510 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5275 u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z6957 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R (R Z5454 u38 38) u42 42),Z1115,Z1115⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7322 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R Z4956 u14 14) u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R (R Z5709 u38 38) u42 42) u45 45),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z7625 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨Z632,(R (R Z5087 u84 84) u90 90),Z632,Z632⟩,⟨(R u93 Z1595 93),(R Z6738 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u126 Z2815 126),(R (R Z4075 u14 14) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4634 u45 45) u117 117),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5341 u38 38) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R Z7051 u52 52),Z1902,Z1902⟩,Z3231⟩,⟨⟨Z293,Z4837,Z293,Z293⟩,⟨(R u7 Z1146 7),Z5498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2166 108),(R Z7446 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3495⟩,⟨⟨Z467,(R (R Z4996 u14 14) u100 100),Z467,Z467⟩,⟨Z1390,(R (R Z5749 u38 38) u117 117),Z1390,Z1390⟩,⟨Z2589,(R Z7736 u28 28),Z2589,Z2589⟩,Z3803⟩,⟨⟨Z705,(R (R (R Z5134 u84 84) u100 100) u117 117),Z705,Z705⟩,⟨Z1644,Z6779,Z1644,Z1644⟩,(R (R Z2874 u117 117) u120 120),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4714 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z5367 u38 38) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u110 110),(R Z7165 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),(R Z5615 u42 42),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2232 107),(R Z7502 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3563⟩,⟨⟨(R Z518 u43 43),(R (R Z5020 u14 14) u42 42),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1487 93),(R (R Z5824 u45 45) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2635 u52 52),Z7777,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨(R u71 Z745 71),(R (R Z5171 u45 45) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z6811,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2952 121),(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4751 u84 84),Z156,Z156⟩,⟨Z1077,(R Z5407 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z7246 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u7 Z341 7),(R (R Z4929 u14 14) u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5666 u42 42) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u48 Z2411 48),Z7583,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R u108 Z579 108),(R (R Z5061 u84 84) u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1572,Z6202,Z1572,Z1572⟩,Z2662,(R Z3903 u84 84)⟩,⟨⟨(R Z807 u112 112),Z5221,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6864,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R u57 Z3029 57),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4551 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R (R Z5288 u45 45) u117 117),Z866,Z866⟩,⟨(R Z1814 u100 100),(R Z6980 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3115⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4791 u45 45) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5462 u38 38),Z1124,Z1124⟩,⟨Z2083,(R Z7401 u28 28),Z2083,Z2083⟩,Z3428⟩,⟨⟨(R u1 Z402 1),(R Z4964 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R (R Z5715 u38 38) u42 42),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),(R Z7641 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z647,(R Z5096 u84 84),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6746 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4644 u45 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z5347 u90 90),Z926,Z926⟩,⟨(R Z1921 u117 117),Z7090,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4845 u100 100) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5508,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7461,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3503⟩,⟨⟨Z479,(R (R (R Z5002 u14 14) u38 38) u42 42),Z479,Z479⟩,⟨Z1426,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1426,Z1426⟩,⟨Z2599,(R (R Z7746 u28 28) u52 52),Z2599,Z2599⟩,Z3823⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,Z6785,Z1651,Z1651⟩,(R u56 Z2888 56),Z4195⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4730,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R (R Z5374 u42 42) u45 45) u90 90),Z976,Z976⟩,⟨(R Z1976 u110 110),(R Z7192 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3321⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R Z5630 u45 45),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7517,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3570⟩,⟨⟨(R u107 Z535 107),(R (R Z5035 u14 14) u45 45),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5831 u45 45),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2644,Z7798,Z2644,Z2644⟩,Z3864⟩,⟨⟨(R u71 Z751 71),(R Z5192 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4756 u84 84) u100 100),Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5417 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z7255 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R Z4936 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5683 u45 45) u100 100) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2441,(R Z7590 u28 28),Z2441,Z2441⟩,Z3635⟩,⟨⟨(R u108 Z585 108),(R Z5067 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1579 u29 29),(R (R Z6562 u28 28) u52 52),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2694,Z4000⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨Z1755,(R Z6876 u52 52),Z1755,Z1755⟩,(R u121 Z3046 121),(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4472 u38 38) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5258 u38 38) u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z6910,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z189 u100 100),(R (R Z4764 u84 84) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1105,(R Z5439 u117 117),Z1105,Z1105⟩,⟨Z2024,Z7273,Z2024,Z2024⟩,Z3385⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5697 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7596 u28 28),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3647⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1586,Z6716,Z1586,Z1586⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4584 u42 42),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5312,Z882,Z882⟩,⟨(R (R Z1843 u44 44) u52 52),Z7011,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z270 u38 38),Z4800,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z5471 u42 42),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨(R u65 Z424 65),(R Z4985 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5731 u38 38) u45 45),Z1375,Z1375⟩,⟨(R Z2556 u117 117),(R Z7696 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨Z689,(R Z5121 u84 84),Z689,Z689⟩,⟨Z1637,(R Z6754 u28 28),Z1637,Z1637⟩,(R u56 Z2834 56),(R (R Z4145 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R (R Z5355 u45 45) u90 90) u100 100),Z943,Z943⟩,⟨Z1956,(R Z7132 u28 28),Z1956,Z1956⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4860 u42 42) u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5597 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7481 u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3522⟩,⟨⟨(R Z489 u90 90),(R (R Z5010 u14 14) u38 38),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1443 u90 90),(R Z5778 u42 42),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2611,(R (R Z7757 u28 28) u52 52),Z2611,Z2611⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5149 u42 42) u45 45) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z6795,Z1656,Z1656⟩,(R u57 Z2939 57),(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4736 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5391 u45 45) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7210,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333⟩,⟨⟨Z334,(R (R Z4919 u14 14) u84 84),Z334,Z334⟩,⟨Z1210,(R (R (R Z5653 u38 38) u42 42) u100 100),Z1210,Z1210⟩,⟨(R (R Z2342 u110 110) u125 125),Z7547,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3610⟩,⟨⟨Z548,(R (R Z5047 u14 14) u117 117),Z548,Z548⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5862,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2651,(R Z7832 u52 52),Z2651,Z2651⟩,Z3881⟩,⟨⟨(R Z779 u14 14),(R (R Z5200 u45 45) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1701 65),(R Z6843 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4494 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5267 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6941,Z1771,Z1771⟩,Z3071⟩,⟨⟨Z194,Z4771,Z194,Z194⟩,⟨Z1109,(R (R Z5450 u100 100) u117 117),Z1109,Z1109⟩,⟨(R u48 Z2048 48),Z7286,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),(R Z4953 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5703 u100 100) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7612,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3661⟩,⟨⟨(R u93 Z628 93),(R (R Z5082 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),Z6726,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4628 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5321 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z7042,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3208 126)⟩,⟨⟨Z290,(R Z4828 u42 42),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5486 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7439,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨Z440,(R (R (R Z4991 u14 14) u38 38) u100 100),Z440,Z440⟩,⟨Z1386,(R (R Z5743 u38 38) u117 117),Z1386,Z1386⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7716 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5127 u38 38) u84 84) u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1641,(R Z6762 u52 52),Z1641,Z1641⟩,Z2869,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4703,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5362 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z7153,Z1963,Z1963⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4899 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5609 u42 42) u45 45),Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z7494,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3534⟩,⟨⟨Z499,(R (R Z5016 u14 14) u42 42),Z499,Z499⟩,⟨(R u93 Z1476 93),(R (R Z5785 u42 42) u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2632,(R (R Z7766 u28 28) u52 52),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R u71 Z739 71),(R (R Z5166 u45 45) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z6804 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4250⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4745 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5396 u45 45) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1996 7),Z7222,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u7 Z338 7),(R (R Z4925 u14 14) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5661 u38 38) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R Z7568 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3616⟩,⟨⟨Z573,(R Z5056 u14 14),Z573,Z573⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,Z2659,Z3886⟩,⟨⟨Z798,(R Z5212 u42 42),Z798,Z798⟩,⟨Z1712,(R Z6854 u52 52),Z1712,Z1712⟩,(R u57 Z3019 57),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4532 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5276 u42 42),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z6961 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4786 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R Z5456 u38 38) u45 45),Z1118,Z1118⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7357 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3424⟩,⟨⟨(R u1 Z396 1),(R (R Z4958 u14 14) u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1361,(R (R Z5711 u38 38) u42 42),Z1361,Z1361⟩,⟨(R u57 Z2515 57),Z7626,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3703⟩,⟨⟨(R u93 Z635 93),(R Z5089 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1604,Z6740,Z1604,Z1604⟩,(R u126 Z2816 126),(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4635 u45 45) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R (R Z5342 u42 42) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R Z7072 u28 28),Z1908,Z1908⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z294,(R (R Z4838 u38 38) u100 100),Z294,Z294⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R Z7448 u28 28),Z2171,Z2171⟩,Z3498⟩,⟨⟨Z470,(R (R (R Z4998 u14 14) u100 100) u117 117),Z470,Z470⟩,⟨Z1391,(R Z5752 u38 38),Z1391,Z1391⟩,⟨Z2590,(R (R Z7739 u28 28) u52 52),Z2590,Z2590⟩,Z3805⟩,⟨⟨(R u7 Z707 7),(R (R Z5136 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z6780,Z1646,Z1646⟩,(R (R Z2875 u117 117) u120 120),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4715 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R (R Z5369 u38 38) u90 90) u117 117),Z969,Z969⟩,⟨(R Z1972 u110 110),(R Z7170 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z4906 u14 14) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R Z5616 u42 42),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 Z2241 107),(R Z7510 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3564⟩,⟨⟨(R Z519 u43 43),(R (R Z5030 u14 14) u45 45),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1490 93),(R Z5826 u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2640,(R Z7780 u52 52),Z2640,Z2640⟩,Z3861⟩,⟨⟨(R u71 Z746 71),(R (R Z5179 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z6813,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2953 121),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨Z159,(R (R Z4752 u84 84) u90 90),Z159,Z159⟩,⟨Z1079,(R (R Z5408 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z7249 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨(R u7 Z342 7),(R Z4931 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R (R Z5668 u42 42) u100 100) u117 117),Z1235,Z1235⟩,⟨(R u107 Z2438 107),(R Z7586 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩,⟨⟨(R u108 Z581 108),(R (R Z5062 u38 38) u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1574 u29 29),Z6322,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2663,Z3955⟩,⟨⟨(R Z808 u112 112),(R Z5236 u38 38),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1743,(R Z6867 u52 52),Z1743,Z1743⟩,(R u57 Z3031 57),(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4570 u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R Z5290 u45 45),Z873,Z873⟩,⟨Z1819,(R Z6982 u28 28),Z1819,Z1819⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4793 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5463 u38 38),Z1125,Z1125⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z7406,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,Z3430⟩,⟨⟨(R u65 Z415 65),(R Z4965 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5716 u38 38) u42 42),Z1368,Z1368⟩,⟨(R u121 Z2541 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨Z679,(R (R Z5098 u84 84) u117 117),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2826 56),(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4646 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R (R Z5348 u90 90) u117 117),Z932,Z932⟩,⟨(R Z1922 u117 117),(R Z7097 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3243⟩,⟨⟨(R u7 Z305 7),(R Z4847 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5587 u38 38) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7463,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3505⟩,⟨⟨Z481,(R (R (R Z5004 u14 14) u38 38) u45 45),Z481,Z481⟩,⟨Z1427,(R (R Z5766 u42 42) u45 45),Z1427,Z1427⟩,⟨Z2602,(R Z7747 u28 28),Z2602,Z2602⟩,Z3826⟩,⟨⟨(R u7 Z716 7),(R (R Z5142 u38 38) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z6786,Z1652,Z1652⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z87,Z4731,Z87,Z87⟩,⟨Z982,(R (R Z5376 u42 42) u90 90),Z982,Z982⟩,⟨(R u7 Z1981 7),Z7195,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3322⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1200 56),(R Z5631 u45 45),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 Z2284 108),(R Z7520 u52 52),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3572⟩,⟨⟨(R u107 Z538 107),(R Z5042 u14 14),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5833 u45 45) u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2645,(R Z7801 u52 52),Z2645,Z2645⟩,Z3866⟩,⟨⟨Z758,(R Z5195 u90 90),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6834,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4757 u38 38) u84 84),Z164,Z164⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5432 u38 38),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z7256 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3376⟩,⟨⟨(R u71 Z362 71),(R (R Z4937 u14 14) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z5685 u45 45) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2443,(R Z7591 u28 28),Z2443,Z2443⟩,Z3641⟩,⟨⟨(R u108 Z587 108),(R (R Z5069 u84 84) u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u93 Z1580 93),Z6610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2713 u100 100) u120 120),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6877,Z1756,Z1756⟩,(R u121 (R u107 Z3047 107) 121),Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4474 u42 42) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z5260 u38 38) u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z6912,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4766 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1106,(R (R Z5444 u42 42) u100 100),Z1106,Z1106⟩,⟨Z2030,(R Z7276 u52 52),Z2030,Z2030⟩,Z3386⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5698 u100 100) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z7598,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3651⟩,⟨⟨Z593,(R (R (R Z5077 u38 38) u84 84) u90 90),Z593,Z593⟩,⟨Z1588,Z6718,Z1588,Z1588⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z4030⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4587 u42 42),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R Z5314 u90 90),Z887,Z887⟩,⟨(R (R Z1844 u44 44) u52 52),Z7017,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u126 Z3203 126)⟩,⟨⟨Z287,(R Z4801 u100 100),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5472 u42 42),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7421 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3446⟩,⟨⟨(R u65 Z430 65),(R Z4986 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5739 u38 38) u117 117),Z1376,Z1376⟩,⟨Z2560,Z7698,Z2560,Z2560⟩,Z3782⟩,⟨⟨Z690,(R Z5122 u84 84),Z690,Z690⟩,⟨Z1638,Z6756,Z1638,Z1638⟩,Z2836,(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z5357 u90 90) u100 100),Z954,Z954⟩,⟨Z1957,(R (R Z7135 u28 28) u52 52),Z1957,Z1957⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4877 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5598 u38 38) u42 42),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7488 u52 52),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3524⟩,⟨⟨(R Z490 u90 90),(R (R Z5011 u14 14) u38 38),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5781 u42 42),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2612,(R Z7760 u28 28),Z2612,Z2612⟩,Z3832⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5153 u42 42) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,(R Z6796 u28 28),Z1657,Z1657⟩,(R u57 Z2941 57),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4738 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5392 u45 45) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),(R Z7213 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335⟩,⟨⟨(R u7 Z335 7),(R (R Z4920 u14 14) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R (R Z5655 u38 38) u45 45) u100 100),Z1222,Z1222⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7559 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3611⟩,⟨⟨Z551,(R Z5049 u14 14),Z551,Z551⟩,⟨(R u126 Z1541 126),(R Z5864 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,(R Z7842 u52 52),Z2652,Z2652⟩,Z3882⟩,⟨⟨Z787,(R (R Z5204 u90 90) u117 117),Z787,Z787⟩,⟨(R u65 Z1703 65),(R (R Z6846 u28 28) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4323 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4498 u100 100) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z5269 u42 42) u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z6949 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4772 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5452 u100 100),Z1112,Z1112⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7290 u52 52),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3415⟩,⟨⟨Z387,(R (R Z4954 u14 14) u100 100),Z387,Z387⟩,⟨Z1341,(R (R Z5704 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2507,Z7613,Z2507,Z2507⟩,Z3663⟩,⟨⟨Z629,(R (R (R Z5084 u84 84) u90 90) u117 117),Z629,Z629⟩,⟨(R u93 Z1592 93),Z6733,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2743 u54 54) u61 61),(R Z4071 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4631 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5325 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R Z7043 u28 28),Z1898,Z1898⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z291,Z4832,Z291,Z291⟩,⟨(R u7 Z1143 7),(R Z5487 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z7442 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4992 u14 14) u42 42) u100 100),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,(R Z5745 u38 38),Z1388,Z1388⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7725 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5128 u42 42) u84 84) u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1642,Z6764,Z1642,Z1642⟩,(R (R Z2872 u117 117) u120 120),(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5363 u38 38) u42 42) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z7156 u52 52),Z1966,Z1966⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z322 71),Z4903,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5611 u42 42),Z1183,Z1183⟩,⟨(R u107 Z2228 107),Z7496,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3545⟩,⟨⟨Z514,(R (R (R Z5017 u14 14) u42 42) u117 117),Z514,Z514⟩,⟨(R u93 Z1484 93),(R Z5788 u42 42),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2633,(R (R Z7768 u28 28) u52 52),Z2633,Z2633⟩,Z3858⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5168 u45 45) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z6808 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2949 121),Z4251⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4747 u14 14) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5404 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),Z7241,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R u7 Z339 7),(R (R Z4926 u14 14) u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),(R (R Z5662 u38 38) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2401,(R Z7578 u28 28),Z2401,Z2401⟩,Z3617⟩,⟨⟨Z575,(R (R Z5057 u84 84) u90 90),Z575,Z575⟩,⟨Z1560,Z6010,Z1560,Z1560⟩,Z2660,Z3895⟩,⟨⟨Z805,(R Z5214 u45 45),Z805,Z805⟩,⟨(R (R Z1734 u38 38) u42 42),Z6858,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z3020 57),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4539 u38 38) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5286 u45 45),Z859,Z859⟩,⟨(R u107 Z1805 107),Z6964,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3102⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4787 u90 90) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5458 u38 38),Z1121,Z1121⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7370,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z4960 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5712 u38 38) u42 42),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2516 57),(R Z7630 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u93 Z641 93),(R (R Z5091 u38 38) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z6741,Z1606,Z1606⟩,(R u126 Z2818 126),(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4642 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5344 u45 45) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z7075,Z1919,Z1919⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z295,(R (R Z4841 u45 45) u100 100),Z295,Z295⟩,⟨(R u7 Z1149 7),Z5502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),(R (R Z7451 u28 28) u52 52),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3500⟩,⟨⟨Z473,(R (R Z5000 u14 14) u100 100),Z473,Z473⟩,⟨Z1392,(R (R Z5762 u42 42) u45 45),Z1392,Z1392⟩,⟨Z2596,(R Z7741 u28 28),Z2596,Z2596⟩,Z3806⟩,⟨⟨(R u7 Z710 7),(R (R Z5137 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6782,Z1649,Z1649⟩,(R Z2876 u120 120),(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4716 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5371 u38 38) u90 90),Z971,Z971⟩,⟨(R Z1974 u110 110),Z7181,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3317⟩,⟨⟨(R u71 Z327 71),(R (R Z4908 u14 14) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5626 u45 45),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7512 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3566⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5827 u45 45),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2642,(R Z7789 u52 52),Z2642,Z2642⟩,Z3862⟩,⟨⟨(R u71 Z748 71),(R Z5181 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R Z6816 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2955 121),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z161,(R Z4753 u84 84),Z161,Z161⟩,⟨Z1082,(R (R Z5413 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z7250 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R (R Z4933 u14 14) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R Z5670 u42 42) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2439 107),(R Z7588 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3632⟩,⟨⟨Z583,(R (R Z5063 u42 42) u84 84),Z583,Z583⟩,⟨(R Z1577 u29 29),(R Z6410 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2664,(R Z3974 u14 14)⟩,⟨⟨(R Z809 u112 112),(R Z5237 u42 42),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1744,Z6869,Z1744,Z1744⟩,(R u57 Z3033 57),(R Z4439 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4571 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z5291 u45 45),Z875,Z875⟩,⟨Z1822,(R Z6990 u52 52),Z1822,Z1822⟩,(R u108 Z3117 108)⟩,⟨⟨Z247,(R (R Z4795 u90 90) u117 117),Z247,Z247⟩,⟨Z1126,(R (R Z5465 u42 42) u45 45),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7409 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3434⟩,⟨⟨(R u65 Z418 65),(R (R Z4979 u14 14) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5726 u38 38) u45 45),Z1369,Z1369⟩,⟨(R u121 Z2542 121),(R Z7692 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨Z680,(R (R Z5116 u38 38) u84 84),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6750,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 Z2827 56),(R Z4119 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4648 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z5351 u90 90),Z935,Z935⟩,⟨(R Z1923 u117 117),Z7102,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3246⟩,⟨⟨(R u7 Z306 7),(R Z4848 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5592 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7469,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3510⟩,⟨⟨Z484,(R (R Z5006 u14 14) u38 38),Z484,Z484⟩,⟨Z1430,(R (R Z5767 u42 42) u45 45),Z1430,Z1430⟩,⟨Z2607,(R Z7749 u28 28),Z2607,Z2607⟩,Z3827⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5144 u38 38) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z6788,Z1653,Z1653⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4215 u42 42)⟩⟩,⟨⟨⟨Z88,Z4732,Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5378 u42 42) u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z7197,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3323⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1201 56),(R Z5639 u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z7526 u28 28),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,Z3575⟩,⟨⟨Z540,(R (R Z5043 u14 14) u117 117),Z540,Z540⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5834 u45 45) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2646,(R Z7810 u52 52),Z2646,Z2646⟩,Z3868⟩,⟨⟨(R u48 Z765 48),(R (R Z5196 u90 90) u100 100),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u65 Z1695 65),(R Z6837 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R Z4310 u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z4758 u42 42) u84 84),Z165,Z165⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5433 u42 42),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z7258,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3378⟩,⟨⟨(R u71 Z363 71),(R (R Z4939 u14 14) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5686 u45 45) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2444 107),(R Z7592 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3642⟩,⟨⟨(R u108 Z588 108),(R Z5071 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u93 Z1581 93),(R Z6646 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2714 u84 84) u120 120),(R Z4004 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5250 u45 45) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z6881 u52 52),Z1757,Z1757⟩,(R u121 Z3048 121),Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4483 u45 45) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5262 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6931,Z1765,Z1765⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4767 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1107,(R (R Z5446 u45 45) u100 100),Z1107,Z1107⟩,⟨(R u56 Z2036 56),Z7278,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3388⟩,⟨⟨(R u71 Z368 71),(R (R Z4950 u14 14) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5700 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2463 48),Z7605,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3656⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5078 u42 42) u84 84) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1589,Z6720,Z1589,Z1589⟩,Z2735,Z4042⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4626 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5317 u42 42) u90 90),Z897,Z897⟩,⟨Z1871,(R Z7029 u52 52),Z1871,Z1871⟩,(R u126 Z3204 126)⟩,⟨⟨Z288,(R Z4809 u117 117),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5482 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7434 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3469⟩,⟨⟨(R u65 Z431 65),(R (R Z4987 u14 14) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5741 u38 38),Z1379,Z1379⟩,⟨Z2570,Z7707,Z2570,Z2570⟩,Z3783⟩,⟨⟨(R Z700 u110 110),(R (R Z5123 u84 84) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1639,Z6758,Z1639,Z1639⟩,Z2838,(R (R Z4147 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4695 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R (R Z5359 u90 90) u100 100) u117 117),Z958,Z958⟩,⟨Z1960,Z7145,Z1960,Z1960⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4881 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5600 u38 38) u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7490,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3528⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5013 u14 14) u42 42) u45 45),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1445 u84 84),(R Z5782 u42 42),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2613,(R (R Z7761 u28 28) u52 52),Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u71 Z733 71),(R (R Z5155 u42 42) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z6801,Z1658,Z1658⟩,(R u57 Z2946 57),Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4739 u14 14) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),(R Z7217 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),(R Z4922 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R Z5657 u38 38) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7564 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z557,(R (R Z5052 u14 14) u117 117),Z557,Z557⟩,⟨(R u126 Z1542 126),Z5868,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2655,(R Z7848 u52 52),Z2655,Z2655⟩,Z3883⟩,⟨⟨Z795,(R Z5206 u90 90),Z795,Z795⟩,⟨(R u65 Z1704 65),(R Z6847 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5273 u42 42) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6954,Z1788,Z1788⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4776 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5453 u100 100),Z1114,Z1114⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7292 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3418⟩,⟨⟨(R u1 Z389 1),(R (R Z4955 u14 14) u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5707 u100 100),Z1355,Z1355⟩,⟨(R u57 Z2509 57),(R Z7616 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u93 Z631 93),(R (R Z5086 u84 84) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1594 93),Z6737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4074 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4632 u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5340 u90 90) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z7048,Z1899,Z1899⟩,Z3211⟩,⟨⟨Z292,Z4833,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2164 108),(R Z7445 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3489⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4994 u14 14) u45 45) u100 100),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1389,(R (R Z5748 u38 38) u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7732 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5130 u45 45) u84 84) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1643,Z6774,Z1643,Z1643⟩,(R (R Z2873 u117 117) u120 120),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5365 u38 38) u45 45) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z7158,Z1969,Z1969⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4904 u14 14) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5613 u42 42) u117 117),Z1187,Z1187⟩,⟨(R u107 Z2230 107),(R Z7499 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3546⟩,⟨⟨(R Z515 u43 43),(R (R Z5019 u14 14) u42 42),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1485 93),(R Z5823 u45 45),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2634 u52 52),Z7769,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R (R Z5170 u45 45) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),Z6810,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2951 121),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4749 u14 14),Z141,Z141⟩,⟨Z1076,(R Z5406 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z7243,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨(R u7 Z340 7),(R (R Z4927 u14 14) u42 42),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5664 u42 42) u45 45) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u48 Z2409 48),Z7581,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3618⟩,⟨⟨Z577,(R Z5060 u84 84),Z577,Z577⟩,⟨Z1571,(R Z6022 u52 52),Z1571,Z1571⟩,Z2661,(R Z3899 u14 14)⟩,⟨⟨(R Z806 u112 112),(R Z5218 u117 117),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1735 u38 38),(R Z6861 u52 52),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3022 57),(R Z4421 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4547 u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5287 u45 45),Z864,Z864⟩,⟨(R u107 Z1808 107),Z6966,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4788 u38 38) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5460 u38 38) u117 117),Z1123,Z1123⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7400,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3427⟩,⟨⟨(R u1 Z401 1),(R (R Z4962 u14 14) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5713 u38 38) u42 42) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7632 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨(R u93 Z644 93),(R (R Z5092 u42 42) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,Z6743,Z1614,Z1614⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4106 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4643 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5346 u90 90),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z7080 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z296,(R Z4844 u100 100),Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5505 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),(R Z7452 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3501⟩,⟨⟨Z477,(R (R Z5001 u14 14) u100 100),Z477,Z477⟩,⟨Z1393,(R (R Z5763 u42 42) u45 45),Z1393,Z1393⟩,⟨Z2598,(R Z7743 u28 28),Z2598,Z2598⟩,Z3809⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5138 u38 38) u42 42) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R Z6783 u28 28),Z1650,Z1650⟩,(R Z2877 u117 117),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4719 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5372 u38 38) u90 90),Z973,Z973⟩,⟨(R Z1975 u110 110),Z7183,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1195 56),(R (R Z5628 u45 45) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7515,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3568⟩,⟨⟨(R u107 Z529 107),(R (R Z5034 u14 14) u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5830 u45 45),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2643,Z7790,Z2643,Z2643⟩,Z3863⟩,⟨⟨(R u71 Z749 71),(R Z5182 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z6829 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4755 u84 84),Z162,Z162⟩,⟨Z1088,(R (R Z5414 u90 90) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z4935 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R (R Z5681 u45 45) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2440 107),(R Z7589 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩,⟨⟨Z584,(R (R Z5065 u45 45) u84 84),Z584,Z584⟩,⟨Z1578,(R Z6550 u28 28),Z1578,Z1578⟩,Z2665,(R Z3978 u84 84)⟩,⟨⟨(R Z810 u112 112),(R Z5239 u45 45),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1746,Z6875,Z1746,Z1746⟩,(R u121 Z3045 121),Z4445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4575 u42 42) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,Z5301,Z877,Z877⟩,⟨Z1825,(R Z6996 u28 28),Z1825,Z1825⟩,Z3119⟩,⟨⟨(R Z268 u14 14),(R Z4797 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1127,(R Z5467 u42 42),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z7413 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),(R (R Z4981 u14 14) u42 42),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R (R (R Z5728 u38 38) u45 45) u117 117),Z1372,Z1372⟩,⟨(R u121 Z2547 121),(R Z7694 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z683,(R (R Z5117 u42 42) u84 84),Z683,Z683⟩,⟨Z1633,Z6751,Z1633,Z1633⟩,(R u56 Z2828 56),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4679 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R (R (R Z5352 u38 38) u90 90) u100 100),Z938,Z938⟩,⟨Z1951,Z7123,Z1951,Z1951⟩,Z3247⟩,⟨⟨(R u7 Z310 7),(R (R Z4851 u38 38) u45 45),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7472 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3512⟩,⟨⟨(R Z487 u90 90),(R (R Z5007 u14 14) u38 38),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1439,(R (R Z5775 u42 42) u117 117),Z1439,Z1439⟩,⟨Z2608,(R (R Z7752 u28 28) u52 52),Z2608,Z2608⟩,Z3828⟩,⟨⟨(R u7 Z720 7),(R (R Z5146 u38 38) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z6790,Z1654,Z1654⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4733 u14 14) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5380 u42 42) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z7200 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z4915 u14 14) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),Z5642,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2334,(R (R Z7529 u28 28) u52 52),Z2334,Z2334⟩,Z3606⟩,⟨⟨Z546,(R Z5045 u14 14),Z546,Z546⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5837 u45 45),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2647,(R Z7817 u52 52),Z2647,Z2647⟩,Z3875⟩,⟨⟨(R u48 Z776 48),(R (R Z5197 u38 38) u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u65 Z1698 65),(R Z6840 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z178,(R (R Z4760 u45 45) u84 84),Z178,Z178⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5435 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7265,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4940 u14 14) u90 90) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5694 u100 100) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2446 107),(R Z7594 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3644⟩,⟨⟨(R u108 Z590 108),(R Z5072 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u93 Z1582 93),(R Z6682 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4006 u38 38)⟩,⟨⟨(R u1 Z825 1),(R (R Z5254 u100 100) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z6883 u52 52),Z1758,Z1758⟩,(R u121 Z3055 121),(R (R Z4469 u38 38) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26544 ok26544)
